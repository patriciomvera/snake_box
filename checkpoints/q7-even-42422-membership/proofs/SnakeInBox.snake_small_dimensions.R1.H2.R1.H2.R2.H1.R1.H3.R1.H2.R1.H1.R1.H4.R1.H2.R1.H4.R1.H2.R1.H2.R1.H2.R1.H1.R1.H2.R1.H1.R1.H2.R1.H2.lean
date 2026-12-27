import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68726792429645) (lf 57349) (lf 57349)) (node (lf 84626873552489231146975240) (lf 3440913) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819292311) (lf 712789)) (node (node (lf 92918464454791) (lf 13724936101521842143284) (lf 92918464454791) (lf 92918464454791)) (node (lf 52231030431767) (lf 3522869) (lf 52231030431767) (lf 52231030431767)) (lf 4228309023) (lf 136904298930391)) (node (node (lf 95117487743115) (lf 68727732002875) (lf 95117487743115) (lf 95117487743115)) (node (lf 810742502202318980) (lf 3244381) (lf 810742502202318980) (lf 810742502202318980)) (lf 127007486173319) (lf 53332690001951)) (node (node (lf 114909770817679) (lf 8658083961) (lf 114909770817679) (lf 114909770817679)) (node (lf 131404458746027) (lf 3309947) (lf 131404458746027) (lf 131404458746027)) (lf 121509793849485) (lf 7852630117))) (node (node (node (lf 4630683653) (lf 61030076637231) (lf 4630683653) (lf 4630683653)) (node (lf 17044376608779) (lf 3424537) (lf 17044376608779) (lf 17044376608779)) (lf 66524279119913) (lf 16443449557)) (node (node (lf 7379382255801213173892) (lf 66528440279127) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8191210140627843104910) (lf 3227973) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 860289795624386718) (lf 8265118743802991411352)) (node (node (lf 1171471) (lf 68727732084845) (lf 1171471) (lf 1171471)) (node (lf 1035927981128999046) (lf 3359079) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12101532526851584983048) (lf 140202833862815)) (node (node (lf 29139004465157) (lf 141304359002337) (lf 29139004465157) (lf 29139004465157)) (node (lf 385041) (lf 1179664) (lf 385041) (lf 385041)) (lf 61028197523471) (lf 108203214782563847118569510))) (node (node (node (lf 4764803079) (lf 140203773485263) (lf 4764803079) (lf 4764803079)) (node (lf 102265051635850) (lf 3359007) (lf 102265051635850) (lf 102265051635850)) (lf 1531963) (lf 7986667543)) (node (node (lf 10403029131) (lf 1117028512710705334) (lf 10403029131) (lf 10403029131)) (node (lf 53328528777233) (lf 3293515) (lf 53328528777233) (lf 53328528777233)) (lf 11953940565911115702276) (lf 53332555767885)) (node (node (lf 87420906365067) (lf 69827243729007) (lf 87420906365067) (lf 87420906365067)) (node (lf 101166412497032) (lf 3285391) (lf 101166412497032) (lf 101166412497032)) (lf 50033081294923) (lf 141302345490653)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (lf 1499317) (lf 131406606491847) (lf 57731139051561))) (node (node (node (lf 1122313) (lf 140753663541456) (lf 1122313) (lf 1122313)) (node (lf 86322065875085) (lf 3309867) (lf 86322065875085) (lf 86322065875085)) (lf 16980074669) (lf 53332287348761)) (node (node (lf 42334217674763) (lf 113643749955257345633878072) (lf 42334217674763) (lf 42334217674763)) (node (lf 1008894837821505680) (lf 3277139) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 56630151028807) (lf 139103322218653)) (node (node (lf 7600770206283894702214) (lf 140204578889967) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1417261) (lf 3277175) (lf 1417261) (lf 1417261)) (lf 51132458688581) (lf 9445746397716005191888)) (node (node (lf 118207768879239) (lf 3383707) (lf 118207768879239) (lf 118207768879239)) (lf 12148056213) (lf 114912858284177) (lf 7181262891)))) (node (node (node (node (lf 1138821) (lf 110016824881924623630630956) (lf 1138821) (lf 1138821)) (node (lf 84628054252200188107194376) (lf 3195157) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16577388695) (lf 1761493)) (node (node (lf 110512261111943) (lf 136905641205973) (lf 110512261111943) (lf 110512261111943)) (node (lf 86441664369572614550798358) (lf 3391803) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 136903762043033)) (node (node (lf 86321394720901) (lf 69827243499579) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628540153895) (lf 3440993) (lf 56628540153895) (lf 56628540153895)) (lf 1646665) (lf 69825364451407)) (node (node (lf 114909770817673) (lf 70926889590897) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403384938639) (lf 3416479) (lf 131403384938639) (lf 131403384938639)) (lf 936861435992506508) (lf 107598678076773038304034852))) (node (node (node (lf 11074084997) (lf 110621361578709332567834670) (lf 11074084997) (lf 11074084997)) (node (lf 50031738724379) (lf 3162395) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 14832803989)) (node (node (lf 7379454317793767399556) (lf 69826975162423) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 18144022470681) (lf 3211591) (lf 18144022470681) (lf 18144022470681)) (lf 4228325409) (lf 6376087579)) (node (node (lf 43431850270727) (lf 14020102025499227619420) (lf 43431850270727) (lf 43431850270727)) (node (lf 7046897705) (lf 3178857) (lf 7046897705) (lf 7046897705)) (lf 119310502125765) (lf 140202699514015)) (node (node (lf 10182981046451145187332) (lf 141304224751857) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 368657) (lf 1376296) (lf 368657) (lf 368657)) (lf 12322920480632667160590) (lf 16577781959))) (node (node (node (lf 4764917767) (lf 140203773452463) (lf 4764917767) (lf 4764917767)) (node (lf 51129237069845) (lf 3490079) (lf 51129237069845) (lf 51129237069845)) (lf 8254873643) (lf 16577667287)) (node (node (lf 11476787339) (lf 66528440393817) (lf 11476787339) (lf 11476787339)) (node (lf 6509830161) (lf 3440973) (lf 6509830161) (lf 6509830161)) (lf 125908377215173) (lf 53332555702301)) (node (node (lf 96216999387271) (lf 69827243532351) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994736881380184383498) (lf 3457393) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 50033081278475) (lf 123710025179297)) (node (node (lf 47830433718279) (lf 3293443) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 8781650092566125297862) (lf 66527500509225))) (node (node (node (lf 40134925950983) (lf 140753663541456) (lf 40134925950983) (lf 40134925950983)) (node (lf 10805813389) (lf 3522863) (lf 10805813389) (lf 10805813389)) (lf 16980025501) (lf 53332287332425)) (node (node (lf 42333143965709) (lf 141303956054201) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894308389) (lf 3473749) (lf 55528894308389) (lf 55528894308389)) (lf 56630687948871) (lf 139103053652125)) (node (node (lf 1187857) (lf 9445881521099734106302) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 3408249) (lf 95119232770189) (lf 95119232770189)) (lf 51132458688525) (lf 9445746397715736690848)) (node (node (lf 118209782210711) (lf 3178761) (lf 118209782210711) (lf 118209782210711)) (lf 4228325431) (lf 123709085556937) (lf 16040943787)))) (node (node (node (node (lf 872488965) (lf 62129856929871) (lf 872488965) (lf 872488965)) (node (lf 119309428072601) (lf 3326229) (lf 119309428072601) (lf 119309428072601)) (lf 3825655833) (lf 6241820741)) (node (node (lf 92919001325701) (lf 139104664461493) (lf 92919001325701) (lf 92919001325701)) (node (lf 87421577519247) (lf 3375425) (lf 87421577519247) (lf 87421577519247)) (lf 96114251522628260181950494) (lf 136903762026697)) (node (node (lf 112710479126669) (lf 140204713140459) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109426215) (lf 3539297) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 57730333745223) (lf 52232641437727)) (node (node (lf 936836693155233928) (lf 8658067569) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1071961176664260750) (lf 3539325) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1695823) (lf 134155788124324))) (node (node (node (lf 13221601413) (lf 132507192090831) (lf 13221601413) (lf 13221601413)) (node (lf 10404224882845128286218) (lf 3293467) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 136901614297257) (lf 9003002018649834291348)) (node (node (lf 2885787659) (lf 140204444672215) (lf 2885787659) (lf 2885787659)) (node (lf 53328528793625) (lf 3375433) (lf 53328528793625) (lf 53328528793625)) (lf 1056825) (lf 104576584825608357357895706)) (node (node (lf 43432789794827) (lf 139105067245789) (lf 43432789794827) (lf 43432789794827)) (node (lf 92919941079177) (lf 3457387) (lf 92919941079177) (lf 92919941079177)) (lf 119311039013001) (lf 1843297)) (node (node (lf 86321931657349) (lf 1157564759124410608) (lf 86321931657349) (lf 86321931657349)) (node (lf 925737) (lf 1671244) (lf 925737) (lf 925737)) (lf 122609573945547) (lf 66528037642343))) (node (node (node (lf 11208302727) (lf 9372026984762366017710) (lf 11208302727) (lf 11208302727)) (node (lf 10477894764999764770828) (lf 3326245) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1532075) (lf 14967038103)) (node (node (lf 13624500363) (lf 66528306077785) (lf 13624500363) (lf 13624500363)) (node (lf 88521357598865) (lf 3408207) (lf 88521357598865) (lf 88521357598865)) (lf 117111747289221) (lf 68725718556701)) (node (node (lf 113811198713999) (lf 69826438225983) (lf 113811198713999) (lf 113811198713999)) (node (lf 129204361732267) (lf 3178869) (lf 129204361732267) (lf 129204361732267)) (lf 129206509478091) (lf 141302345474265)) (node (node (lf 47832446984199) (lf 3416479) (lf 47832446984199) (lf 47832446984199)) (lf 7852171285) (lf 8781650092566125265038) (lf 1925227))) (node (node (node (lf 40133852209157) (lf 68727597867093) (lf 40133852209157) (lf 40133852209157)) (node (lf 1302559) (lf 3326257) (lf 1302559) (lf 1302559)) (lf 138550948823196) (lf 48933972287513)) (node (node (lf 42334217674757) (lf 1121531563521802424) (lf 42334217674757) (lf 42334217674757)) (node (lf 10773348927599370608644) (lf 3490135) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12027736550504854511622) (lf 1135030266232406172)) (node (node (lf 1140957193) (lf 9408965512754617893054) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 3506553) (lf 1433647) (lf 1433647)) (lf 59928551661581) (lf 194620672491620)) (node (node (lf 13745439023113) (lf 3178765) (lf 13745439023113) (lf 13745439023113)) (lf 7986470967) (lf 123709085556881) (lf 62129722712141)))) (node (node (node (node (lf 1409392645) (lf 69826572574767) (lf 1409392645) (lf 1409392645)) (node (lf 7969822186296669536392) (lf 3293463) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639465) (lf 7852433429)) (node (node (lf 110511187435657) (lf 2023543) (lf 110511187435657) (lf 110511187435657)) (node (lf 122608365592727) (lf 3506497) (lf 122608365592727) (lf 122608365592727)) (lf 105015642808479) (lf 123709622395033)) (node (node (lf 112711552966797) (lf 139654890217658) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338443943) (lf 3260771) (lf 127005338443943) (lf 127005338443943)) (lf 57729259970569) (lf 140202833862871)) (node (node (lf 29139004497941) (lf 8658034785) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583686701) (lf 3441023) (lf 7583686701) (lf 7583686701)) (lf 52232104534031) (lf 7047274535))) (node (node (node (lf 1105927) (lf 132507192058031) (lf 1105927) (lf 1105927)) (node (lf 87421711769739) (lf 3440925) (lf 87421711769739) (lf 87421711769739)) (lf 136901614280857) (lf 5973401623)) (node (node (lf 2885902347) (lf 140204310323415) (lf 2885902347) (lf 2885902347)) (node (lf 18143888220177) (lf 3490121) (lf 18143888220177) (lf 18143888220177)) (lf 55530505183301) (lf 53332555816989)) (node (node (lf 43433863536647) (lf 17249050845) (lf 43433863536647) (lf 43433863536647)) (node (lf 101166412513444) (lf 3162479) (lf 101166412513444) (lf 101166412513444)) (lf 972888033719779464) (lf 12987084341976450695200)) (node (node (lf 810733705035423876) (lf 3162371) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 450613) (lf 2031736) (lf 450613) (lf 450613)) (lf 113813078204559) (lf 57731273269289))) (node (node (node (lf 13355835527) (lf 7584211049) (lf 13355835527) (lf 13355835527)) (node (lf 10478164980977407000588) (lf 3326247) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16845889723) (lf 9076798002144061472918)) (node (node (lf 24740152582155) (lf 113643749955258445950943320) (lf 24740152582155) (lf 24740152582155)) (node (lf 123705863938201) (lf 3539279) (lf 123705863938201) (lf 123705863938201)) (lf 1026937276696404100) (lf 139103322218709)) (node (node (lf 96217938911367) (lf 115457138711704186097745982) (lf 96217938911367) (lf 96217938911367)) (node (lf 129205167055019) (lf 3309941) (lf 129205167055019) (lf 129205167055019)) (lf 128656686547147) (lf 141302345441489)) (node (node (lf 87421443301511) (lf 3482023) (lf 87421443301511) (lf 87421443301511)) (lf 16443187381) (lf 132505178595533) (lf 7315742763))) (node (node (node (lf 40134926082057) (lf 68727329300565) (lf 40134926082057) (lf 40134926082057)) (node (lf 34636696870927) (lf 3277107) (lf 34636696870927) (lf 34636696870927)) (lf 4228341807) (lf 66526963769369)) (node (node (lf 81000834017446539126980612) (lf 69827377979499) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517145063557) (lf 3391835) (lf 99517145063557) (lf 99517145063557)) (lf 118210990497927) (lf 69825498701915)) (node (node (lf 88520417992845) (lf 70927023841377) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015105904807) (lf 3195259) (lf 105015105904807) (lf 105015105904807)) (lf 12249124504285601153036) (lf 15705358564)) (node (node (lf 48932092846103) (lf 3244303) (lf 48932092846103) (lf 48932092846103)) (lf 12416639143) (lf 132505178546321) (lf 68727060930661))))) (node (node (node (node (node (lf 90119) (lf 68726792429613) (lf 90119) (lf 90119)) (node (lf 84628054144109948558278664) (lf 3457297) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16577454263) (lf 745557)) (node (node (lf 110510650499207) (lf 139104933028069) (lf 110510650499207) (lf 110510650499207)) (node (lf 52231030431759) (lf 3178809) (lf 52231030431759) (lf 52231030431759)) (lf 8523341879) (lf 123709622509721)) (node (node (lf 112709673787531) (lf 68727731871803) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682362613892) (lf 3318163) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 963883583378350214) (lf 69825498701903)) (node (node (lf 88520417976457) (lf 70927023743073) (lf 88520417976457) (lf 88520417976457)) (node (lf 131403384971407) (lf 3342715) (lf 131403384971407) (lf 131403384971407)) (lf 121509793800333) (lf 7315693637))) (node (node (node (lf 78582687194285503361908741) (lf 69826438291535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 32437673631771) (lf 3473689) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119897) (lf 14564368533)) (node (node (lf 7379454313395251101828) (lf 66528440279095) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8191210140627843072142) (lf 3260741) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1144019321196298414) (lf 9150593986187843240088)) (node (node (lf 17043571204107) (lf 68727732084829) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981531652230) (lf 3424615) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 99135754527523827993837576) (lf 140202699579599)) (node (node (lf 46731190509573) (lf 141304358969585) (lf 46731190509573) (lf 46731190509573)) (node (lf 925743) (lf 1245208) (lf 925743) (lf 925743)) (lf 61029271330831) (lf 16577847527))) (node (node (node (lf 1543626759) (lf 140203773485231) (lf 1543626759) (lf 1543626759)) (node (lf 102265185853578) (lf 3408159) (lf 102265185853578) (lf 102265185853578)) (lf 4228341787) (lf 103367511432038939215052822)) (node (node (lf 11476770955) (lf 1144050110474928310) (lf 11476770955) (lf 11476770955)) (node (lf 6509830173) (lf 3342667) (lf 6509830173) (lf 6509830173)) (lf 117111747322053) (lf 68725987057749)) (node (node (lf 96216999387275) (lf 69827243728991) (lf 96216999387275) (lf 96216999387275)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (lf 58829174317131) (lf 123710025212065)) (node (node (lf 17044108140551) (lf 3252619) (lf 17044108140551) (lf 17044108140551)) (lf 1532085) (lf 122609439662223) (lf 66528037642313))) (node (node (node (lf 13745036271623) (lf 17181843694) (lf 13745036271623) (lf 13745036271623)) (node (lf 10537361557) (lf 3326251) (lf 10537361557) (lf 10537361557)) (lf 16980074653) (lf 66526426882121)) (node (node (lf 15944059559941) (lf 141303956283609) (lf 15944059559941) (lf 15944059559941)) (node (lf 1008894837821472912) (lf 3293523) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 43435608825863) (lf 139103053717709)) (node (node (lf 7600842263877932630150) (lf 140204310388959) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7315234829) (lf 3309943) (lf 7315234829) (lf 7315234829)) (lf 59928551710789) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3408135) (lf 118209782161559) (lf 118209782161559)) (lf 16443154597) (lf 132506252353743) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1138823) (lf 110016382146554406048989228) (lf 1138823) (lf 1138823)) (node (lf 84122774184073) (lf 3227925) (lf 84122774184073) (lf 84122774184073)) (lf 9076653869361651826838) (lf 1753300)) (node (node (lf 84122371432581) (lf 136905641205941) (lf 84122371432581) (lf 84122371432581)) (node (lf 86441664369572614550798350) (lf 3211583) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 34638576082975) (lf 123709622493385)) (node (node (lf 95117487743109) (lf 67627146502203) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628003266567) (lf 3473761) (lf 56628003266567) (lf 56628003266567)) (lf 48933166964805) (lf 52232909873183)) (node (node (lf 720655664502898824) (lf 70926889590881) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 3441021) (lf 855780147877691534) (lf 855780147877691534)) (lf 990906280989769868) (lf 16443547845))) (node (node (node (lf 13221568645) (lf 110620845065368920025317422) (lf 13221568645) (lf 13221568645)) (node (lf 50029859659787) (lf 3195163) (lf 50029859659787) (lf 50029859659787)) (lf 66524279021593) (lf 16443416773)) (node (node (lf 1138699) (lf 13798705064517816729654) (lf 1138699) (lf 1138699)) (node (lf 2214846493) (lf 3260743) (lf 2214846493) (lf 2214846493)) (lf 8657559609) (lf 8255135819)) (node (node (lf 25840603766799) (lf 14020102025499227553884) (lf 25840603766799) (lf 25840603766799)) (node (lf 7046766601) (lf 3211625) (lf 7046766601) (lf 7046766601)) (lf 110514274869385) (lf 1144037465621446862)) (node (node (lf 10182981059645553180693) (lf 141304224751841) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 925741) (lf 1409068) (lf 925741) (lf 925741)) (lf 12322920488879339945998) (lf 16577781927))) (node (node (node (lf 79187223900077411688054791) (lf 131407143362735) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 51129237069837) (lf 3522847) (lf 51129237069837) (lf 51129237069837)) (lf 8254873627) (lf 14564384919)) (node (node (lf 13624270987) (lf 66528440393785) (lf 13624270987) (lf 13624270987)) (node (lf 88521357631641) (lf 3457357) (lf 88521357631641) (lf 88521357631641)) (lf 117111478853765) (lf 68725987057693)) (node (node (lf 113809185431687) (lf 69826975227999) (lf 113809185431687) (lf 113809185431687)) (node (lf 10994736881380318601226) (lf 3482023) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 58829979607051) (lf 141302345490641)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 8191291231262545068174) (lf 108807751488355205487820840))) (node (node (node (lf 13745036271621) (lf 17181843664) (lf 13745036271621) (lf 13745036271621)) (node (lf 14832378013) (lf 3178801) (lf 14832378013) (lf 14832378013)) (lf 16979959965) (lf 66526963769429)) (node (node (lf 42334217707533) (lf 1153058410315284696) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348927599370633253) (lf 3490133) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 47834057990151) (lf 1135030266232471756)) (node (node (lf 9346855575561) (lf 9445881521099733975230) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611234445) (lf 3424633) (lf 11611234445) (lf 11611234445)) (lf 59928551710733) (lf 9445746396616225063072)) (node (node (lf 963870386017198214) (lf 3358987) (lf 963870386017198214) (lf 963870386017198214)) (lf 3825655831) (lf 132505178579145) (lf 15772246187)))) (node (node (node (node (lf 1409359877) (lf 69826572574823) (lf 1409359877) (lf 1409359877)) (node (lf 6789122479188201341064) (lf 3162391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639543) (lf 6241820693)) (node (node (lf 110511187370117) (lf 1135043461982748852) (lf 110511187370117) (lf 110511187370117)) (node (lf 105014032031887) (lf 3408193) (lf 105014032031887) (lf 105014032031887)) (lf 105015911243935) (lf 119311307448473)) (node (node (lf 112711552868493) (lf 140204713140411) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912193109417990) (lf 3162467) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 57729259986953) (lf 69825364418591)) (node (node (lf 936836693155217544) (lf 8658067553) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1071961176664227982) (lf 3359103) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 61028197556295) (lf 1892455))) (node (node (node (lf 11074183301) (lf 132507192090799) (lf 11074183301) (lf 11074183301)) (node (lf 10404368998033204142090) (lf 3326235) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 136901614297241) (lf 1761367)) (node (node (lf 5033271307) (lf 140204444672183) (lf 5033271307) (lf 5033271307)) (node (lf 2214846481) (lf 3408201) (lf 2214846481) (lf 2214846481)) (lf 1441222253663944736) (lf 1810525)) (node (node (lf 43433863536651) (lf 16980599029) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716168335497) (lf 3244397) (lf 101716168335497) (lf 101716168335497)) (lf 972891882211819716) (lf 12987084341976450695256)) (node (node (lf 99516339658901) (lf 1157564759124410592) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583637521) (lf 1687630) (lf 7583637521) (lf 7583637521)) (lf 131405666967755) (lf 62129454243913))) (node (node (node (lf 13355786375) (lf 9372022478413690945710) (lf 13355786375) (lf 13355786375)) (node (lf 85837127537679366701088780) (lf 3211559) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1532059) (lf 16577650887)) (node (node (lf 7453250302387237781643) (lf 66528306077753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863954585) (lf 3440975) (lf 123705863954585) (lf 123705863954585)) (lf 125907840311429) (lf 68725718491165)) (node (node (lf 96217938911371) (lf 115457138711704186634747998) (lf 96217938911371) (lf 96217938911371)) (node (lf 102815948431499) (lf 3195253) (lf 102815948431499) (lf 102815948431499)) (lf 113813212455051) (lf 141302345474257)) (node (node (lf 10256632915856673923078) (lf 3424517) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 11363716797751741415444) (lf 8781650092016033906830) (lf 7449976939))) (node (node (node (lf 40134925950981) (lf 68727597867061) (lf 40134925950981) (lf 40134925950981)) (node (lf 17044242358287) (lf 3162419) (lf 17044242358287) (lf 17044242358287)) (lf 138550948757660) (lf 66526426865689)) (node (node (lf 42334217805837) (lf 1153058410315055288) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413531813) (lf 3539287) (lf 99517413531813) (lf 99517413531813)) (lf 118211393167559) (lf 1135028616360984732)) (node (node (lf 2214731789) (lf 2105473) (lf 2214731789) (lf 2214731789)) (node (lf 4228243471) (lf 3539321) (lf 4228243471) (lf 4228243471)) (lf 59929625468941) (lf 1892581)) (node (node (lf 31337759301653) (lf 3244301) (lf 31337759301653) (lf 31337759301653)) (lf 3691307031) (lf 132505178579089) (lf 68726792478797)))) (node (node (node (node (lf 2483134469) (lf 62129856700463) (lf 2483134469) (lf 2483134469)) (node (lf 7969822190145161576584) (lf 3326231) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639449) (lf 102762974726248130400518164)) (node (node (lf 110512261177481) (lf 69827109511271) (lf 110512261177481) (lf 110512261177481)) (node (lf 7010483411371519295630) (lf 3522881) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200551833775) (lf 136904298930329)) (node (node (lf 7526974222789667537028) (lf 138555311341754) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100616656707719) (lf 3309923) (lf 100616656707719) (lf 100616656707719)) (lf 57730333745161) (lf 123710025162911)) (node (node (lf 46731190542357) (lf 8657969249) (lf 46731190542357) (lf 46731190542357)) (node (lf 385065) (lf 3473791) (lf 385065) (lf 385065)) (lf 61028197556239) (lf 7986864231))) (node (node (node (lf 1006706695) (lf 140203907735759) (lf 1006706695) (lf 1006706695)) (node (lf 102815008792731) (lf 3473693) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 6376054807)) (node (node (lf 5033385995) (lf 140204310323383) (lf 5033385995) (lf 5033385995)) (node (lf 2214830105) (lf 3539273) (lf 2214830105) (lf 2214830105)) (lf 42336097181701) (lf 68725718605901)) (node (node (lf 43433863667727) (lf 16980549853) (lf 43433863667727) (lf 43433863667727)) (node (lf 92919873962120) (lf 3211631) (lf 92919873962120) (lf 92919873962120)) (lf 972891882211819656) (lf 12987084341976450662432)) (node (node (lf 954862087519273109) (lf 3187075) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 483381) (lf 2064508) (lf 483381) (lf 483381)) (lf 131406606491851) (lf 66528037642341))) (node (node (node (lf 11208417415) (lf 7584194665) (lf 11208417415) (lf 11208417415)) (node (lf 10478164982626875768844) (lf 3522857) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12550758555) (lf 1777753)) (node (node (lf 42332338626571) (lf 113643749955258445950943288) (lf 42332338626571) (lf 42332338626571)) (node (lf 123705863938193) (lf 3162451) (lf 123705863938193) (lf 123705863938193)) (lf 1026937276964839556) (lf 123709890928797)) (node (node (lf 113810124955783) (lf 115457138711701987074490430) (lf 113810124955783) (lf 113810124955783)) (node (lf 129204361715851) (lf 3342709) (lf 129204361715851) (lf 129204361715851)) (lf 128656552321162) (lf 123709622460577)) (node (node (lf 100615985504407) (lf 3514795) (lf 100615985504407) (lf 100615985504407)) (lf 1482917) (lf 114912858316945) (lf 8255299691))) (node (node (node (lf 79790579942186610048679940) (lf 68727329300533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 52228882915343) (lf 3309875) (lf 52228882915343) (lf 52228882915343)) (lf 4228341791) (lf 66526426767385)) (node (node (lf 81000834017453136196747268) (lf 69827377979483) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125906229469349) (lf 3473755) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520135) (lf 53332690034719)) (node (node (lf 114908697059469) (lf 8658083965) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 3219847) (lf 96218744414351) (lf 96218744414351)) (lf 12249124504285601103884) (lf 1876069)) (node (node (lf 31338296188949) (lf 3293455) (lf 31338296188949) (lf 31338296188949)) (lf 12416639127) (lf 132506252353681) (lf 62129722662989))))) (node (node (node (node (node (lf 141837671120900) (lf 59930162339885) (lf 141837671120900) (lf 141837671120900)) (node (lf 84628054252200188107210772) (lf 3522833) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12282290327) (lf 745559)) (node (node (lf 92919001325703) (lf 139104933028053) (lf 92919001325703) (lf 92919001325703)) (node (lf 86440483642843358226989070) (lf 3211577) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 4228243487) (lf 136903762043081)) (node (node (lf 95118293049483) (lf 69827243630683) (lf 95118293049483) (lf 95118293049483)) (node (lf 1026919682631049348) (lf 3375457) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1035945575462789254) (lf 53332689936415)) (node (node (lf 114908697043081) (lf 8658083953) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015105872015) (lf 3375485) (lf 105015105872015) (lf 105015105872015)) (lf 990906280989769924) (lf 7852564549))) (node (node (node (lf 9463472261) (lf 61029808201775) (lf 9463472261) (lf 9463472261)) (node (lf 50029859676187) (lf 3490073) (lf 50029859676187) (lf 50029859676187)) (lf 3825541145) (lf 14832804037)) (node (node (lf 7379454317793297612932) (lf 66528440148023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8191210140077751713934) (lf 3293509) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1144019321196298398) (lf 8255152219)) (node (node (lf 43431850270731) (lf 114852675792889672658419804) (lf 43431850270731) (lf 43431850270731)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (lf 12101532535098123534344) (lf 122609976598687)) (node (node (lf 46732801187861) (lf 141304358969569) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583686673) (lf 1277980) (lf 7583686673) (lf 7583686673)) (lf 12322920488879339946054) (lf 16040911047))) (node (node (node (lf 4764852231) (lf 131407411798191) (lf 4764852231) (lf 4764852231)) (node (lf 1286173) (lf 3440927) (lf 1286173) (lf 1286173)) (lf 8254906427) (lf 14967054551)) (node (node (lf 13624254603) (lf 2039929) (lf 13624254603) (lf 13624254603)) (node (lf 2214797329) (lf 3375437) (lf 2214797329) (lf 2214797329)) (lf 125907840344261) (lf 53332555767837)) (node (node (lf 113809185431691) (lf 69827243728959) (lf 113809185431691) (lf 113809185431691)) (node (lf 10994520702001000833034) (lf 3408241) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 43435877294091) (lf 123710025179345)) (node (node (lf 30238650343447) (lf 3260675) (lf 30238650343447) (lf 30238650343447)) (lf 1532087) (lf 131405532684431) (lf 66528037642281))) (node (node (node (lf 40133315338247) (lf 16175186128) (lf 40133315338247) (lf 40133315338247)) (node (lf 14832345243) (lf 3391789) (lf 14832345243) (lf 14832345243)) (lf 12148121757) (lf 48934106505241)) (node (node (lf 42332338626565) (lf 141303956283577) (lf 42332338626565) (lf 42332338626565)) (node (lf 1008894837687255184) (lf 3342675) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 56630687899719) (lf 121510330736797)) (node (node (lf 7600842271574581174406) (lf 140204310388927) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11068532857727317475340) (lf 3342711) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 42336231399437) (lf 9445746397716005191840)) (node (node (lf 100615985488007) (lf 3424519) (lf 100615985488007) (lf 100615985488007)) (lf 16443154581) (lf 123709085573265) (lf 16846282987)))) (node (node (node (node (lf 9262121092) (lf 1957999) (lf 9262121092) (lf 9262121092)) (node (lf 101715094462601) (lf 3277077) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 1744981)) (node (node (lf 92918464454789) (lf 136905641074869) (lf 92918464454789) (lf 92918464454789)) (node (lf 86441664369572614550765582) (lf 3277119) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823216705583) (lf 136904298930389)) (node (node (lf 112709673787525) (lf 13946297033705294348346) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540137479) (lf 3490145) (lf 56628540137479) (lf 56628540137479)) (lf 57729259987013) (lf 69825364451359)) (node (node (lf 936828446616682632) (lf 8658067577) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664260774) (lf 3473789) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 990904631520952460) (lf 16443547813))) (node (node (node (lf 10000375941) (lf 110621361574202983892762670) (lf 10000375941) (lf 10000375941)) (node (lf 50031738740763) (lf 3244315) (lf 50031738740763) (lf 50031738740763)) (lf 94300641405253634983526424) (lf 14295802005)) (node (node (lf 1006739467) (lf 13798732086115580952630) (lf 1006739467) (lf 1006739467)) (node (lf 53328528793629) (lf 3293511) (lf 53328528793629) (lf 53328528793629)) (lf 516129) (lf 6107521051)) (node (node (lf 43432789811215) (lf 14020102025498824900700) (lf 43432789811215) (lf 43432789811215)) (node (lf 89464347826474012186542088) (lf 3359083) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 114912455598217) (lf 1144037465621446814)) (node (node (lf 10182981059645284720644) (lf 141304224686305) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7583670289) (lf 1425454) (lf 7583670289) (lf 7583670289)) (lf 12322920488879339913230) (lf 15503777959))) (node (node (node (lf 9597689991) (lf 140203773255855) (lf 9597689991) (lf 9597689991)) (node (lf 18143888187405) (lf 3178789) (lf 18143888187405) (lf 18143888187405)) (lf 11585104751532957843482) (lf 14967038151)) (node (node (lf 11476885643) (lf 66528440295481) (lf 11476885643) (lf 11476885643)) (node (lf 88521357631633) (lf 3539277) (lf 88521357631633) (lf 88521357631633)) (lf 125907571875973) (lf 68725718556749)) (node (node (lf 96217938927759) (lf 69826975227967) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816082665643) (lf 3506545) (lf 102816082665643) (lf 102816082665643)) (lf 12175328519691929477130) (lf 123710025113761)) (node (node (lf 30238650327047) (lf 3326211) (lf 30238650327047) (lf 30238650327047)) (lf 7852204085) (lf 8781587041621250719886) (lf 108807456308923179341512744))) (node (node (node (lf 40133315338245) (lf 2007157) (lf 40133315338245) (lf 40133315338245)) (node (lf 10537312397) (lf 3211569) (lf 10537312397) (lf 10537312397)) (lf 102266662387868) (lf 53332287332377)) (node (node (lf 24740957888517) (lf 1153058410315284664) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773348923201055662084) (lf 3359063) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 56630151012359) (lf 1008927826794610844)) (node (node (lf 1140973581) (lf 9445881521099197104318) (lf 1140973581) (lf 1140973581)) (node (lf 11611185293) (lf 3449251) (lf 11611185293) (lf 11611185293)) (lf 59929625468997) (lf 843877)) (node (node (lf 963870386419851398) (lf 3440907) (lf 963870386419851398) (lf 963870386419851398)) (lf 7986421815) (lf 114912724066449) (lf 1126030764498567338)))) (node (node (node (node (lf 2483101701) (lf 62129856897103) (lf 2483101701) (lf 2483101701)) (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 7852433477)) (node (node (lf 110512261111941) (lf 1135043461982617780) (lf 110512261111941) (lf 110512261111941)) (node (lf 122606218076303) (lf 3440961) (lf 122606218076303) (lf 122606218076303)) (lf 140200551866543) (lf 136903762026649)) (node (node (lf 95118293049477) (lf 139105067163835) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617059377319) (lf 3195235) (lf 100617059377319) (lf 100617059377319)) (lf 57730333745221) (lf 69825364353055)) (node (node (lf 1220629) (lf 70926621089889) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 3383707) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 43435743043599) (lf 7986815079))) (node (node (node (lf 13221798021) (lf 140203907735783) (lf 13221798021) (lf 13221798021)) (node (lf 10404369013426366930954) (lf 3375389) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 101716973658265) (lf 6376071255)) (node (node (lf 1812062219) (lf 136905775440055) (lf 1812062219) (lf 1812062219)) (node (lf 53328528793617) (lf 3424585) (lf 53328528793617) (lf 53328528793617)) (lf 1613893) (lf 53332555817037)) (node (node (lf 25840603750407) (lf 16980599005) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716168319113) (lf 3260781) (lf 101716168319113) (lf 101716168319113)) (lf 7969930299079227113608) (lf 12986944728738600517664)) (node (node (lf 117108525703317) (lf 1157564759124345056) (lf 117108525703317) (lf 117108525703317)) (node (lf 925713) (lf 1835104) (lf 925713) (lf 925713)) (lf 122609439695047) (lf 66527500755017))) (node (node (node (lf 10134610055) (lf 1974385) (lf 10134610055) (lf 10134610055)) (node (lf 10478164982626875818004) (lf 3260711) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 2056379) (lf 14430036119)) (node (node (lf 1155085) (lf 66528305946681) (lf 1155085) (lf 1155085)) (node (lf 123705863954577) (lf 3457359) (lf 123705863954577) (lf 123705863954577)) (lf 954875284611965060) (lf 105180088500219139439820828)) (node (node (lf 113810124955787) (lf 115457138711704186634747966) (lf 113810124955787) (lf 113810124955787)) (node (lf 129204227498123) (lf 3228021) (lf 129204227498123) (lf 129204227498123)) (lf 129206375243915) (lf 123709890896033)) (node (node (lf 10256777044238889312262) (lf 3449251) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1515701) (lf 114912858317001) (lf 8255283307))) (node (node (node (lf 40133852274697) (lf 66528306044981) (lf 40133852274697) (lf 40133852274697)) (node (lf 34636696870935) (lf 3195187) (lf 34636696870935) (lf 34636696870935)) (lf 138550546104476) (lf 66526963769417)) (node (node (lf 80999653353768227677749252) (lf 1153058410180837560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119098552453) (lf 3211609) (lf 95119098552453) (lf 95119098552453)) (lf 127007486189767) (lf 1826911)) (node (node (lf 10035172900632860393480) (lf 70927023841401) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7449600047) (lf 3162491) (lf 7449600047) (lf 7449600047)) (lf 12249124504285601153092) (lf 1925349)) (node (node (lf 48929945346069) (lf 3260685) (lf 48929945346069) (lf 48929945346069)) (lf 7986405399) (lf 132506252353737) (lf 68726792478765)))) (node (node (node (node (lf 4630618117) (lf 69826438324303) (lf 4630618117) (lf 4630618117)) (node (lf 7969822190145161560200) (lf 3375385) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639541) (lf 14832836821)) (node (node (lf 110512261243017) (lf 69827109511255) (lf 110512261243017) (lf 110512261243017)) (node (lf 8191075032088930599054) (lf 3547567) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200551833759) (lf 136903761928345)) (node (node (lf 7527046286980976582794) (lf 139654822969530) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005875314855) (lf 3342691) (lf 127005875314855) (lf 127005875314855)) (lf 12101532535098123534404) (lf 140202833862863)) (node (node (lf 29138736029701) (lf 141304359002361) (lf 29138736029701) (lf 29138736029701)) (node (lf 3154452497) (lf 3506559) (lf 3154452497) (lf 3154452497)) (lf 61029271330887) (lf 7986798663))) (node (node (node (lf 1543577607) (lf 140203907735727) (lf 1543577607) (lf 1543577607)) (node (lf 102815008776331) (lf 3490077) (lf 102815008776331) (lf 102815008776331)) (lf 833265998702641304) (lf 7986667591)) (node (node (lf 80396297311661228071944203) (lf 140204310192311) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53328528777241) (lf 3244363) (lf 53328528777241) (lf 53328528777241)) (lf 46734143692805) (lf 51133398229021)) (node (node (lf 81604190059559036492267526) (lf 1153060609606975708) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 828755251310133384) (lf 3244399) (lf 828755251310133384) (lf 828755251310133384)) (lf 972891882211803272) (lf 12987084341976316444704)) (node (node (lf 954862087250813060) (lf 3195139) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 483383) (lf 2080894) (lf 483383) (lf 483383)) (lf 122609439694991) (lf 62129454227529))) (node (node (node (lf 13356032135) (lf 13577380161132323242088) (lf 13356032135) (lf 13356032135)) (node (lf 88521223397525) (lf 3244331) (lf 88521223397525) (lf 88521223397525)) (lf 16845856923) (lf 53332287348809)) (node (node (lf 24740957888523) (lf 113643749955258445950812216) (lf 24740957888523) (lf 24740957888523)) (node (lf 123705863905425) (lf 3195219) (lf 123705863905425) (lf 123705863905425)) (lf 1630279) (lf 139103322218701)) (node (node (lf 113811198697607) (lf 141304358887647) (lf 113811198697607) (lf 113811198697607)) (node (lf 1053944578930204810) (lf 3211639) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 128656686538890) (lf 141302345441441)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (lf 1482901) (lf 123709085573321) (lf 7449960523))) (node (node (node (lf 79791760605869319544422404) (lf 68727329169461) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 52231030431771) (lf 3326259) (lf 52231030431771) (lf 52231030431771)) (lf 8523341883) (lf 103972048106303450790821912)) (node (node (lf 81000834017453136398098436) (lf 69827377979451) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 125905424130181) (lf 3490139) (lf 125905424130181) (lf 125905424130181)) (lf 127008023109831) (lf 53332690001999)) (node (node (lf 88520417992841) (lf 70927023808625) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403384971431) (lf 3244411) (lf 131403384971431) (lf 131403384971431)) (lf 121509793849541) (lf 7852597349)) (node (node (lf 31337759285257) (lf 3375377) (lf 31337759285257) (lf 31337759285257)) (lf 16577405111) (lf 8855446076609906966728) (lf 68727060930637))))) (node (node (node (node (node (lf 1106053) (lf 68726792233005) (lf 1106053) (lf 1106053)) (node (lf 84628054252200188107210760) (lf 3178773) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16577388711) (lf 185823505596500)) (node (node (lf 110511187370119) (lf 139104933028021) (lf 110511187370119) (lf 110511187370119)) (node (lf 86441664234464075638292494) (lf 3359035) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 8523341871) (lf 119311441666201)) (node (node (lf 112711552835723) (lf 69827243630651) (lf 112711552835723) (lf 112711552835723)) (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (lf 1035945575865442438) (lf 69825498701855)) (node (node (lf 114909770817677) (lf 8658083937) (lf 114909770817677) (lf 114909770817677)) (node (lf 131404458746023) (lf 3391869) (lf 131404458746023) (lf 131404458746023)) (lf 8117504253868195217548) (lf 6778560549))) (node (node (node (lf 10000343173) (lf 69826438094895) (lf 10000343173) (lf 10000343173)) (node (lf 50029725442059) (lf 3522841) (lf 50029725442059) (lf 50029725442059)) (lf 8120639529) (lf 16443482325)) (node (node (lf 7379454317793767399558) (lf 69826975162455) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1318945) (lf 3342661) (lf 1318945) (lf 1318945)) (lf 516153) (lf 6241869851)) (node (node (lf 17043571204103) (lf 14020102025499227619436) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825541129) (lf 3539303) (lf 3825541129) (lf 3825541129)) (lf 12101532535098123517960) (lf 140202699579551)) (node (node (lf 10182836931263069331460) (lf 141304358904033) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 368681) (lf 1294366) (lf 368681) (lf 368681)) (lf 12322848423038629232654) (lf 16040911015))) (node (node (node (lf 2617434119) (lf 140203773452495) (lf 2617434119) (lf 2617434119)) (node (lf 15944730714125) (lf 3473695) (lf 15944730714125) (lf 15944730714125)) (lf 3959775259) (lf 14564384967)) (node (node (lf 10403045515) (lf 66528440393833) (lf 10403045515) (lf 10403045515)) (node (lf 6509830169) (lf 3391821) (lf 6509830169) (lf 6509830169)) (lf 112713432342661) (lf 68725987057741)) (node (node (lf 87420906365063) (lf 69827243663423) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994736874783114616842) (lf 3441009) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 50032947060747) (lf 141302345490649)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 12483739828) (lf 131406606491791) (lf 62129453998121))) (node (node (node (lf 40133852209159) (lf 140753663541456) (lf 40133852209159) (lf 40133852209159)) (node (lf 10805813397) (lf 3359023) (lf 10805813397) (lf 10805813397)) (lf 16980025517) (lf 66526426882073)) (node (node (lf 24740957921293) (lf 136905641107641) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351717) (lf 3391829) (lf 1351717) (lf 1351717)) (lf 56629748359175) (lf 139103053717661)) (node (node (lf 7600842271574514024582) (lf 9445881521099734106334) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11611234469) (lf 3375481) (lf 11611234469) (lf 11611234469)) (lf 59929625469003) (lf 9445746397716005126304)) (node (node (lf 118208171532423) (lf 3457287) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 132505178595473) (lf 16040943819)))) (node (node (node (node (lf 1089541) (lf 69826572574827) (lf 1089541) (lf 1089541)) (node (lf 119307817394325) (lf 3293461) (lf 119307817394325) (lf 119307817394325)) (lf 3825655849) (lf 5973385237)) (node (node (lf 110510650499205) (lf 139104664461525) (lf 110510650499205) (lf 110510650499205)) (node (lf 122608365609119) (lf 3350935) (lf 122608365609119) (lf 122608365609119)) (lf 69823216607263) (lf 123709622493337)) (node (node (lf 95118293082253) (lf 13946306040904549089338) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012546469894) (lf 3514795) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 40136939708425) (lf 69825364418639)) (node (node (lf 936836693155233932) (lf 70926889525345) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1071952929991475342) (lf 3506557) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 990906280989720716) (lf 15369543845))) (node (node (node (lf 11074117765) (lf 140203907735787) (lf 11074117765) (lf 11074117765)) (node (lf 50031738707979) (lf 3277083) (lf 50031738707979) (lf 50031738707979)) (lf 101717107875993) (lf 16443416725)) (node (node (lf 1812045835) (lf 140204444672231) (lf 1812045835) (lf 1812045835)) (node (lf 2214846489) (lf 3342663) (lf 2214846489) (lf 2214846489)) (lf 466977) (lf 8255135771)) (node (node (lf 43433863553039) (lf 17249050875) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716168335525) (lf 3391851) (lf 101716168335525) (lf 101716168335525)) (lf 119310502109321) (lf 1144036915261587614)) (node (node (lf 10182981059645553156100) (lf 141303956250849) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 335889) (lf 1638472) (lf 335889) (lf 335889)) (lf 100949364644899552838074382) (lf 1108016365720617126))) (node (node (node (lf 10134560903) (lf 9372026984762366017742) (lf 10134560903) (lf 10134560903)) (node (lf 51129237020685) (lf 3260709) (lf 51129237020685) (lf 51129237020685)) (lf 1564859) (lf 16577716439)) (node (node (lf 13624369291) (lf 66528440164409) (lf 13624369291) (lf 13624369291)) (node (lf 123705863954589) (lf 3359055) (lf 123705863954589) (lf 123705863954589)) (lf 125908377247941) (lf 51132995575837)) (node (node (lf 113810124972175) (lf 69826975096895) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218878664843) (lf 3539313) (lf 96218878664843) (lf 96218878664843)) (lf 12175328519692063694858) (lf 141302345490593)) (node (node (lf 47830836371463) (lf 3350935) (lf 47830836371463) (lf 47830836371463)) (lf 3557072917) (lf 8781650092566125297806) (lf 108807751456828358694338600))) (node (node (node (lf 22541666164741) (lf 68727597867109) (lf 22541666164741) (lf 22541666164741)) (node (lf 8117288054694580748428) (lf 3260721) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 138550948823212) (lf 66526426865737)) (node (node (lf 42333143932933) (lf 9445854497302812229816) (lf 42333143932933) (lf 42333143932933)) (node (lf 10773348927599102173188) (lf 3424599) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12027736550504451858438) (lf 1135030266232471708)) (node (node (lf 1140973577) (lf 9445881518900173848766) (lf 1140973577) (lf 1140973577)) (node (lf 95119165653132) (lf 3473785) (lf 95119165653132) (lf 95119165653132)) (lf 51132458639373) (lf 876645)) (node (node (lf 1253401) (lf 3457291) (lf 1253401) (lf 1253401)) (lf 4228309015) (lf 132506252353741) (lf 68727060930667)))) (node (node (node (node (lf 4630585349) (lf 69826572574799) (lf 4630585349) (lf 4630585349)) (node (lf 7969822190145161576596) (lf 3277079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 5704818709)) (node (node (lf 92919001391241) (lf 1135041811574325428) (lf 92919001391241) (lf 92919001391241)) (node (lf 122606218043535) (lf 3473729) (lf 122606218043535) (lf 122606218043535)) (lf 140200551866527) (lf 136904298930377)) (node (node (lf 112711552835717) (lf 140204578791611) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218610196615) (lf 3228003) (lf 96218610196615) (lf 96218610196615)) (lf 48933166948361) (lf 123710025162959)) (node (node (lf 15944596496389) (lf 8658034801) (lf 15944596496389) (lf 15944596496389)) (node (lf 385069) (lf 3408255) (lf 385069) (lf 385069)) (lf 61029271330891) (lf 7047274567))) (node (node (node (lf 7231862348606289805445) (lf 132507192058063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404369013426501148682) (lf 3391773) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 136901614280873) (lf 7986683991)) (node (node (lf 5033287691) (lf 136905775308983) (lf 5033287691) (lf 5033287691)) (node (lf 6509830175) (lf 3457353) (lf 6509830175) (lf 6509830175)) (lf 46734412161093) (lf 68725987057755)) (node (node (lf 43432789794823) (lf 17249050869) (lf 43432789794823) (lf 43432789794823)) (node (lf 828755251310133384) (lf 3342701) (lf 828755251310133384) (lf 828755251310133384)) (lf 936859236700815496) (lf 106390194929471084095537184)) (node (node (lf 117110136316053) (lf 1157563659344281824) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124825265393434640) (lf 1966192) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 131405532717255) (lf 66527500754985))) (node (node (node (lf 11208351879) (lf 7584211053) (lf 11208351879) (lf 11208351879)) (node (lf 10478164982626875817996) (lf 3309863) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12819325099) (lf 16577650839)) (node (node (lf 15944059559947) (lf 66527500640313) (lf 15944059559947) (lf 15944059559947)) (node (lf 88521223381137) (lf 3490127) (lf 88521223381137) (lf 88521223381137)) (lf 1026932878649892996) (lf 123709890928845)) (node (node (lf 113811198697611) (lf 115457138711704186634616894) (lf 113811198697611) (lf 113811198697611)) (node (lf 102816082649227) (lf 3277173) (lf 102816082649227) (lf 102816082649227)) (lf 129206509461643) (lf 141302345474209)) (node (node (lf 10256777044239291965446) (lf 3457285) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12416622757) (lf 123709085573325) (lf 7315742795))) (node (node (node (lf 40134926016521) (lf 66528305913909) (lf 40134926016521) (lf 40134926016521)) (node (lf 52228882915351) (lf 3227955) (lf 52228882915351) (lf 52228882915351)) (lf 1564735) (lf 53332287234073)) (node (node (lf 81000833945388945089052676) (lf 2056315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (lf 113812943986823) (lf 53332690034767)) (node (node (lf 79724190736521) (lf 70927023841393) (lf 79724190736521) (lf 79724190736521)) (node (lf 91277957943849737030778894) (lf 3187075) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12249052438445024641036) (lf 1925351)) (node (node (lf 31337759301641) (lf 3293453) (lf 31337759301641) (lf 31337759301641)) (lf 12819308727) (lf 123709085524113) (lf 59930564993069)))) (node (node (node (node (lf 2483200005) (lf 69826438324271) (lf 2483200005) (lf 2483200005)) (node (lf 1269787) (lf 3408153) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 14564368581)) (node (node (lf 6198790635083801870468) (lf 69827109511223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8191210140627843104918) (lf 3178821) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551768223) (lf 9150593986187843240136)) (node (node (lf 7527046286980976582788) (lf 2072701) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127004935774343) (lf 3391845) (lf 127004935774343) (lf 127004935774343)) (lf 12101460469257547055112) (lf 123710025097375)) (node (node (lf 46732801155093) (lf 141304359002353) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583686697) (lf 3539327) (lf 7583686697) (lf 7583686697)) (lf 52232104501263) (lf 6912794663))) (node (node (node (lf 2617319431) (lf 132507191861423) (lf 2617319431) (lf 2617319431)) (node (lf 102265185861787) (lf 3522845) (lf 102265185861787) (lf 102265185861787)) (lf 1116994424628740248) (lf 5839052823)) (node (node (lf 9597722763) (lf 135805189939383) (lf 9597722763) (lf 9597722763)) (node (lf 2214830097) (lf 3260747) (lf 2214830097) (lf 2214830097)) (lf 11953940565910847266820) (lf 68725718605853)) (node (node (lf 81605370723237347941498886) (lf 2089087) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101166412513416) (lf 3260783) (lf 101166412513416) (lf 101166412513416)) (lf 1663051) (lf 123710025212113)) (node (node (lf 954862087519248516) (lf 3219847) (lf 954862087519248516) (lf 954862087519248516)) (lf 168229171806260) (lf 131405532717199) (lf 66527500738633))) (node (node (node (lf 7305658333200028598407) (lf 141303419363537) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10805813403) (lf 3260715) (lf 10805813403) (lf 10805813403)) (lf 12550774941) (lf 66526963769431)) (node (node (lf 42333143932939) (lf 113643749955258445145505848) (lf 42333143932939) (lf 42333143932939)) (node (lf 1008894837821505688) (lf 3227987) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 47834058006599) (lf 123709890863261)) (node (node (lf 113811198828687) (lf 141304358887615) (lf 113811198828687) (lf 113811198828687)) (node (lf 1053944579064422538) (lf 3252619) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1679437) (lf 141302345375905)) (node (node (lf 100615582834823) (lf 3358983) (lf 100615582834823) (lf 100615582834823)) (lf 2007221) (lf 132505178595529) (lf 8255266891))) (node (node (node (lf 84122371432583) (lf 13724918087123332661300) (lf 84122371432583) (lf 84122371432583)) (node (lf 34636696838159) (lf 3391797) (lf 34636696838159) (lf 34636696838159)) (lf 4228309039) (lf 123709622509769)) (node (node (lf 86321394720907) (lf 68727732002907) (lf 86321394720907) (lf 86321394720907)) (node (lf 125905692565637) (lf 3178845) (lf 125905692565637) (lf 125905692565637)) (lf 118211393151111) (lf 69825498701911)) (node (node (lf 114908697059465) (lf 70927023808609) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015105904783) (lf 3277179) (lf 105015105904783) (lf 105015105904783)) (lf 112713566560397) (lf 7047258181)) (node (node (lf 48932092846101) (lf 3408145) (lf 48932092846101) (lf 48932092846101)) (lf 12819292327) (lf 8265082710607389065360) (lf 68727060930605))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3541238ba5043e31245dd826f015e00645d18c9f190e09c4669cc93197d33461e8892c999f0f2c1e88c7f896631fc4964cbf842e087402781ec99732ed40ca80d5048e2e9410f8c491776264c13786b302e602bc00c8477089e0f1c1e48465175632fc1d58bb719721824375855f01ee27c44f98c9f1376270c5148a0b035e180c1198271199e1292665c9a3177132e61238173032a03545d2821f04de1acc6248bbb176a264c23b844f078e11945d583ab176e32fc65c8271094a332c667c9a3199b33245dc4c698d5e31a2665c19501aa091c5d2821f089e0f1c1e4826f015e00645d181a7140e26ec4dc80050c1600e430e81ed042d32fe0ca80d5048e2e9410f844f078e0f7c1e48477176a31245dd899304de1acc0b980af003232fc30486eb0abe03dc4f889f3193e26ec4e18a29141606bc301823304e212946648bb9116223b265fcbb5197232fc3054cc9885219e4663c4b31532276c586873c998b09dc0f981f5198712cc39b8a9919832c3c5864cbf84e2065406a8247174a087c22783c708ca2eac1ef83c908ee31245dd899304de1acc0b980af0032183430e86e5035e2ec45038807137626e45148005007207b410b8ba311ea2ee421484b3152627445c3892b08961abc11a4cbd96962a5a65dcb6d144132e60ca80d5048e2e9410f844f078e11945d583c908ee31245dd8ba104de05cc05780190c1632165da89930d662e940ca860d0dca06bc5d88a07100e26ec5148c85046208cc22586a9125632de5c389d115262c1c25981ff0e6d32d638c896b12de1f9448d4cb3977230cc6574a5b93ba296a658c9dd172132be45b88f2995b2e545c94cab91fa1abc11a8a2d138629dc56f83bf033e181a654c683042d329e32d8675043a329604c8bae994718743754ca197122e1a64fc9f113e626ec4e18a291416069c0d483bb193b180c11a4c9b8db6182c0f4871b053d32660478bae992f2d245a58b0a992b25ac5de4c938c3a182a5ffcbff170d324620488b3053e0a6c0a7872a991f1874322860a82e7065406a8247174a087c153826f02e62eec37086e718922ed430582c7056e0b245d18ba71742322e0ed8c8b00fe051c10a86450539322e0ed8c8b0c8a0a7c14e83f70282084c646c08b0019322e0ed8217042a0fdc045829b02820032644c40d084e31ec1094c75916e10cc34488ee82e70a9c12380af003205cc5da82c7056e0b2464389f318ea270c1dd8a0b034d321e5d0891f032a03541238ba5043e09bc057801901ee03d42af8c851376281c0d4860d0dd532161b0855f1746247c5148231088211bc37583d50c3a320e10e8097074e2ea2637c95712b21e6c4554173848e02bc00c8c6f02e531fe5c38b89152505ce12380af003205cc4f889f31376270c5148c7e98e70fdc10b4173815e091c00c817318e532061fb83c698ff282c0d781a70c060abc1194c7381ea0eac6398bb698fb1034207821d18f7025c5d44c79925224ac3c0887e98ef22c44794c6f877631bc63ac9f113e626ec4e18a29141608d41188603055e06a2637cc6f176e091c057801918e70a9c06a8173174203d42fd8397074e064c0c78bad18e32ea40468c3098df0eec12380af003231bc4dd8a29046a08c430182af0352283463689f5938e27d2637c247015e00644f88c6d87560ed407a4c6b925624b447e88fb07a231a630c8c67846a06bc5148b77140d319623b8489174e05341514c63898e14f2630c3fd07ee25aa62fc3c3078a10f262ecc5d0e3630cc629876a98bb30cc3b44c5b8e3a21340a885e50ba130de4068817186e0e4262cc2dd0435315e0f881f50a4d31561a8834d0ef22fbc45788ec987b125461e4395978e1574068839498a71b643054c518e3222c44b54c4b9106312c61688b112d1313e2fb86970a75313638e884d12d9312e442860a989311a423183c6988f07040ca81f1188b084c5d14c43910623b2620c843122225a2619c681186530fe4b3896f122630f624d83c69877065c0cd8c04987312ec25b8c05800a30143034c3782a22eca61ac7670ed61914619c68d0c1530c60a48143001930be090815105161c545d94c2d908621243bc4c2b92e625ec5de8c29907a21a2613c86f11c113ee29e853b098a131c3bc84fb001930962f4868b0a7a14ec3b084c30c9a182a611c92d11c230865c38b8916d1307e5838c1d97122b1a60dc151031930665878b8e982f179c39a8c158e0a2eca609c867176d304658d8770981f2ddc5a84c0d8e3a1d82605c00513962722604c73b0e7a1c143648bb30bb62ec2603c005180b2b84601cb41138930064b38bbc97ff2e245834bfd88f612ca5fdc83317592fe65838bf7971228da5fac73b17e729045ca8b0497e320f45de4bef886e10c41e34beb8f862faa5f6c9970f8a23825f5c99711c12fa6261858e8d1719fc345860a97cf0b545d04be58d961cf25f1c47d130e12ca5f0c79b07ea19043038add15c226fc4e38b5d163222b4407877097bf04041a7836e97bb15442c54bdb856e11ec37d822d05122f66145804303a92f5e1d883a317ab2ea418c8bac97a7175426385c917a3154c0064bcf8dee1bf4303433d867a2ea25e6c7c30cea14725e5c4f30992182a5e4c5ed098a163a5e3c0cb0ab92f162e485d10196156a5e1c5d10ba6176c2ad4bc191c223641f688ac977f149c28e804109e1) (ReplayFast.packedGroup 6 0x2ec40758bab08be32141da83a102e20ebc5db8bad175234945dc84290cf21cf45848b0d13aa276c5108a991a4f081c13a84b29a4b0c545f788f11a0f0ce420188b505ee0d9c3bc8833071933b6123882b015e006464f8ced1a0d073624081cd0519348e39e87390c1e1bec0d48d1f8c0e281c5bb8ada99db33b45dc8a2b176a091c5d2819501aa087c137882b1a122eec4c98173015e00642af80eb1756321468f86ea9a430bdc3c84d1f97461acc0ca860d0c3a06a450389bb1372001401c81271a360e841d78bad175210bc18a809d0122085c5d7800d080219d41a7873d07160e345828157101a27845d98acf0e0a347627185ac9a3708541fd821c99db00640578247193e20ac6768d069a330efc5038d1796ee29ca676c247174a065406a821f04de20ac684855f01d62eac6428ced0dd5344e41c88330ef1341604e8ba899db2e8c21981950c3a189c10b840911e128ae5da8247174a065406a821f04de20ac6848bbb132605cc057801918ce34146768a2b177133b6123882b003202bc6338ced1a26341a68ac1af140e283c4dd89cb14522d64118844b18f1344e1238ba5032a035410f826f105633666848cd89a231984336860699db091c5d2819501aa087c137882b174e182430e86270dca2ec40758bab08be321467688f117de343e1d78ba89a1311ac3748bab01d62ec2515c4290cf228ac6844d0d8382081a515cba70d662ed45d280af043e18243728bb101d61cf45d58b09161a32144ea89db07ce288454c84b308ee110c1d0817104622eb41038a2b038226fc14f829b1516057c2488d0b927e1caa684ccd91a0d34164158019015e091c6338d051a0f0ea407d4d05976a20ac682819501aa091c5d2821f19b209ba682cba3174e065406a8247174a087c13786b302e602bc00c860d0c3a1b940d48bb1140e03ac4dd8bab14523214118823303b6110c35482171a071ce42068d01962233fe64884b299fb181c0d78cfb8d5e0f444944cf98cae193c14f4cf791da192447a4cf5835e33ce2258619125133c65858cef9696280a65eccbd140533b620488b308060a7c14d872b02be33a61d08bac99b3157c3754c9193ba2a6a630c8f3177130664dd8adb0c0d2fb65868c19125524d664888f290572e840ca80d5048e2e9410f826f176a05cc00c882b07820f141f38ce917761b9c2358939126a24ec5d5860b19b231845f68477091212145de8bad117a25a441e8ceb87562eda630c999130e2ee45de88b711da318432288ea994b20bc3bc4bed832a2e9410f826f0d6633645f68ca5081a0ff42598a9913b62c3439e865b0cf233164758bb8994b329454c89db161a1cf432d8679194f23d45dc4ca5896610a45dc8c75916e23b25f6c633032a2e8c0f18c751772266464484b3152a2a644ea89db16d62c34653842f07ee2ea45f681a9140e26ec56d86070df61cdc32d8675194a08525f6c9990c1e186439b8bed0dea33145db4ca7994e1cf265bc9db196d336610f8ba703d2336424c8cd699d3065406a8247174a087c13786b302e602bc00c891f08de0d8407a89f113e6327c6338ce79376270c5148a7314163352670cce109653396046800c99ab264c672844319a933964c98ce5077e06bc225866d0c3224a45ff873c99cb0eec1e5823509661bec671ca9b0e7231fe4ee8b109057065406a8247174a087c13786b3176a05cc057801918922eec6428bab105610341ea846f0882113c63f8363190d338654d8cb11251337e5d886e50c15321e4c98c69090209f464389d1170e24ac49686af07a2333e11a8cc9877e32e65168b5f14ed321e4c98cc898d312cc6678a9313a22e1c4958c69125931fe0ca80d5048e2e9410f8c4917762e841378173015e006463380f7190e157c0f78c7f13471824375482b976a065406a8247174a087c6248bbb132609bc3598173015e006465c882b0c121bac2af80f713e226ec5148a7318ce268c221848119ab09f411a83bf0d5e0f444948b8713a233265838738934702bc00c82470abe03dc4f889bb193e319c4f989c3141628a45d2819501aa087c6428bab18922eec4c9826f0d6605cc6648bb919aa0d8c4d14cb7961a1ce24d1cc67193e32dc1d58bbd13462eda66ac247174a065406a821f190a2eac13786b302e602bc00c8363174a31245dd8993199e32dc0d78bbd0c0622c411a88ed08820f7c1e34c6793e6270c50589f1137628a411882330776180c0d7482b848e2e940ca80d5043e32145d58bb518922eec5d0826f02e602bc00c8cd503de31fc415844304fa182c4c986b3174a18343728bb1100e1ce458389d1170e24ac49686af07a2319a66ec6790e6e2c1c4e88b87125624b4357887318cd33365a58b48905706545d2821f04de07bc63f8bb51056182a65bc99318d61c1c65b4cc58e0e1c145de8bb3107625b2415c195174a087c13786b318922eec4c98c851756183430e86270dca2ec44038cdd199e33344c98cc5075606bc5db8a07134626ec5de88f113722ce463587071132230c0028b850f2627845208b93051a255c4ad8135026e23e44154cdd932623d46664cdb976620ec5db4c7f974a32145d58c491776087c5d3860b18fe110c1188a2d13862704002803903d6336614d814d19af0e5c5d64c8588ca117c1e34c7f976a264c3598ba50dca32145d883cb07a2201c63f4cd5832a)) (q (ReplayFast.packedGroup 6 0x6545d2821f05b609bc3a989730db6182c31986df17621b845dd86b3134a269c5dc8bb708521ff46588485175a0ec40c98c71031d319e1238ba5035203545d082db015e00645d38c6701ea0e5c0c7814d1759320e0ca80d5048e2e9410f81a917420b6c13787510e8225cc36d860b0c661b7c5d886e117761acc0b980af00322e8c64f80f5100e35645d38d61177a1224658840d1905358600c80af048e327c0d489a718da2eda6accc8b03ba32a414f83d5089e0f1a635c247174a06a40ca80d5043e2e8416d826f0dbe2ec43708bbb0db6182c3598173015e00646ac8d61176e26443fe8d65177a31ac5c389d11526358c24484b3081a0eac5d58c85196710a46594d63848e358a6b2c247174a06a40ca80d5043e2e8416d826f0dbe2ec43708bbb1ac22edc3fe89910db6182c31986b302e602bc00c87191aca359c5dc84291ad232c423b8481196a33b444c892d18422372658c4b318d22a6c6588cf49ad3196c33d87690bee2eba6b3cc33116223cc65a8c8187aa113c6404d65848e35845db8d63815e00646338c6c9ac32e840d48d5f8bf621aa65ac71912d6115465a4d11891235745488a9513c227545208a21051a34440f98ced19c135760ff81f51a5334a42594d5b972a29026acc247174a06a40ca80d5043e2e8416d826f0dbe2ec43708bbb0db6182c3598173015e00645d18c9f0d0603d41b088071ab21da42fd8cea9ab32eec0ca871b0e3219445d38bbd195225ec244840d07aa31a4220846e9aaf2d744554d39846a34e43034d5597520c545d6483b901a20ec2d58bb286c720ec43141a9835225cc1b18bb51336261c69ecbb71a7a2ef26a9c9c10009354669880049a7b0e8469e44f18a4e147c3cb84f09a971f544874cf5877a352a171cd1105c626ec503882b19ea0f2c1e882071252070c3578d4f800a08d469bcd37138134be41888370ef134564358bb69467273c5194d11838a0a341f4820699eb0efc0d78a770c06270c516823490570eec67a42e3937233ec00284430386049c14641a9848e2e941b181a904672eec118c3a908d62eaa0d4c36302d220ac5da8173048e02bc00c81a903de0b8c1388c67075205c407d86c704621ce439e86a9046634e46884cab96be2b7a118c6c7160e2c2458689d113aa276c5c38a21153234544dd8a07195612cc2218231145a270c4e08a7715be0014697819f19fa19846a6c1c9040d34be2218d2f077e0fbc1034cab8d8e34544dd8a07160e27445c38411083606bc30086030c3234ac11989290fe628cc2258cab1a9d34565148d15077a08c268acb0d13b62a6458389d1170e28a467d82330776110c3018d1519e710a425941a986c620ac5da8173048e2e9405780191746327c1658ba7075205b407d86c71a462c145838b0d13c227444ed8a41170e2a646798489035133ce2598d4d07961bec38081a7140e26ec5148adb046a33cc30341a98886120467d89bb140e069c0d483d10c0624b449482350fe628cc6a7c90f139e2e0a67dca2914e608d467d83be9a9b12cc14683cb07d6069c50389bb137229cc00283bf039e352e2258ced1251352641e8c3d0719351e1b383389a47348c380873886c720ac5da8247174a2e841b189731336264c4c38bb717762ef42358c4908d22eac1cb83a710d62eb45d48181062a350a6a0c51f1a7f2b3c5ca8ab09a631a9c30989b91a7e27021b1c247174a2ed44158ba105ae2e8c1668ba706c62eec624846b175611a40b980af003234c430986a71a8a344430387010e762c2458689d513b62ad454c83ab072e0e9c5db8bad17520c546a081810be6179c2fc8d4317622ecc5d78bbd0ade137c244851f03fa12ca68ccd19035d3516353861315b62b7c69fc9bb1386281c5168d3e9a632eac5d282cd174e0b5c5d183ab072e0e9c5db8bad17520c54698873d161a276c54c8d41031206046a18bbd091212cc206833e9a8730f441e83929a832eac1d58bb71a822ef42448d33096535064cf886a9a6319dc33c8baf177217e469843639a820d8a670c489195633826a0c247015e006436186c70d4e03dc4f889f31376270c5148a0b1a7f08d41dd81ae9a7b33545d6496780f2081a498c8b1081a310c47988ed0c8a24c44b38d3b906a329269ccadf1a6f2d7c5164d35907621a2699c429177234c64d4886a9a5f19b433c81af140e283c4dd89cb15b62d6468886af18f134b62fc8bae99bb2ef466ac83d10c5327653983be990f2ebc5bac5f910d51dbe1df8a7314ee26ec4e18a07145a1dba1b1c173048e02bc00c8b7501ee03d44038d2b06c62ee421486790e7a2c1c58689d113b62e1c54c892b0966112c13e8cdc96eb27c44f989bb138628a45398a0b19aa0ee41de876f993a06ba1b1c173048e02bc00c83630ede0eec1e58c868edf34ac46281af140e283c4dd89cb15b62dd45ac8d2d0e7a2c1c4e88b87125a24ac635887f08961abc3b7890e9a5b07fc688822d190d34ae33686190e7a2ffe5ff892c99db0f4430c81af140e26ec5398adb077e08b43034ce7889624a266cca0d1457300c002482b848e2e940ca80d5043e09bc4158d0917761acc5da8173015e00645158ced19b20ea45d580fb190a27c44f983e719cd34a654c828d1493276c5244cd9976a065406a8247174a087c137882b145633b466c8247174a34245dd89930d6605cc30e86270dca) (q (ReplayFast.packedGroup 6 0x2ea25f4c18b068205040a3893585ea003219bc265059a2fa419b86e7127631d43054337878a0f0423789350c3a182c0f48645053e0a741ff8141028e003417a808d066d24d665788f3080624d25f4c265059a31245f48c8b11e6192c3228c71053d322e67c86570c9e31c622784a3029a0a72634cbb9174a0b3420681951746319e51481730c15309630e88f295ff1034214842717462ea4644809703ba2bfa171cbbd174a2e9c166840d04ca0b8c2148bb9184a22cc479861d0c16127439381e9053d309613282cd189232145d58c2517d32fa466f4c258e4e22c4479864b053e127c66b4be98abe1bae0b986ea85c72e945d382cd081a06545d18be9032a10341668ba3177228a43058195081a0b341328ba3184a312437282e2984b322c0ed8c93042d2fa6644842703ba2ea404b8aff99260872514c6891057077410b42e3848e1baa13bc18f032605046464247977208ce20681738c3a189c47a416b848e2e946338233048e2e940ca821f02d606a461282cf174e31c463382e317722fa44b98173015e00646348bbd091212cc4158a9115262a544f089d113aa29045c38a211452303457f8d1119ea09dc35486731a7131a60b581a918d2319a612cc71032a087c1238ba50352319c0b582e317722fa44b98173015e006406a826f0d661b8436f86db17762ec430580eb0c662eac64283e7184a33b46708bbd18d3269c67d4c25848e2e940ca80d5043e319c0d4826f0dbe2ec40758bab190a326c5d34be981aa10342148ba305b209bc36f86db0ea22ec4305821701d6078c5eecc8517550b8e0b58c67035226bc67d416b848e2e940b58c6705c62ee44c6823285c7091c5d28c67046603540ca821f048e2e940d4816b05c6319c4bd8991177a2edc1d483a117562eb42328c3d190a22cc6ac4b0188aa113c4b448bd97ba2eca2eecc3311e90b8e13786e10db62eec305897b131a2ef46b38bb884f70ed468a416b98ce091c5d2823318ce31c46548ba7048e2e9445e826b04f62ee421482e3177a12240b984b3152627445c38a9513aa288461281a902e6091c5d280af003203540938273025a05ac0028207176626e44e28d310cb6199c339867b1376271c5d78a0715c2177467e876117761c5c235860b175603ac5f48bb084f7091c5d28c670466319c6388ca9174e0b8c5de8489118a2c040b984b3152227845c98a9513aa288413d8247174a30960578019105630341d48bab190a0f9c6768aff19c120ae54989d1170e2a444f08a41048e02bc00c80631aa220aa57fc6130d4e2bfa13dc173048e02bc00c812704e605ac13d8005040e26e44de89c10c1e26ec4df89c3140e2d7451681af07720eec11a86050d5e31ba580cc71084a2ea420688bd18ce06a41238ba5076a0ea41d08bb717562eb46428cb3062a341a57fcd450c0d28a60b68c6685c7091c5d28c6705c608ca3b7c3a917551b566128bae85c722f46548ba718e2319c0d4873102e6091c5d280af00320b8c30986a71a8a34c43038005038e018c580847708861204242876f046a2eb41e583d1145226ec57f86d501d62eac64283b5176e356444c88b31772199c46e8207144b2dc45878a24960332a45d38c67015e006412382e31a6200140938c7100c6184c3538d450c0e22f40b98c0d076a10a45db8b01177130360e384b315222a544f089d5148228841468635040d2c06353861318e2319c0d48731048e2e9400c841b035e282c4e18b010daa03ac5d58c85116632ca171cc7105c610a465a8bb885c722f46548ba718ce06a41238ba5015e0064171847708861204242876f175a0f241da83a9075e2edc5d58ba91ac23212171c247174a22f41358ca9174e31c463381a902e602bc00c84b315222a4c4f089d114822e1c6348d63176220ac17185ef19f50b8e2598a9513aa28841718273025a303410342e389662a544ea8a21152627445c38a9113c2290413b865b1aba1bd43b04277840e09dc171482b82e6091c057801900c605ac0f88005051a26e44e086a91376270c5038a2d105608d26b1c247174a22f463381a901d61ff45d58bb708ca32141d083af175a2ea461e8d619ab20c541fe8d471a9130365d9865b181928c65818a309ab320f44b7874d10cd32d663381a9196a2ec467d85ef10d531a6495844b18d132d66338cb519f70ed45db4cb5848e2e9463380eb1756321422f846507420ebc5d68ba9062a35245f78d46996710344798cb18eb621aa45ecca9174e31c463381a902e6091c5d280af043e00640ca80d504de1acc37086df0db6182c5dd8bb10c6603ac5d58c8507ce33b445e8bbd19c2103465948bd848e2e940ca80d5043e319c0d4826f0dbe2ec40758bab190a119436d860b0dc222f465a8c3d19d132a663381a9048e2e9410f819501aa0b3c13786df176203ac5d58c851937326c64fc49919d1320e2fa8bae98e3319c0d48247174a087c0ca80d517460b6413786df0db6182c5d880eb175632140f18ca918d710bc6874c67835205cc1238ba5015e087c00c819501aa2e8416d826f18d625cc3a98c8318ce31c45de8489193e10a42128bb9175226bc5db8193031e0e8c0468c311759327e1238ba50352065406a821f17420b6c13786db0c1618cc36f8bb10dc22eec3598173015e006465884b3100e2a4c5d580f513a232144f88b8707ce26ec67a8cfa98e3) (ReplayFast.packedGroup 6 0xefc49689290ef629f43ea880b139e2cda4d1c80d107a2ef447e870312b102c65da80fd1ac602c467d82c90d660f2c00c89a31772266463f80e901ae30545d84cb388f211f45f8cbf11759328e2ec8bb298ff34245d249a3881a05cc69846f191622ef2058cbb50d662eec058824501ae1bc44d183b513260b241e58019176e30561d08171094e09ec5d685eb0bb22ebc5d986750e7a2c1458489e113aa2e4c55a8a09119a218c406883d177a2a16381895a9413149c292861709c633624d1c245182920ae41c88330ef20bdc6598338848f10b41df8d17150502c65da8bbb0d662e944d186e50c160ed42af83cb0032069c50589c313e6281c4dd8a7313260b24206816b176e091c5dc8413077e20ac58289e107520e842538a8701f62eb40588863089a20f447e8bbc90572e945d181950e7a348c32d8ba7059620aa123c3cb034e28244df8a85174a0c945d1840d032a23143448247085a23cc5d383eb07d222c45de87070512292c63f8d22934733ec1e58019034e281c4dd89b91762036c002803901d62eac5da89a315b629cc5098ba51776264c5d182c90d6610340b581950dd62ee420983bf1ace1cf45828b0913c227545208ab51ad205b40b8827b19462e9c1428c8b1952012438286171766147c6b6c5df175d328e65182cb042e35ae0ed8c849ad311e423e8cdd99ba2eb26b3c65b0cea2ebc04e821d04320cfc1658d65880a07b2375c40d0dd5358e68780fc9abb1db44164cd999b206b260acbb9081a305265ac5d90aa21622123c2cb145103f620680fd048e10a465a8bb89a0f1c141434cb5996a341c3718d3185c6182a688c3c709320e2a683c2451a0d33ae23083c6927724ec47a4cb5848a30560b986ee92d70efc4e78a7c848f03f45d0840d176a2e8c4b582471752025c60a899b130e2edc5de8d4517620d040798bab05ee34ec4314cb386fa0dba645c2890516010c00289b9137a26ec4df8a07142a06b430081d498ef2e8c20681950cb6357463b8218982b30545d08ba3048e2ea404b8ba7049a1acc2068bb502d606546758d110dc635143058bb719162ee4253855f17422e8c04b824d081a05ac00c819501aa0e8c5d68cb30e7a2c144f08a411ac2339414587051766176c60d4cb38cb619d410c8baf0caa17b429a818d098e30c2645c6b30d1232d465982190382322a688cba91746025c12283cb081a00640ca8bb10dda037c6884ceb81e62ec46a28cea982b2e841238ba9049a09145da8bbb1a621bc460a86ee9ac30a24142870502422ecc2ed818c9abb2e8c20681950cb608640f6805b067d356638080ad05153546307865f19e930562af8ba117522e8c04b8ba70d660f2c206816b0032065406a86090c1a18740d68219140e282450581c1137626fc4e18a7315b62a144f980f9015a02c46a883e7090207b41428055148206344f085db160a305439c4d51877e10b423d82851482290c4f089d1160a2a2422689030e7a197c3034d31848a037469886ee9a8b17cc4354d319746025c1e5840d00320654688c6090c1a18740d68219140e26ec4dc8005007207b463bc405067d091e5da8427048e2ee44c9898717762ef45d18245081a31dc683c1730dd931de371860b0d121b8c63b860a848f091c5d34cfd8c1e197467acd1f035933b65828bdb972a2b3a123c4271772103c5d1824d048a1acc1e5840d176a05ac00c82470c161bb431986890abe32d465983a717b6183c39b8b0513c22904144828b19cb02b40218ce181f2337e00289f119af2ddc4dc4bdb803206b450389bb142629cc56d83bf17b629044f08b050e7132ce2448cb2996b1c1c659cc771779091e2138246995311ec6548bdb97b6181a657c63b03a932a638081cf0511326e38384891917322c39c4aff881223ca4b5cba317420b440ca896b15fe2ee264bc141126a0d02633c2f50681309664b873c88eb11dc4b6427784ee01fc0c9447388ea0f0c239496b832a10345d18ba105a2319a07ecba504d603f2498c351175923be15b8b05160e27844e88a41170e24b430c81af140e26ec5398adb077e181c23d8701051108ce5bb8b1281fb2ed44778429177208cc30580fd1336264c4c38bb7177624c45de40fd91de10a45dc82330c16103407e82e3927633da07ec2e311de25ac1e283c1176a10440f981ff08522ee42128ba90466182c0fe86b3079610344d18caf0abe1a145d7846f056e2e840b5801901aa0d8407e89f113e626ec4e189b914e6282c1df81af08f6185c6128c69031604841428bf30e7930960558c9b000925ae0f981ff08522ee45da82330c1605ac3598c8d177a22c42068c250c8a25aa64dc73d160a2c244f089d514822ad414280450a3d324e2e58bb292d722c467b83df078e1154227896a991b0adc38384890e6e322e5f98288984b103447948ef97422e945d182e304e206546498ba1174a2e8c16b840d032a23bc646861d184a102410b48ef879600640d38a0b138627cc50389bb14e62e845d28ba305ae10340ca8cd30d12085c10e8c7d03c2195c04583bf191623ba649c2d7081a2ee42138c891752025c10e861d0c96182a646c60b0d12078c10b4c8b801a110405583c701ee221c2af89a298eb01fc646433794522e8a171cba1174e0cdc1714c71828e0032634c08119c90cde5d282cd032a2bfc5d2893f081a2ee46348425066e)))) (q (q (ReplayFast.packedGroup 6 0x2e940cd80df01e60fa45d583bf05e60bdc22083c7080e23cc4768621112d24d6166826f031601ec11d83db028e24d4237442d885a0624435442d884a2ea463481410156026c5d78081176a264c0ff81fb0d8e1cf458489d5156a2c1c4e88b87160a27845c98429177207f420881ef0796103400c819501aa063c2f38bb300f62e940cd80f317560fa41df8d69085a268c59b88ed10da188449486a111fa192c3228863177a0a744178835019a2d263bc82f706dd268e4d18862966f22642208bad15062ef447e8703104e254a541c8af11660c8c1e382f30671258e20481ea9163149c292857109c6137c4958903187110b647988f510da24a447e8863177a258c4b288b3116207ac15143e994e629e44dd89c716a2271400284e30a3e12e42b8887f125901ee11c826e807702c401d807b17422e8c5da83b11752025c1e58b3718fa2e9c1f482d7174a093c2538b4887d32e845da83b117522cdc5d88c7d174e2e8c04b83cb00320354698824f16920fa40b98d4b14e623144dd8a83085931f65d18c7d17512cde5d18097081a2cdc16b8bf3974a03cc5d5833f06820bcc1d18bad062a33aa59bc195081a2e8c59b809701aa0874109864b03160cfc02a8d64966f025c06a82d1166e084c5d281d901e62eac64b818a9693006415b899b0c6a2c144f08a41174205ac06a83ab07462d245d68bf30319352e5d18195081a025c10e82130c960f2c0b98a731376281c0c981ad0bda183434f4d31974a11ac1d58baa98fb03545f48c1587462eb25f4c09718fd25a64b48bbc96eb27245818b1a9603282c5af89f2917b22f45d8407b976e00ec5d080b100f631f2514cb011779093634a888511e901ee5db8ba1081a2ed40b58019049a2e9c03d824f01be03cc5d58c1514522ea419f886306821e9c17b8779105e2ef44c38be894532e845db80df049e0adc1e5816b0032103c5ba8baf10c628a44354c15856e2e8c1e58099012e2ebc5d4886310d6103c514c5e717661c145f88a291916001452089b913c226ec5828a07182e183c0d64bf1891212145f8407b849a2e9c5d183cb081a2ed400c819501aa2e940d382d704de281c624846b13760f9c5d589b9142629cc56d80e1000a05cc03d821d0426192c2028c151a2f0cfc5d4407b856e2e8c0b5801901aa026463a8baf018e063c2f38a291766184c2b48705026e138c03d85a719cb291c633cb4b15a92ce630b851e9453179c5d98705026e138c1458a41148e27844ec8b0515aa305c2d3854119f909365d183cb081a2ed400c819501aa0b4459b8ba5049a093c06f80f3175632a42fc85e7175e2ecc43184b116722c244ea8ab51452084c63f818b03b22eb40a0800d0736319a514cba305a20f2c206819500c2025c5d4842706520e6c5dc8a09175a28a432d883d1072085c47981db1185319e6338ba8982b2e8c2138bb90d2a182a4b0c987177a20bc41a8779110624f44b088ec96731ce439e86f719f92cde1688b3704dd00ee0588bb5177600ec5da8c15049e09344c98ba317420f2c0b5801901aa0ec425383ab07462ea45d6809718fe2e9c5f9818d0c6a2c1458389e113a229045c38b490ffa2ce4496861911a61df40d6887f141e2c0c5ac4b49974205ac00c80d5176235842ed8ce517661c141454b3980320f2c4c9824d049e18d458589d916922c1c4e88b87160a2784520816b01be1ff4496892b10ba18643ed81ad140e283c4dd89cb1372284c5398adb16722d64002807b07d6104c142828910fe04dc3838d5c8c6b1ce439e86350df6183c67a4bf3824205445d987050e722fcc1454c7f85a231b60a6818a982b2e8c5d083cb081a00640ca80d5174a069c16b8a0b04de270c2298b3713e631fc636403b977600ec60a4ca985a209da01dcbb713262e8401d8ba717d231f66a28bb097d3129c127824d079605ac00c80df10d6179c5d987050e722c145ca8a411a62322a03dcca9077d00ee5d18ba1081a035416882770bf217cc2f38baf17622ecc0798bab00760ca45d4809717d100ee06f824f049a264c5d083cb003200ec4dd89e9140e06b430786170e7a2c244ea8ab514121474193804100f500ee06f824f049a264c00c89b9000a138c01d860f0c2e345a01dc0df003226e400284e315b629cc127824d13260f2c5e78739160a2c1c58489e113a227545678b87156a31f4504851d007615942d34c7d879606b450789cb16b2264c5d181950cb633f433a8c7d18f2240c1df4d3187d60a22691c9291a9624b268bc73d0a3a34265848cd796da2ad260acba317420f2c2068019032a03545d281a705ae281c505826f1376270c22989b913e62cdc60a8c7f8156090a60acba1174a0b5c00c8195000a03d401c8361074e11bc5d483c1012e0874109864b03d92cde22982d7047231d410e8213127707640ee81db001a182c1e3861f07b600da375c16b00321b0c36386b701ee3564303417387d211ec1df40fd87260e4418a834d078d02c607e80b1076a05ca171c00519ae2a7a0b9c425175210a45dc81ef081a2edc0b986eb07520e845d58bad04f624ec17188630d4214c441988390682202e17b87788ddf091437746eb976a2eec4c9840d08522ee45db817303fe104416486b307960ea41d084a7175a1cf413d8b05160e27844e88b93170e1bac2af85d90c16218c5d98cf7106620e44d1886d0ef2) (q (ReplayFast.packedGroup 6 0x3541858bb7133622dc5d88c0f174e2f3c5fa8bb2981f2ec44cd8ba1084a2ea463480ab01362ebc0fe81ff03f600640ca80d518fa2e94127819b0e7a2c244ea8ab5181e2ecc1d580f913e227cc4dd89c313722a8400284e319d7147c292877f0981325e4e584e31392001262ac771139e2c72607cc6917eb176c2a9858a916f2ed40588ba1007603dc1858bb7133610945d48c69015607fc0f981fb079605ac00c88b7174e2f3c5d981451a62093c0798c8d17562ef41d18bad109a0d3c1c8846718792f3e382873b160a27845208289050e05cc09b8c02908f211c5de4961937e2aa245bc99b084a2ea463481fd03fe10440fd83cb0032065406a8c7d174a093c0cd80f30e7a2eac45b8961176522de63481410156026c5d783a3175a0d3c45b880d0dd60efc2208b3f17bd2d563d38778967f0cc41798d10966f12641e3496198d205044b083a3175a2114425877905ee2f7a541c3bf0ee229e44b2cb41163125861d18bad069e22de1c884930932119c1e3430b884a2ea404d8baf18d207f40ff81f303f60f2c5da816b1a8a2ec41858ba710d6179c0c48bb30e0a22dc1278c17160a27844318a4117e20a2245bc70502d600640ca80d5174a2cdc52089e115622c1439a880b8c261ad42b781af0a3e281c26f8c18861710945d48429177235145d88c69013602040fe81ff03e610440fd83cb081a2ed400c819501aa31f40a08ba5049e066c0798bab10d6218c2f3818909ce2eb44b08bb310c620340558baf176a1cf458286eb13c20efc4ef8b9319660c2a273cbdf106620e4405430b88822ecc40680ab175e2ee45da8371126a221c44283c70c1618cc45b81e911e61914151849d177a1c0c4ac890912b6181c56e8ae1137e271c5ae89c51156001418584e70272012a49ac8ed127a1e8c54187e510a51bae58489d5156a2c144f08acf14f229ec4e389cb138a2b8c0028bcf09c616942b2851e885b154c2a884fb07d31a4430540f787d22ec42168bb7176a2eec4c9803b084a2ea40fe81ff03e610a40fd81ef174202c40b580d501ee1bac122824f03361cf458289e1148224d45d382df0326062c2ed81211a0e2eca49acbbb1326093c39e8b0713a22e1c5d88ba1081a035449a87ff17560cfc1a082f507462eb40a68317031a00342f680ab12ca2eba49ac92d177221b467b88ed067e0d0420387ab11860eac1d18bab175a0bdc0a6849f18aa30b41c84901981e29ca375cbbb132607fc0fd83cb003224045d389350d861adc0d78a07141626ec4e18a7315b627cc0b98607167e1baa49ac99303fe07cc0fd873d160a27845208bb1174205ac06a893492032e942128ba9174210340ca80d512012cfe3808bf4926b129c6b040f787d22ec42168bb7176a2eec4c9803b084a2ea421481fd03fe07cc0fd81ef174202c41e5840d02d6006406a809b18d22ebc05580f7048a093c0cd873d160a27845208965126a2e9c16f84a705120a1438281211766176c0c749659612275455a80190ffe1fe407c89f31386216c55084c10a4d24d65d08c69176a264c39e8b0913aa2ad458389d1170e026c5d78bb117720354496886d11ea33dc350861f126a06242c74935974205040558bb101aa063c2ed8bb3075603e44f889f31376270c4dc8b55000a21fc27187850a3d03de4c9801901ee27cc4e18a0b035e184c30b8d2b0e7a216c585852711df276455b43e9885a2edc5da8bbb132600ec2128ba903fe104421481fb174202c406a86c70ffa1cf458389d1158e2e1c1f48965126a23bc5d3496597720f2c206819b01e624b44958bab10da23b467b833f0682101c3d582f305ee230c1e38779127e11043e883bf14e629dc4dd89c316a22df443f890f0f0a1aac2ba4935884a2ea42068195174a240649a83409163271c59f43e9976a2eec4c9803b03fe07ec2168bb70d8e1cf458489d5156a2c1c4e88b87158e2c144f08a410ffa10945d48429177207f40f98411174202c41e5840d02d60064040809b18d22ebc05588b1174e32345de88ef033624b41f4886d176623b467b8145115e141425383a305122eb437a87010df6213430385d315b614fc4dd857516a212e443f48ef82d600644c981ff03f61cf458289e1148207cc20883cb11de1bec2538288916331a4055809b175e02045da81ff03f62edc363873d1612275455a8b0713a22e1c56387fd177207f40f783cb081a00640ca80d5028231f45d2819b01e624b44958bab10da23b467b896307d225940c48c9687d31ff4495892d07d20efc458890104671ef43d9887f0ee208cc5a8496581562ee45d98ceb177a22bc39485050b96174406789650549325e5db87fd176a1b1c2af8bb9031e17f42c88ceb177a1ca464b82a3092e2a0a675c8fd11f623e41df8a7314ee26ec4e18b51157a21fc2a787850ae9325e24f8729054531f6166807a885b2e846a28bb100762e845da8bbb132607fc0f981fb079605ac00c86c70e7a2c144f08a41085a2e9c6468bbd18fa179c5d98705050e0a2409b8173015a300e0028c0314f131f64348d3517e22ecc3828288966f09bc06380cd031e179c5d98705050e0a2409d847717e2268e1c88bac885b2ed45dd8993007607fc0fd86c70e7a2c244ea8ab5160e27445c3842517522e842148bb903fa104405883cb081a00640ca80d5085a0cfc1a0886b0bf2179c5d78bb3126a) (ReplayFast.packedGroup 6 0x94082800d021e2e840428d0e97eb1694270877111f21fcc3f14bf38a821aec580857715ee2e545624bd189be198c4708bcf8a4a2d264778b6e962f2b3c5ca8b66960323ec35d86b086270c4c1df8a5316f629d256dc025001929f6206842708522ea45d1821d14270214048800c941f1d8c397896d907e219238fc2d30e3e1d8a4b2c5410a8624ee30388eb8ee222e64b28ae090c326bc4754799896a1584318886d12591dbe4b68bbc8c6b1e7c3cc85248c272b1c2bd45d998a6244445c877886c72c643b8430b962e1dc2127c8c30f462182118c53d0a6623ac02987a90a0d084e38f8bb2834f137c2d641738a82151461c40f784820a72073c18f0326050463440d98dc6182a058c70709120a2a043c0870126003203dc9cb141d00ee01d8cfb00f610945d4803b081a03545a4807b08522ee42128ba901b200ec2068ba506161dba03dc03b19f612c45da80b1007603dc5d880d900f62e9c5d182c902d20f2c206816b003206541b180e7048a093c170863504262c140e089e11482129c14240e797622e9c1d4836305920f2c0b58019174a069c5808a07141a000c4dd89c7142629cc56d8aa302e6039c52089e115622c1431a861302e208c413d8bbb0bd6176435b8baf1766181c67e84df19d5039e142828b07d632ba03dc0d5032a10345d1807b174a039c5d583a1075e2eb45d4882b10c501ee165807b04de0874109823b1275273653e8607139e2b921b1c12b025a2eb45d9883f06c503665da803b01ee273406c8cfa9673271c4f8ca79077d03662128ba9081a03544f880d9167127c62128ba9081a03544f88b4981ce2ce65d58a0b90c620ac67449f183fe01845d882c9079600645d283a9175603ec23589f113e62eec43589bb1386264c2f585d91372282c5d78bb3000a06bc27186130c2e1cf4684851e939b33ec06a83a917560ebc4e68ba89603006407d8b01034d299e5258bb2939b2e8c0428091139a0032525c5d908912736431896f99d212ae1a7883310722d22224c58f0b1600ac5e843638bb2219a0fdc3df0c6103de5da803b081a05ac00c80e901b603ac5d28bab03f603dc214842517720c2c5d4433f92de2ef2185c33f06820bcc17b8c85080e23cc476862108d6225a07bcbab0796069c50389bb1372001467d8195081a2e945d18363174e049c1e581a7140e26ec539817315b60b241d78ba901ee0c2c5d383cb089212aa07bc12705922c144f08a4105160a14382803d176603dc6b6827a88932e9c5d183cb081a065432d860f043207041428a4113c22c1431a86b519ea18cc63b4363859635ac10941fb807633ec01d80eb175603a45d280db01622ed40b5801901aa07ec0f9842503fe2ea44e68ba708d62eec4c986c7089232345d98363177927362af816907422eb443589cd0bfe0254044800d069e054c22f8b3f06dd273641f886287d3300c1df41fb80c22e9416483cb032a2e8c0d38a07137626e45398adb000a00e41d78ba9013a02445d7800d00f62e9c0b9812701ee07ec185c993052711ac5dd41fb895618d435a8cfc81ef2c1458489e113aa290455a828b050a1c0437d80490c0e33f459c407b859601ea01dc30b01ee00ec0f78ba101622ed406a8293176e266c1f48bb103f62e9c2248bb30bb60eac5d5819308d60b7a0fdcbb1133610945d481fd03fe07ec5d0840d00320354698824f03361cf45828b0913c227545678ab507562eac4058bb307462eb40a6818d0bda2ebc4e680b3015a119c52585ab0e062ef424f80fd185a0bdc1a04a4b901a205c07e849f1779273607c89f113e626ec4e189b91542001427185250a3e1ef42604935816602b42d5480b8bb6053c0c6442d885a154c2a8868509f50fa65da80b1174200ec07b830b05262edc4cd8425175210a45dc81ef01aa0fa45d3844917660eac405824505be062c1d181511759202e5d5846b174912ae39e873b0c261ad43808d1f035d0fa65db84ab0abe103406a83e917e51bae0a08c7087d30b340c985fd18920cfc20388f30d0a0fa2255c40d01aa053c25580f317560cfc1a082f305ee1bac3d383a30ef221145d646eb982a17e618a80fd09260f1a255c14f174a0b340c54293884a2ea40fe81ff03e607ec1e5840d176a05ac00c8d4517620cfc1a0886b0bf2179c5d78bb305262e9c3828449130e12ac5de82890dd629045d589e101e62ac4582880b182d112638281ff03e607ec1e5816b00322f3c39d80ad16220a1c14ac9dd14950a4e2128ba9081a0d0419f8d4517622ed40ca80d50892261c5de86eb175603cc5d28c7d059a062c137814705260a54624800d063a101c17e8779105e25ba375c2f710c61e9c6524449884a2ea4206886b0bce2ecc2fc8baf06820cfc6a28bb103fa07fc20881fb07962ed400c80d5089224d45d2824f0336037c079873d17560bd41798863001a203418d86eb078e11041df4935859a062c0a6846b175a0e5c5d5444997662ebc1838425175210a45dc8d45176207f40ff841103f607bc1e5840d176a00640ca80d5001602ac63e8ba5049e066c079873d17562c1417b89e110c6139c5338b93101a1e9c5d683230dd61de41e28407077e20bc49a88f319662ef444286a10e062564319844912120ddc3038139180d22de00289cf13990c2e5d0803b084a2ea463480ab01ee07fc0f981fb01620f2c5da816b0032))) (q (ReplayFast.packedGroup 6 0x1f9c2ad4d3782c6097445a4cb1875e2e8212fcacf15ee16b427084df1ac50976087825e82c7031c2e3804d001a00ac013863104ba058c046814d1752303e1cd8bac82c70134006802500522e840b18ce906de0e0c43241638eb2178c0b18c0386de0e0c431425d8b8e031c026800d0056009c318802502ca1d74658416584de117c12140c78c12002408280c702ca0b6c2fd825f04de1bac0a286230ed61d8c4d3872e82cb04140638c03174602ac00580090b8e18340308ba10142027c12e868b0bea032c5b38bb1181e0a9c16782670c62132429581651a5e21a43a785c899fb0a3414581c31a9d30ae69b800491932d7c4e0416588d62eec22f8c85174e04845d08bb302ca3494615886b1772269c2148bbd091235642598c0d15222a4c54a8a9713c227444ea89d914822e4c5c38a2114060a341458175038605ac0728005041227144e38ae10c0e23ec6a588c912ad31ae437892c981f17d4345860904de1dac3b1862d134e14cc2e1872f02a633a2601c2d9036a09ba12ec0090016028404f825d069e2f465d68bc587422e8212ec5f50d16031c08280d304ba18b426184c90a5609bc57f85590ef220dc434874f17892bfe3f3886484bb14cc1b7886505ee1e943f38778818f321408280cf16ce031c12f85c715fe0974051c00b0012028421780a295ff04140678aff16cf17bc2c54aff820a031c12f80cf0b8e2bfc12ec68b0bea09745b382630c612d9e264852b1a5e173257fc00b0012171c05080a30d1e0b640da82170c62101426b82f70671097e2fd8bd084bb08e408285c70c122d9c4d3872f04ba18c457f825f0ec509760058009036a0974601876296cf002c00485c716ce18c40da825d0ed6300e2fa85fb01412d9e082886b15ff002c00485f50bf6135c05182f718d5171e310862f1806171c16c826f190a303c2fd8b67086626bc57f821696cf2e8422f8c8505b218bc3108cfd0f1a31ac5b382429ac32074411877098d703341b74c0f980618bc2e382d9190a117c13786210ed6224c1b780cd18ea090c5d08b6783b631ac10b48eb8fe60d8e4e38362916b343c5d045c78c42171c4d78889190a117c43589af0bea17ec0538ba117de23cc45a877910c602a64198ce8814f02a400380a68b8f2ee45d18c030c5e21b4306806107be3214235845f19fa0f9c5dd87730eea1dec3c6836f068610a44c685c7000e0024007835f1ac217d42fd85e30bde2ebc5d080a717662ec433d82c5064a0c546a38c0f07f62d9c43180fd134e1d7c0908161177a09bc138821f11d6278450e8b851a22081c6a584e309be34ae0eb89eb8c0e28545bd8adc91d719ec5e789eb159e2bdc4758d2b12ca358c6988ae1138e271400280db0179358e4b285ab1602207449d4bcf89c22f3a695c70f09be16b42d38bcf103a15145bac77116ea0012475caed159e19ec2718bcf11d62594387889d0392190a475c5a70b5234c440e88ea979f226c3da8bcf11b92d9e2fd8ba1058a17d45d7867b0bde2ec42f18bb306e226341a1862110da203442f8383107a2ef45b384e3025234444f08acf0b5a1bd438a8d2b0ec934464fe8ab1170a34440ba4d6186e226341a183e71746300c310862b10da183430480610b1e21945d8880d070620f41c0883f177a2ecc2838d590a662ebc33d8bd11742029c162832510560fec5b384e3025216b463b8acf13c22ac45c28d118a3e15c42b7892c97a30b6c0c745c7980618843048bd105b617ec0c7876b0ec6219437589a70b8e1cba5e8cc0308d62eec3158ba117a221942c7886b1762269c5de8d11176620fc6744d11974216445e886210c5618246888baf075e2ea404485330a0e1dcc67e4d5d80a614ca6acc6f50e2a1d8c695c2cf174d34465d0893f0b222f445dc8ba31806018428480a1015200e40278051009a0c946428cfd07ce1dcc3ba877b0f1a219419c836f101a214c607834306e22d9a5e8cba117722e8c60180610bea178c2f78baf014202a45d98bb1001600e40278051009a0c941ef8c8508d6117c67e83e717761dd43bd878d06720dbc607834306be03f41b88d43101a2ef45b3c2c50852263433d886d0c1a2d9c07280db000a27144e489c713962b8458d8d2b1a2215042a186070ee21ed45e84d119a6226346888d4b0c0e137c6a085a49a971aec47d89289a631c2438786069a2326346884d2b931a15942b8856f125a34465c28b8713c227445678b2d15262da45fa84b3129e23725b3c429131a19ec317862110da183462a8ba7059e0a6c151821f0dea31dc67d8b6713c22b3c57b8b21165a273c26f889d0b4a23745b48b6f13a227645c38ab70a3e1e662b1879898ab04b438a8c76980f19ec3df852691271e341f189af135a224a601cc03004a04140068053021e18843158c55180d341e1f1830298ab31540128105001a01441b6833899fb0f7c235889298ab0094082800d009a01440878ba1181e0dac52cc38b19d1273e62a85950a822594303889b0f6a1e84572830f139e296262acb0117ea22e43034b67930219ec1628a1d16ce2e1410388e111ba1ed444e8945124e075c3f98c55143533ee4c08ca51726278454884b2995f0efc0eb8a7516f62852652c95912b623e447d8c8d913a226c49d4c7782ea27f44f08acf0b5a16ac2708c7189be259260ac34d0715303e1fb8c84980f02a42fa85329807) (q (ReplayFast.packedGroup 6 0xe845d680ab0d1e1b4c4d78bb906c218344068d1309561dec17b80bf018231545d382d30ec61bd463b8129117211dc23e829b0416270c3cc87e508e228dc1ef89d10c622acc25a85949173025c5d080610c1a02745d7880d174a03a463b812918aa2e9c5dd83a1175a284c05586d319f632942068b93067227841c38ab1158a0a6c2ca820b096a18c43cc83df08e10a5e2f782971746284c04b8107174225bc43242978bde0a5c432458f86a20e3a14bc0a31aca07bc2f78591134e2ef44b9880d052e163c2c5802b0986133c29f87e71a2615745e38bad0016121c05084b3031e2a4416a89e1174e2b3c18cc13b0e2a16aa14bc591020e044c5d083a1175a344c41984cf0aba1612051c0a30c3e188459b829718d22e8418c886289471dc445c8d3086330e845d68d211a250a5e051868f16ce00240058d5f0141028e0538ba516ce2ebc306860900c221ac2fd85e30bde2e845d98bb101d22f143b286f5057e028c65e8ba68147029c5d28b3710d617ec5d08bc5057e1d942f785e317662d9c39080a3052d0a662438958852f0a645de82710dea2ec45d28ba101d22ebc1b0860d0c1201842518297009e07ac509820d041602ac1d08bad069e0e2c1c88319101a344c46188f30ef62ee463b898102521e641e3846707be2eec31886d3096a270c2ca8ab1156627844e88b93146e27024e1c9810c1a2b1456589e113b22e4c51d89c1994a11f43f2479993020d84306844108c22eec36987e5146a28dc51d8a3d13c227444ec89db159e2acc5658b8f0b2a12d43cc86310b4a137c4368d4b187116562bb85950a42147c3da866312c91f9636989810c1a096c12b87e513c22ac45058237145a270c4e08adf000a181c25d84df0cc6147a505cb85158a15046a5857710da12d431847e593022b3c5968b931416329424183bf034200144e089c91386272c5168a5d16361f92505ca7714f2270c4e38a2d14ba2c643f2c237068a15045fa44a3974233a43f283c7069a114c14d804d02a60034014802506dd0a6614c84a3175a11ac3f2c2f307ba0f5410b8d7d10c5128e1b8844f0945028e43585fb1742327c59b8bc5078a029c43585fb174217bc5b387e5066a10bc1fd80a31afe09041d0829b18062eb23f2cb37078a0f04053886b0bf62e842f78b6708e21f946bf8a0a8fcb2f143b2872103b6085c31787e510c52f165e2886288eb11d45de4bc590d61d3415385ef1762029c5d285fb174203a42f18bb3166e2d9c5d7860d00c220346bc877b05ee2f145d68cd5177a31545d382d31afa35fc601836f09560e041a683d504820f1c1fd82a49aff00946b9811a9afb20ac19c802500a202825e2c86b0bf62f12444c889177135ee27087b50a4935e643585fb1742344c6744d77900235d625c857a9ae7002c0504d71995a32926b7c60715c22d040e189c5000935ae27084df18e225945688c1d0af135a611282211871356660e8ab298e316ac63885ac9a1f044c2c74cbd825a1cbc431880d1a761dec63b4c85809a058231cc4df0c721492639c58f17612d9e2fa886a966f357c45a4a598f4a14ca3f2c93d08c21f9448e4a0587262eb24e7c9b90009214e004800b0149184e083855316cd171e2f1886a89332eb4235c493166d097e2198439078d058e09680c7896632f40ba40a782c609745d080a706da0dac64280c7004a0034028825f17520ce41fb8a5884bf058c12e8cb082cb277450240a989322eb2053c46b135a2eec054874b10be1d7c3ac85f502c609745d080c7190a05945d180a71aca097c1d08bad062a351c1c74165836a05940ed8c73054511ae0b1825d1742031c2358ba31426343a235c5c71ab211ac5dd8d6904bf018406381630152178c2fa81ef04ba029c5d082c506660cd46b58371064a17bc5d88bb3175e171c3068c8508ca0f9c21883f707f6350c5dc80fd07162ef4406883310720d0c3bc877b0f2212d4316802b001a00e412f8715091233ea12fc98d0cf60b145d382cf054609bc37a821f139e081c309885304be137c4f08d6d9562147a6b5c25d17a135a60b1825d015217d40f780a7174232141d08bad062a351c415838e9ab3359c2148c33177102a6054886a9a6f0254044800c8a07014c2814a7d87820f141fb80fd06bd26fe1c78bac815302a44324921952a12ca429c271059e075c695826f142a087c4df8bf3137a039406d80048153269c5de89ad177626bc5dc89731ad22ecc69b832502c609745d080c70b8e18343048061101a02a42ae8b671762214c37a87470e5e1d3c1388d590c6209bc53e84b50056087c642800d07ce00e40448085175e135c5d1867b0ef60bdc162836f07420d0c4e782070c26097c63b89e101ca036c55880050a3e26f426f89bf142a075a309cd6b13b22dbc5cd816d17e634ac26f889d0a3e23744a98ab3124624844e886129ad72adc56a8b310a3e137c2ca81d717ea28545bd8b14939f287451189e113b22b3c57b8b21165a097c55b89cf09be147a6acc62d07422eb441c882b0ef20cd43c8485382c609745d080a91ad234dc0b1825d1742171c4298779107233a2429c80d134e2ef44d68bbb135e2ee45d9860d0ee61dec17b88530f2220ac30f840d0ec6356415382cf19f612245d34d699a6e031c4328831107e34bc17b836f08be0d7a6b3c40d0852329a6b2c9af08522ee26b1c5cb0ba2) (ReplayFast.packedGroup 6 0x2e9c154862704622ee421580a281ef04040a2818f0eae21aa051c60918a62eec36b8bb10c4a1874313860d0b2203dc5de80a3177226bc11840f7934e219c52c85070a65028e4c68101014e2e9c35980a30e2a122467d876d100207ea053c2d50282063a051c101101a209c4338bad0eae050c0c740278c1a01840538ba5014625cc4d789ad134e2ee45dd8bbd004e2ea421384a3176605dc4dd85fb01ee063c153875d05aa0b745d38ba30e2a12242598a9313a22e1c1c78baf072620cc5d886d308ad20ce2618d0e87272ea4213839289af071c333820688af2004635439399f62034432438f884e12cc54a89d516d62ad451087c90cf60824470819510da18c425a852681ef26ec2fd817709462ecc05189af1772009c5d48427014e2e944d68bbb134e2ef44b9860d00c20094089810103062ec40068c750da6013c028808317462ebc15d867b0f920d445d680f7175e2ec436980d5177a183430484b50c3e219426b8527141e1d8c406877b15661bd44e88cfb146e11dc12b821f053503de3068973135e2ee44d68bbb134e2ef45d282bb0da619ec1a88bad007203541c7880d1a261dec1c9838b08ee33ec37a8715174e124c07b43939a2618241a68369070209043c8829b0c42283a1c7c67b174a0aec4b98393071e11dc22b84b304822a4c54a89d113aa28dc5108ab516d6096c12b82070a4e23840ca86391ad221b45d386310e8e0a722c7c8330b1d26ee01388b482ef009c5d489bb0bde32c402681771a1e162c01580cb001926ee25180a3135e2ee40138ba9084e029c5d289ad1776269c4b98bb10f320ebc5d085fb13762ebc3e489c105760aac5d189c399522e9a4e0cbb313762ebc0be86d302422ef4306860900c223cc5d3872f0e2a12243b184b30cb61a3c5488a95174627844ea8c0d14822884145828d041205ac4a749bb82fa1824345808f0ec61bac397494f83862a544ea8ab51526274451b825b04ae35a462b48f380c21bac0a68ca9011e2eb45d18baf0cf60d423ccc025017e05dc08d44a38946009c1cd8ba88ebf034c1b7845307b611c2309c3a112da2eb2286c6bf052f089412b409d95b6292a013c0a7174a028c04e80271766183414b8ba10742128e5d6883f0bc6219214bc5e3013a26b45dd89a7177a26bc5dc897300c2025c634809b02022e8c0558613028a2ebc6b28bb1031e19ec36982d5174e12242598a9115262a544f089d113aa2bdc51b8b87144208241038199032e071c0e281c3000a27144e38a7915c20efc303822311fa1c3458082570ad624aa04ec2bb057e2e8c04b8ba0804f1e64051809d174635940538ba5135a2eec14b8bb10da60c944d38bbd135e2ee44b983610c1a01844798baf0cf60d445d680270ef60bdc3c8886d179e128c4968b85170e27844e88acf15262acc5b484b30ebe2374470889d129e253428689650b49128e33d86d30fe61dc458c89c714f22b8469884a308fa120c1df81990412287c51189d113b228dc55b825b0ae21d7a251c4b319f62a4c54a89d113aa2e1c5b58929128223721a8c827090e12cc54a89d5156a35ec0fd88010fe6128c67d41fb89662a4c4e88b87125624b44378cfb0e1e082a013cd13004e2e842fd8864804f344c05189af177202745d188f3175e19ec30485910a0635940538ba5135a2eec14b8bb10da601840b480e91afe009c0508051009a0e4c1c789bb069a0d4417983c70ef2100c3d74027814e23cc14b809d02d235fc68980a30f3200a401389ad06de114443284710eb207ea4ddc97308ee12cc5498a95152e27444ea89d9146e28845018257040e05d41398ba708d60dbc1bc83d51a8d25be0048d7291e71e642c886090d1617d404487e58a66141c3d288648f33028c04e8ba31aca0a5c19280a7174a26b45dd89a7177a26bc5dc897306c22154306806100561e642fa809b09922e841d08bad1a2621923ccc4b517621b4c5d784d70cf61dec3af8ab3156a2adc4e889d513b228dc5638a95144612cc104847d090612242438199077e29cc53c8a7b1376271c4e58a6b16322b8c1db8d611a6203a463b857704ae04942a088928ebf19ec3698d7b0a3e138c26f896504161d7c3f9877116262c6458d89bb138e272c5268ae1139234c43038799125221cc17587e50aee2fcc564822713aa00144e9819700451f9607780df00091e665c28b87171a27844e889d915ee287c56586b1041205ac2bb475f8aea24ac2fccacb16962e32105c8f911f624ea04ec0a7174a028c4d68bbb052e2ec436989a7177a26bc5dc897306c20184347809d1426025c0488baf01562e8407483a1175a0d3c105875f10be1e640ba8121025204b41c78391174e11dc2fc83c9036e0f7c31884b509ae1dec3f28577158e2b2c4e889d915262acc5c684b3082622e44948d4b11fa224c51d82568fcb1b4c306859b0b3232944e18b9d0b2a276c55c4799869e2ec45d780ab0d1e2e944d68bbb0da6269c5de89af177225cc30489ff1402280c4e889d513b228dc5638b87156a2a5c12b825b032a1f941b78799017e0f041e483d507be0e4465f863108ee09c425a84b30aee104c2a0889311fa24a445cc8d311aa149a449c3bf197208da3f2c89305ee135c3184799869e0dbc05f8471089e0e42105c865142601840518973134e2ef40538ba5135a2eec04b8ba1052e2ec404e8baf01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1de2395c72b054527461d783a7021f2e840878baa91eb267444388f4939b23f41df49cb8cf210a4163873d1393237c4e3cb0913832db45b546e997761ba45d842b5856a1c1c39d49bb8d1e1a0c30546998d322e8a4b6c7690ed61c5c629431583b60c54217840a929f10d40d9821c91e721c44378c8c91b321c40cd86730412289447045cb8aa6172a45cc9dd14d122d6244812d0e2a0a32435c4f30b9521a60ca8215842a2e8a433c25704aa038c06b819907d120ce3aa88db11b2108c339846a8fcb24ac496879991fa23ec3aac87110e611aa39fc0bf15b517d636b860a8bbb17a4345876885370e4402d829a8b2b064c08686eb032111ae4e683be872719e439d439185360a8432881ea870b1b1c4bc873883532c1458489e113aa290451082870352080a14fc315078203f41c6829d809a0324006424f88ee121407bc29b174d023e012811a804f023c2fd88b5011e009c3a9862701ee0a741278bb8853b10ec2ee424f811e17ec5e880f71426009c36d8ba5011e1d542fd8ba1057e1b5c5d880e90bc62ecc39f860918a62eec314861d0d661834030834f049e2e9c09681751406276454b829d053e10341998d49177a12244c684b2853f18a43048cd3078a11c214ec3c1086a32fa127ca13069e02ac0f78ba50bf62e8415f85e3176617d45d78bb1177601840a9898d047a11c41e48435049e0a841c880c11055093e127827101d211dc24f8bbd0966104c14e8a35146e28ec51e89e113a227644ed8b9313fe2acc5658b8f02ea115c0948595097600144e289c9138e272c5708b1b1a623584652429d81d2096c12b829d02ea27fc50089d113aa2e1c55a829f11a622e446a84bb14110a760948cd909760a744e88ab311720a7c5c689d9159615ec4008594853f352c49488fd11250a765638b8708ae16542bb8ab10b32166c6b8424f81d22a4c54a8a9713a227544ec8a37158e2e1c55a8a0304b6115c0ba81290b2a12ec66c423d82a608f424982a081ef009c04787550bf62e8439f860901ee0e845d6824f078a124c22982a1053e01340f5424f849e009c047875501ee17ec5d086db0c12314c1d08bad0bea25bc39f824108e20f04179833900a207ac14f83850539093e013808f0eaa03dc2fd8ba10db61b5c1c983a1175a17d46bf896f0e7e0cd4127824107aa10fc23583fb053d0e4e01386db011e1d4c2fa85fb0dae35fc5d086270bba2fbc19a8ce9049f0d341b740f7804e1b6c04785f50bf61b5c4b78ba3174a2e843a982bf176203a42f18bb3175e18246298bbb0c3a189c3598061174e3214096817513fe280450189d113aa276451b8a21152e359c12b80f71772177421b8bef0666093c25983a112f60b565d68d431779093e23b8485041b30545d640f78cf62634693408f811e009c36d8ba501ee083412782bf1741093e63a81011951083604780270db62e941558ba681ef2e8c01386db174a0aec047409793ba289a047c3930f32025c5d1820d1742023c5d780270dae2ec43048c5317761874313860d05aa2ef407b8bb9135e10c412788608f330b5401386270c3a0e4c1a88bb9041a2e8404b8ba3011e2ebc36b8bb10c12314c5dd860d01ee2ef21a8c9af11e903de63480f717660404359806112ea19ec3cc88690eae35940c7814306a11e66634806110d619ec4ba8d6509ce0d461a88bac8ebf088c11083e88c27071c6b74393872621aa251cae10c0d0e4e5d48097174608345d0808f175e009c36d8ba50dae2ec43048c5317761acc306806112e626bc4d387410eae35945dc8bbd0f9219ec1c9818f01aa009408080a5009e014c6b18bb306a22eb463284b315262a544e889d5146e288455a8257040e087c31c894f070d0e4e5d18baf0cf62ea43e48ba517620184090804d0f32029401484a3174e122460684b315222a4c54a89e113a227545438b8714422dac22b82070412237c0e2819911360e4c10587f306de1dc41a18b19138e29e41df82230899128e0a788f317650e4e2448c0d09662a4c4e88b8708ae085e105892a812f08345d0809718ea022c16e8ba90202063c6188c0e841b009c36b8bb1011e2ebc36d8ba501d21acc030827b135e1d043ab8bb9042e2a4c54a8a9713a227544ec8a371442280c12b8175043e04841068ba31aca19ec10381c104e60e1e14e8ba6842f09ec4d38bbd004e1d5c3a089730db62e9430486d71762023c074816900c2085c4ec8a0302ea04841068ba312de3594259847709122e9c15082a30482013c1e281ea841b048413d83a1175a0ebc5d480270eae1d0436d860918a6284c4b6834f176604b45d3820d019e03043af421784f6269c5de83a1175a0ebc5d480270eae1d044b986db174a1b5c5d8808f175e03a4314861d0d6601845118a3b148e095c10f8393174625b45d9820d174e1224096871509660a3420681c1042d0836509834f02a60a8414e8493041a2cfc19c838710c90e4e4d38bbd135e2ee44b98d650cf612cc1038477091207041c7c29f174d0b564d3886a814725d4652408f804e189430e8d5d011e2e840518613176508c64498237034230aa0fdc9d1043e28dc12b40a3804e189430e80a282ef34145d140a38b2218243f2408f804e1b6c5d2809b0106023c04c8ba9001a2e8c08080a7174e03dc1548bb302ee359405141778202029c07b86090c3a18945d986db174a) (q (ReplayFast.packedGroup 6 0xb365d28ba7059a2e82165cba5174e0b2c5d14b37976a2f9c5d3475b8eb62ed20c1c183174105e60bc8ba084d309a45d2426784ce2e9216ccba517460b645da42d7974a2e8c16b8ba085bb2ed45d182dd17410b6e5da8ba505b62e820c0c1811741061e0c38ba0831306245d047478e8e2ed2497c92f177524de49b8bba8e971d2c5da47598eb22ed242fc85f176d1d463a88bb492bb25745de49b7976e332c5de49a597722ed44d28bbc93572ee45dd89ab176926865de8bb513422eea4d7cbb7177226bc5da49a9976e2ee44d48bba933b2ef45dc899d1775267e5db8bbd133e2eea472c8e51771269e5db8bbd134e2ed24d6cbb7176a26b45dd475d8eba2ed242ac8c5123e215439889b686030c941b08300860b0d84182411f86c209140b4855f023d046e122855f02d2046a461cbad18622e8208ec24506c2157c0b4811c85c30914398827102d20b82172c2450e6205a40f782e4909f164442a893f109d214649f88c28a0b142428245078b22141a1b8c37110aa24fc4284b2d977a30b45d64897923e225a2e6c5cd17650e361c68bac89f72ebc27d8bb09237247c48d4b1b8b222f1a580cba117862eca48ec93f123925c64b88bbc95c32ee45de8c5117692b6e5de8bad176631345da4241848a0902238c91f048a11c211fc24504e208fa0dcc24503de06e216fc731048a07bc13882de959f2eec5de8c3f17592ae65d68bbb18822ef2137c26f17490d661ac8bac86bb0d841ae493192622eaa1c1c38317590e061c08bac86ab0d545d5434f97560d3c5d6435786ae2eb21adc35b17590d4e1a98baa86bf0dc41af493d927a2eea1c4c38917590dee1bd8bac86fb0df45d6437986f22eb2197c32f17510cc61988ba886670ccc5d44317975a0c5c5d44321864a0c8218fc31f17510c8e1b88322863b0c745d4431b86362ea2460c8c5118107b613881ec83d707bc0f541bb83de09140dd4ab5977a30f45d64473923e09141b08472887b07bc192843c912b247c4628894887f23140f7843e88c32eec2308baa869b2eb41a68baa892b2ef424a8bac894b24fc13884a486ff0dfc5d6495f92be2ef2250c37104e2128224fcbbd174e127c5d640a981522e9a24bcbbd092e2e9a249cba709262eb22e4c5c9176517462e88bb28ba7174c5d94a6b976a2ef45d08bad18b62eca269c4d3176113165d884c5175d29a65d88bb317a62eba267c4cf1761130e5d884c3175d13462688bb08997132c5d744c79762131c5d744c989922eba266c4cd175d13562af850909a914b62968bae94b32e846178bac94972e8461b8bac86830d045d4421d843a2e8a10cc2191745086e10d8ba294832e8c5da8c59174123c64788bb891db23b45dc45398a722eba29bc537175d14f629e8bae8a7714ec5d74a0f97722ebc5d08c4f176914ce2998bae814b07bc2848325014917f639885910abe215428485fc8bff1cc40b4855f0a1216442ff436f86de2eaa295c52b175d02265d780891751026e5d78ba101362ea20c2c185174105fe0bf8ba0866b0cd45d44093975e024c5d14099975e2e8404c8ba2941732645d0408b9742022c5d14095975e02545d44091975202445d1417d82fa2e820bbc177175d02365d4808d174102065d080811751027e19281ef02d2027a050c16903de14240504303864a0c0a2bec57d176115fe2bf8bb08aaf155c5d945558aaa2ec22adc55f0ab50e562c88395175915762c8855c8ab316442af85588aa72ec42a98bb282c316440b4827102c1062e0c58ba085430a845d342a5854a2e9a151c2a3174d06460c88ba08b9f173c5d944db8abe136a0dfc245037d06f60f781bc89b3142426c4685975e1a145dc4681976a1a045dc41e783ce2e9a0f4c1e9174d07765d381dd174511965d2846517550a4e5d28293175504565d581151749043e0878ba482272ec45d0811317550dae1b58baa822f2eac08b8bb082172e840858baa8e5f164449f82710e5d059e1b8859104e2059a0c7c18f174106360c68ba08327064c5d045db97622e842ed8bb28baf2ec45da85d71765041e5d881071755040e5d88103174104365d8810d174117b65d78ba10bda2ec22f8cbb1176a17c45d045eb976e2ebc2f58bb08bdf2ec45db85ef176917ce5db8ba10be62ec2501cbb918662ed2374c6e9174916062c08bb08b07160c5d846d9976a1b645dd46e797761b9c5d246e1974a2eec3708bb493c32eec6298bb48dcb2ec43728ba48dc72ec43718bba8daf2ec436b8bb48e831d045da47538ea62ed236ecbb1176a1b745dd46ed848a157c39886ec8ddf1cc448f86ee84d709ac5d246df97622e9436f8bb4927324e45dd47578eae2ed2391cbbd0e462eca38bcbb30e2e2ed238ccbbd0e322ed2393cbbd0e4e2e9a2d8c5b117651d163a28bb48e9b1d345da47438e862ed23a4c7491769277639885911a151cb6398893f04e21cb2392cba70e4a2eca394cbb3177a1ca45d3428f851e2e9a3a7c74f17691c865da8bbd0e422e9a109cbb504262e9a38dcba70e362ed23b5c76b17691d8e3b18bb48ec31d845da47698ed22ed24edcbad17422f7c5d5486590ca2eda431c863176d1bce48f82450abe1bca237c91f06c211ba4dac91f0e62215449f89b49363247c462893f10aa26c24d9c91f127e1cc446289b293b32e9c5dc8bbb18ba2ed24eac5cd0e9a174a422c8451096) (ReplayFast.packedGroup 6 0x5a42af808e8a132ecc2af8d628a071644284850283df07bc0b4850912dd313e5de8d3b176d21865da8bb710c22ee21c8c1ef07222e9a14dc1ef05362e9a24cc499174d08361068baa853f2ea45d6829f1755171e5db8bb30b8e2ed2626cbb11742343c5d54a7d975629f45d4458f976e2eac2c78bac847b2eb411e8ba6814f2ed45d380a71741021e5d78087174516565d38bb10b2a2e82509cba314262ea238fcbb5174e2e8c38f8bb28beb2ec42fa8bb48bb32eec5da85d91779214e192850903de214a138c16904e216446424aff95fe2eda2eecbb1176a17745d744ab97562eb45db84ab1751139e5d08ba9176e2eac2738bac90572eac5d68bb710562ea207ecbab175a03f45d44bf197e22eda224cbb308922ec2533cbb114ce2eda625cba118d22ea2624cba118ea2e8a621cba7174a31f45d0427797462e8413b8ba681cf2e845d480e7174d31066598bb680771cc401d4c3f97662edc65a8bb090172ecc5d38bb110162e82126cbb9177609345d149c39746270c5d0442d97722ec45d7842d1765258e0f7896298372ecc5d08c1b17592fa65d18bad17522e845f48ba6987b33745db4c37976e321c5d04c35975a2e846368ba698672e8c5d08bad18fe2e9a19bcbb9066e2e9a618cbb7176235145d04b3f97522eb45d58b3f174d03665d880d917751bae5d086eb174d30be5db8d33177530b65d58d47175130ae5db8bb917522eac6928bac98532ec46318bae982f33e45d3483b977a20ec5db4c15977a2eb46148bb6981f346c5d14c0d976e2ef469a8bb297bb2f745d24c0999ee2ee2601c32503de317a5fdcbad18ca2e825facbb7175a35245de42d585aa2eda5f9cba319122e82423c8471765212e5d9884b175921265de8849175920d65db8835177920e65db8839175921065d988411779210e5d68843177924ce5fd8bb690632ecc4188bb6905f2ef44178bb6922f245c5de4915922a2eea488cbbb12222ef2131c263174922ee45d8bbc915f2ef44578bb884772e9411d8ba6911f223c5dd488b91162ee2448c8911775220e5dc88831775247e4998bba85230a445d3438b87162eb2459cbb911662ef20f2c1e5174d11a65d284691775221e5dc8887177522364468bb89233247c49f8918848709c412141b1974606c45d241b5974606d45d241b3974a06cc5d141b7836e2e8a0f1c1e3174507665d181d9174d076e5d181db174d10be5d4842f174517162e28bb28b8317045d944f5975e13d45d944fd89fa2eca378c6f117712fbe5de8bbb1772312c5d6484d97662eb44268bbc92272ef44898bba893b2ef424e8ba689372ef424d8bac91cf239c5dc4431977210c45d44433977210cc5d14437977210dc5d44435974610d45d44439977210e45d1443b97722ea421d8ba288cf2eec2338baa97cf2e946248bba84cb09945d2445f974a117c5d544639776118c5d2469d975e2ee434e8ba285ff0bfc5d542f797560bdc5d442fd85fa2ea217dc2fb17510d9e1b38baa8a6b14d45d74bdf9776310c5dc433986722ea219dc33b17510bce5d482f317550bd65d582f517510be617c8ba897a72ee45f78ba8910b2e8c63d8ba08b1316245d8458d8b1a2ec20efc1df174513e627c8bae83c307845d145018a022eca041cbaf01062e82042cba3010a2ea203fcba300fe2e8211ccba504722e9a2dcc5b91765170e2e18bb282872eb40a18ba082932eb40a48ba082972ecc0a58ba0828b2ecc0a28ba082bb2ecc0ae8bac82af2eb40ab8bb282832e840a08ba682a72eb40a98ba682b32eb40ac8ba6828f2e840a38ba682b72ecc0ad8ba682ab2e9c0aa8bb2829b2e9c5d6814d17411b6e5da86db17491a565dc888517751a4e5d7869317451a3e5dc8695174511b65d1868f17690d86122836108d91c765da8bbd0e3a2eca279cbb309e62eba2a8cbb30aa22ec22dbc5b7176516d62da8bb28b7716ec5d945bd8b7a2eca2dfc5bf176516ce2d98bb297972ecc5e58bae89ef2ebc27b8bb289ff13fc5d9415197662eb40a88ba0906f2ecc41b8bb697a3336c5de483f97662edc41f8bac82bf2ecc5d6815f174d053e5d98ba1029e2e9a41ecbbd175a20f45db458b8b162ec22c2c5851761161e2c38bb097932ebc5d08bc917611b565d886d5176923165dc8c3517691d963b28bb48ecf1d9c5da4699975e1a645da420f841e2e8a108c21117451a1e5d18687175d1a265d1868917711a0e5da8683174519fe5da867f175d1a2e5d7868b176914c62988bae8a5f14bc5d7469b97722ed434d8ba28d232ee43488bae8d1b2ed43468bb88a5314a45d74697975e2ed434b8bb88d431cc40f785090d411a8e0f78731118a1a8a34fc7310a12231434f48e391c62ee2474c8e9177104665d28bb102322eaa088cba5176204445d0417b82f62e821b4c369175509b61368ba486db0db45d54105975604145d24101975604045d0426184c22e92084cba502122e8207fcba501fe2e822f0cbaf174217845d945d597622ebc2ea8bb2979f2edc60b8ba08bd32ec45da85e9175d17de5da8baf0bee2e825e3cbb519062eda5e2cc091741177e5db8baf0bbe2eca5e1cbb719462ec22f1cbb7176a178c5d945fb976e2ed42fd8ba08bcb2ed45d985e517412d9e5db8d2d1741179e5db8ba10bce2eca169cba717460b4c5da42d1974e2e841688ba2859f2e9c5d282cf1769))) (q (ReplayFast.packedGroup 6 0x13622aacd55126624c42c7838d0fda12641fb85510aaa09c468b46c392621de2192c78d06490e561d783b50d660ea41d081190d860e541498bdd08ca355461689bf17ea0dbc1c682f505ee1264201892293d727ac0ea491992321fb2491c86510c6345c5e185eb136609c4065858d09b2187c31588f0872b04645ee83f707f20e34432893106ce2f0c19d829d00560e542c646c3875204641d082c9076a203441f886b107a12ac415877b05ee1c0c4c3840d06de0a4c5ee837d0d6e1b0c1f3842f08620cec33c839319f601842af8b1116162c145868489153a2d2c5ca8b0f144e2b545c98b71040e248c3208d2b02523472491c9531246237214ec38d053a2812669c7a31a2e013c2054bb9809a02825d6c12d0b552e1e34e853a96330bcc21a833c958f1e9c19044e5975a0ec42724a4b9032292a480c3bf1202220255bc6910a7529ce27b853a89cb0b445d68b370306061c15383c906b6334c66a84e5146f26cc68a44e581aa2ee4272800d074e0402272c0390d96264c39e8b0716222e2454e8a37158e2e1c54d825b04ae065c0cd8993084a2f8c2598483077e29cc53c8a7b16ee2d045818a9f16a22c644e28ae318f2001447c88fb129202ec303873716162d2c55b857719ba1dc425f84e50f7201e42924cdd90021e144964cdb907e21925dcc6cb1326109406a865b0cee14f429d84b5074e040400684f70e061ce45838b1117122a7451b8ac71536095c2bb84b30a8a1ab45dc4cd599961b2c4c984250dd619e41d3873d16222a7454d84b3073611dc41e836b1345334e2398112999726dc68a494391ba250c4944cc78df21cda65fc4f70b9932f64cf8d14975b2cdc0c38bad196325cc4cd8d14975b32c45888a9d15362eb265cc40d068132d629b853b0c3e136a658c183166e0b441ed82a7196132ce33c8cae99630f0c1ad86cb195e19e439e4caf97a60d02652c57f0a6d2eb61ed82d1166e060c15386eb194a0d6c36580d50792315c1a0840d086e12cc33c8477175a0e5c18b800d0156040c0618807134620f439e8b07171228dc5c38bb9195323ec4954bad88ee1bac06a8101175a00341ba837308fe121c23c803900b60efc53c8b41138a1cf45838b0b17122d2c51b8ad504b6095c0cb821f000a0a9405d86f50b561ca2652c3ab0746328e0808bac993f21ac4324c99989e2192644c7290b9d321e280877894cb2e245324c65854e0b2416182b718ca064a642c65113c109de15382c905860b1c15b807f04ed320e34d8ca684ef317c13b4c7f898a1e4263ec5eb10c931ee179833889ab00ac26a4c7797aa221a63ac34100a20c8a373c6e70c1531b62ef8d14910f0f544434c6b87b20f8c19c4c6988ee121c244814d140931960c881090dd5318e1ea834098bf03fc084800c8533209c14c4c5d8366311262dcc4f10c531662148999198d27464b989a9135a10a433a89d098af0cec1eb8d1698a7042c461435b86b6119a628c2d1032130261d78c36977b2d9c4324bbb8abe0d025dcc47d0906224c12b4bb79302226c4ad4b2596962c943d04bb589be16925d0c57b096e2e825d9ca3b15972d2c5654b6b96d62db45cc4bb199e205d25d7cbd5062e1de400680310f212eb60858c4b001a2e9e18b833a86b70f541ad4ba38f6a237a59cc0d501e60b340c54891829a268a422c47d16710d6e1d383ab07520e5c1e48845127e26045d189ad06b621ac41f889105f61e443818341096a018404d88850cea0b1c214839316222c2c54e8b4b1536289c55b82070a3e137c27184b317c62ce62418489195d29d65bd8a75077d0d6e1cb83a907560e9c49f8bad06b6230c17c834086b70e5c1d483ab074e24fc5d6835b0682345c17c89d5862e00324e8c6c9198d0d6e5d68845174626b44328ba707820f0c2f985e716ce0d0468b82fb17aa1de41ad89a308ee12945d782c30d9203cc1ad87d10cea1c0c005898107920f0439d8b0716222c145c48a9d172a28dc5638a9b172612cc12b84290826274461989d5018a1a7c3f6860d11ee2ce44ab4baf859a03fc61a4bad908a2e8c4d689810782018404d8c4b110a19d40a182c7085221942f985e703121c0c39d8b0716222e2454e8a371536289c10381c117ce12cc07986c908ee12245d5c2571753087c07b4ba7930206545d380610136221433a82c7085208245108b6d161221942f3870307252e9e1f0834097470f7c5d18862974b230c0c54ba39a2a2d9c2f983c310d624cc5d182fb0f22023426a8625123a24f25d1c86b05f60d0259cc89d113603cc5d088050ee2323458c822916712e862bd8579097225924eac21d043207b416849c7858e10a41c989c711c127464e8821d0c9631124e8c3c107860b440c084a5134524fe4cf8c3c910f0f6c19c48458782221c4d488ed1812218c61e87a310a11a4634286910c1506f61f2862f03791cc65da89d517651cae5d988451759164649f85910e621cac5d349bb93a22e9247acbb9177623d45de496f974626ec5da496d97662eec4b68bb4862b2e8c5d48bad062a2e9a4a7cba51746253c5d445cb9762172c5d94325864a341a013cbb71756009c5da41a98e6206a2435cbb71a262eb212fcba304be2ee21a8cbb717720d445da455f975e34dc5d4425d976a2e945d58ba104ba2eda122cbb310d62eba04ecbb1176602745db4169976634bc5db408f848a) (q (ReplayFast.packedGroup 6 0x15fc6d14b2f8cce2c9e44e88de9647162c2e787170be92c862a884ff0a0217d43058779099e31ca58fcb150ba2173c27b84f30aa600342fa8b1d898e31ca58ac7170bea182c589c4c318e52c3e343853c822f041c08b800c8d2700d467b46498b7216f43248a690a6d1a1e34986868c93015c27b86491607131429b46498aa21de429d85370f5e130c324860a95fb16242c584c30ddd2bee2c585cf0b9a1934372429d97aa0a7468b4af9858e31624e3c679138d2a3e4ce8d3c94e32a3c5384a11951e2842528ca8f14a1298e5478a6294372a3c50d4ae396062b8a560cb0315812ab65818aac954b2c0c55249fb960627ea4fbcb0313ed28665818a1895ef2d0459a4abf96822afa555cb41155529be5a08a6e949f2d045274a5f9682297a52acb4114a90c2e5af830a93df2d7c4f743bf96be0efa579cb5f1aa52a865af8aa095d32dec57449ed96f627b2002cb7b00092bc65bd8b7895cf2dec5a94a9d96ee2b9a1e9ca9d07a528fe54e8a3e8d632c3c3584643961e190a53fcb0f14fd2b5e5878ad6947b2c3c51e4aef96962bba05ecb4b0179012e5a5804a80472d2c0114aed96da2bb2543cb6d150d277e5b689de937b2db44de47e397121f8a3c4cb890f112b965c48ae48c372e2430d444d971211324f2cb8913c92bae5ca8aea95bb2e5456e4a81972a2a024f3cb9513cd275e5ca89d68fc72cbc3f14aef96621f8a3d0cb270f412bb659187a095d72c843d04789963e1e223b8cb1d0ee12ba658a877095cf2c4c3b846b195fa1ac2572caf90d612b7e57d86b095bb2bdc358464395e2190a544caf30c852a1e577864295032bb4321461b95ce186a53fcaeb0c3529de574861a8c0f2b9430349ef95be181a4f6cadd0c0d1136544844c93cf2a1c22643d395020f4a4f2ca7f07a50efe53b83be817b27bc05e49e393da02f2025c9e70095277e4f2804a93af277c02549d393c6012a011c9d7004526f64e98022800b26f40024d9d938604041688c491ac530ae4008d9c93a30aec4e842b1878a30aa0d4c2b10351219e15c886698b319e462c49c79332271a669c31d19a5272e4cc89ca97df26745f74bcf979e17ea5e2c2ad1789296652c814c9b130ac46d745318a6236226b3cd671ac5335603b8cd4885b17542164d3d876a34f2606c9b718192ce60758b38916b0acc45a4c2f96ce30ba5fdc48717f5354633c8d5081630adc0584bf388522fca4ecc9ab13b10c56054831498cb26944624c0987623022626c5f3189930c64d48c30988703fc6214ae1934a2b8213bc27718c9258e32b89629b7f17342e787250a0936f64e18103189136ee04384fa9b73056400646e58dca182a6dbc155001936d62a985cc9b67130c3054d6f89ae35bc1034db1940a03241ae4daf838e1c041464dad860a0cea6d5c1c1051936a603081749193243c00288c916f9369e32385369b4b096c14681f11b25368e34585349b431a2c3b54d9f84ae0a2c6ad8a349b3b12e422b85f90af52e4e5ca8b929b37065c12d4d9989c614926cbcd590a4d365638c860a9b270aa41038209038a070c0cc819707d105ce2bc81730af51f964ba87e49b23227c46f4b939726256a6c7cd8d021a040c4618c49032136360c9818f028631226c5c5f50b0d36260418a0b0a5e0034081858694430a1c5108b6d1489361e5ea8d169a6b25bc69a4d858cea1cf26c1c157001936060428d7f862e345a6bec4c70a6d25863b884ef12c22c526bcc7970ee21f345898b77165135ce4c586c70e792a8e5a08aa29ae30b8c25f4d6b9196255a6b4c6450d451cb6322872c9ac706446b181929acf020c50586eb001a04040c74d6581ce35146b1c10b0dd535266af8c49032235240c94d61821600326afc101028a063a571cae30c0d3576439892c9a93042c0a5800c9a8f15e42a2854316e935160c8818f0202312a6a1c1c5040d34ee3aa892c8d0f1a1c3054a799a2a01d45e349b9840e135c10481c5038600144dc89bd16ee2dec5038b5d115a23744398871035d27362bc857b0a86151425c84bb16e927160e281c3038e00144de89c516f62d045ae8a79139a31ba63dcbd518f534e638d860a9a6f280c69ac76b0ed21b6c699c7170c1534c62a085451a7134be34b853c9a5b185c01081ae94f729ec1df445998020cfc22c891a9a4f06640cd887e9a4b35ac2d64c9d96ee3272623c061188d273e5bb89ce9a43130c2994cab8a9e181c6558abc9a3b05542e74d1b8d361daa689c8ed18c21a543504d0f8c3a1bb2685c5eb1a29341e2068d169a0b14ec29e87a50f1e1de267cc58b0fd603442ae4cf78f1e13621afc45106bd31fe17b8c7e98b726dc62d4cf19a2e101410c4ce99352218a66ac06100ea2dc62178d16961b1b1c36581188ac3158428f4ad587c61e341824a9b8ab61732497c3a90525248e2af833a813b0ea404e85558d920e5636382928583041408a800c813b1acc1ca86cb075e0ea42308467076a0e841e3809d126615544978862813b0f1c6aa82c1124610345e9842f07f60fdc4cc867905ca289c1a7836b06ce0cec04e82d514fa20fc381873b16222a7454d84b30912163612080f6813b0e0c026829d013a00ac2ae858c944f0e341c5886b05ee0dbc19d873f809a1cfa491cd55185a345c19c802906da0bdc41588650ef226fc1c68bc30bd60134201800d0f5e032c281858d0c12) (ReplayFast.packedGroup 6 0x37be0e384df113a2a1a1afc35f02220ab45ca8113019e1c1c2f98489130e37bc6f98c990cea1cec5888c9109660e9c20684291b0137ce1af8df1872e044a6f7c35f0222044c067898709122e5415681030e0e1b2c1cb87391622324425983a7081a312c6bf4de992b22c6c47c83629b9b108c61fc19904112c6e4ad89590146227c47e819b1bd227c21afc5f306be063c0c680cf0e0e12244c38b1b19320a9c33a873b1622324461f8885084e12ca61fc2a719e52c6e58d85f306be063c0c68dcd0cee30fa6e6c5f306be063458d818f1b9a30fe624807f110a0b5c61f89db07b611c41e2844f041a2b1c4324dcd9b9a033c4c385f306be063c15387070e762c44648818d163612242598ded960a32b45858c67019e17cc208841b084a312c43280ab101a21ac4ac877b11f623e447e83bf13e22af41b1854d1b5b13842d24b1b9b9a04ec2f9835f031e0a9c0678707130e36b458d87390cea19dc16b8deb9a2a1b2c4d44de9884608226e6c5f319b60d7c2f9818d1b9a379e1cd88849b9b17cc0c7818d05be0e6c040826b089130fe1d3888496371c1c6d6873a86bf30fc58d8121019e1c1c2f98489130e09dc1af8b11161636b4648829511de050c4618a59051a003c259840d07d63734212832708320ca46c6863905ae0894110822314f6302c57184e30cd214926e6c2f518960d026e0cd5506790d7e2f98277019e261c39c873b0d6619d433b858b1a2a032c4d48c490d960d7a6d6cb1116162c1414a8c67189b32b46d64c3f8be62c6c0a2814b02a230fc0c98dc1189a1acc0678987054e1c1c6e68a9919821cdc33b839b05ea379621d83409b9b261c153848f09660e6c2068dc385ea0d026e0c5f312be313449c8d149b67001c00481669b5b209c24785ad0b56256414584e109c614fc05d86ad0fbe16242c5854d1b66189455e800f06161dec26c4b1b9636033c2f98dad193209dc4c3848902421c1c33a873b16222c2c648829518ce02c41cb88c3001e12cc1d38429083a104c6e382d7044a0884111896b14f62b0c60584e30b5a169c40e854c9b5b17cc13b80cf130e122438383971b5a2a64660873b0e7219dc36582d71b1936b646184b3074e10340468d170712219264cc9a91a2931362c585bf10c92c6e1cb815094232034432495f8be628dc067435f85ae064a067c5f3019e3704089430387b60c0a067c5f306be033c5e48c9892bb315c6d6483b94222d921afc0cf0be6332c6e18c4d022612d42c58d1512e6269c4cf883b1baa36744ae895f0dd605340a0803506de1fac1af495f8cea09dc0c6818f00c20b343658d8515f22c44585809711de081c104851f0a4e0fbc0cb84df09c61f240eb8c4b142a02ac002483b8be6332c0678dc3022634544d382770b1614fc41d8dcc92bb033c2f98bd1029e1ca440585d100a6112241dc9990e0a19d439d8b0b18ce219441e813b1075033e2f98dc302262c6c0678d671a2a37341668b37133e25740c686eb028e050426385890aba1bbc3bb86090c3a141c29a495d8be6033c04d8865105f0e6c41e40cf9636370c08985f31b9a033c59b80a70b2a063c01486ea819f17cc6e18b1b1b3a332c33d8dcd1baa044c359899904ee1cf4588809710ca3454627882f12be267c4ae80cf0c4a134c375818f0dde09aa6f1c2f506dd00a601580291bc3162462ccc5906dd374e0c6818f00c20b342928209040e149c26f84e3032e0fd426081d714362a9a58dcdc3022617cc6e68dd31a2a269c4328c4f105e13142c48b1b031a063c1358ddf85be02626e9cdcd1b86044c35985f31996374c406883d17e2313c6eb813b13320adc38286750e6e2c4445c839b05ee0dbc1a1837715f20c1c442833a9bbb137c6edc47b090225ac5b288ac987f01340148c3f1bb30d7c1b74d0d829e3222067c9c30b12157458d80cf031a0a940308d0c9baf269c68a4dd58852109c16888850b29374e2f988649ba3141c6e7c6090ddd37362f98dcb97a221923edc7db1255372641e88649b8f064c0c781431895371604081490319370e2f98dc190ca0e5c41e4db3916e2b0c2a64daf916631826d1c4c30d16182c38c87609aa7015c02a840a9a7b14ec67bc00d09f2182a5b6c7c30a4d01360268b6c98b31fac2ae46958d2a220c26c4c258baa13142c24b95821a040c0064b8982ba0c5c5024b1398c2211e3448b129083211c4208778967b2b8c5b188aa87d30a2c1468221044607141f4414b829605140064b15981622dc60889050c0d247649e8455123920b6416830b16792c4e347860a94d3260c38387388c2b1854260452f8bae162c2a9852f162a157c5348b1e8c9317542e485d10aa6157c32446e38baa182c3718b1296f71ef43d9836296f3063c0c985bf16ef052c0a2858916db00ac0064b5f831e064c0a5814516ab282c0064b538aa616fc625818c969719dc612885c9683063c0c9814518952cd659a8c72917b16dc65245bb8afa16ea297c58b0a5e162c45e85530d1613ea59ac3411a2e1e3c5aa47a3801a1de432587a700bd16ee34885328a5f16ec2db87e718e6112426284c30a5e013c3bc860b0f4619622dec5bd166a29a42e484f30bea162c2c280bf00620032534cb350b721a2c5348534966b01645a045bd8e2e16f459a4b418d1614ea598cb3109ee13cc59a80c5001a1a2c6144b358bea36cc2c24b318b9a)))) (q (q (ReplayFast.packedGroup 6 0x444081810d01aa17cc13b80cf130e059c429814d04d6270c33b8c31062e312c3658c570676345c39e849905ce0c142068bd3160e2c445858a0507161dec2208bf714ca3244633880d107e0d0c076825704b60d94259870303321fd424189f106c628ac27080b50b590a761d381670be6214c0a6818f059a06340308277019e261c13589c30cee371461885cb189602343658b0716222c2c0558bf71942324404b88ef16a61034208841b053a1c0c6f6847d14f62a940768c0b09c633ac3018c978336224c12a40ed81da366a14ec167029a17cc41f85531a3a36fc147829c96a71b2c4c3867709662f8c10482071bf2120c0cc81c9833629ec4b58c0b16b6072463c88fb15c5214e1cd81670be6033c1cb8113130e214c166848704ee09ac4e18c310b961b2c5838b11160a2fdc6488cad09661034208841b16a61c0c14c88fb11fa29ec4fb8c97189602ac449825704aa006407c4c97831a2de61a082f50dd52d4e2f988651862044c0b3880b106e05a4625808105ee0dbc19c835306460f042384a67859a063a2e5c26b186217cc13b80cf130e059c4e1867701ce0b3436587370dea1c0c0a7880b189602042a98d1d0b9620dc2828dcf14cd257e22d835c90a716544e1867701ce063c4298121029e013438188270b1231cc29f86b30b5633b4399426b84d6257c0898af5874e29fe0b3814d172a044c081810d022217cc4e18c4b062e16542728499140a0e2c499835d078a10fc68b49c385a236f42ca495f9be209aa33ec6b9198d183e0cd86c504b509ae2f9827702ce375433a80cf12fe270c135814d031a063c03082cd0cfa183c381873b16222c2c584809711de2704104819b12be29fc3e48527138e237c3c28dd294ff05341ad8c4b0932139c07e467d82ce17cc135814d031e0b340c68061138609dc6ea8675019e25fc30787030e762c445858c91012e23bc2598be31bf237341048483074e29ec0cd8c4b154a33ac0558c968c1f17cc66d826b8be634542f980cf02ce183c4d9826a8c1f19d46ea848704ee25fc381835f9a021cea135c5f310ca17cc1cd8b531272162a0b3c0cf0be60d7c53f848902ce03540888113172a0aac01c80831a1621944b989af13522034135839709660e9c2068d7e84d71b2c3838a9315222a645fb8cad1982143412d895b0e6e183c31b89ed1bea2bd433e416786be29fc0b389af186d059e1af85f302ce363c5bc809905be09ac59a4ca98d6e32a269ec8fd12ad2de653f85f306be059c3488e0682cf0d7c53f85f302ce026434e8b870326063429e8c2900b20b5c261800d0196342c2c586ef1351059e2f9835f16f217cc1af8a7f10ca2c6c0b34ab78aa605a4262858882cf064c0c68d3d1c16059c02c8ab69c17032c135858a9a7b052c2e28d7c94ff29fc1af85f31a7a3454705810d02062e54461808303221d747014e0d90462eda705ca7f0be60d7c69e8d151b1e1d5c59a4e07831a380661488c29a7b37c41af8b1b0be60d7c53f818d032634543ab875d18e6162c61484c3019634f26fdc8fd12b129fe2f9835f14fe37ec088810d02062e54461808303220b7c7004e0390ca24cc27d4e01810617cc43289330d0e13ea6fdc0cf0be60d7c53f8def9a2a26cc49c8b349b1f064c0c78ba39416230a59ac5f31792327a53fcdf1019e0d7c2f98a7f16f202640c9818d146e0e6c68a893910ca162c0658aff09f6084459a45af809216ba50dca1b17052de616f819316370e6c04d4a7f92be11261cb829286bf17cc1af8da516f20d7c06785f308920354088810d02262e544618e031c0e37fc38a89810556122421484b3152a19ec6f789c115262fdc6fd850d1c011126067898109122de41af85f31b1e0aac22487151c1210a433d8b1b1bfe12cc5498a91152a2a645fb8d5b197627046f78df917460a2c1468e0b14fd2e8e0908137026206345158af300c227cc10480f9033614342514a7f85160a3411282210446070c0e288b71b261d5430381f114fd2c6e2f9835f16f2382433d8429019e112438a8d8f0556260424484b315222a5454c8d5b195a32ec4e08def1bf237fc6fd87f510062c6c145828d1746382e1128221044607146c987550a32238258dc715055626042448121026e04c40c68a2b1816018458d882318212e8e33d842905562604244828b051a089411181c517461d540cd8a7f8da229fa704c2dd1b1937ee38a82ab13021224214867b09662a4c5488a951942356c65d8def1bee38143038dfb164304c4580c221051511265bc835f0be6054441f818d031e304c59187570e9e154c2a8844916422c02703c5f316f2336a6c7c5f305b61b7c6e38d8f0326063c429804d18e52de61af8b790be636964d78d14989b367c111822115262a4454a8bf71ab632ec6d24b7986be17cc5bc82a705560abc08886df0326063c62480cb0b152de66f88b7906be033c2f98397189a0b740c9818f1892009c06580c91c0e1622626c981085204ec38a848f09662a446ad8bdb1899381e349836e9c0b1afc6544b7986be0e5c08985f31a2a21944188b7902d21d5c639858b0f1e154c6ec4e0385ba01fc0c84e018fea200c5d1819b0da2096a5d1cae3191a2e8c6084dff935a34526fec8e111e6237a6fdc4291bf222dc0338d6e9bf3065c03882089bef21c4368892c9beb0ab4365825704b608946f9c2211875) (q (ReplayFast.packedGroup 6 0x31d60ee89dc988f26dc61e4c41942600340d8821c986308e406949d789c6275a5e1cbc319b52e9e5e988ec957b106c53d429d83b62f9a06bc77318c2329c3c688b318e9006601483af0032373c4cc8029059219f414e8bc30cea035c03a8deb0e0a04b4170873b1622324414a8abd06f20d6c23087f5078d2af6030811706da2e9a4bfc7dd04b5219e1b4833a8fbb12cc146840d188d035e00c899900520b2414e8bc30cea219c382812d0e760274588809702ca05d406b87dd08522be423d8d928fbb19f46e7802905920a745e18867025a266433a87050e762c440b2817501aa006406b80e31616319c14a8c9105c20de41ad8461078e0f9c6aa842f185a2fd424480b109660894111841d077e27c455e8a2b09c6169c2d687dd0a990de64bf832f08e20bcc1ea888706de0dec1bc432f869a11541b78a2705ee0bd4197831717aa21ac3bc800d06f2032c3f6497f88ee113c259828d08e210340e082f307ba31141b7834f1425219e00c8dcf133200a4164867d053a2f0c33a8cc7160e2c445858bf71922025c0b288ef1bd610a4104820705ca37340cb819b096607041f78477013a25fc06a816b10ce11045f18c41187a1a140508471133d028617983d518ee0f7c1b78341126202843bc802b0f21219e43389f109c630c26f5cdeb1ba337b41ad8461093237441e34ded9bda05640a98a13001a37c617a8def86de11441bd8c5708e137b66f68435093211c41a6820d065e0dba6f6c3790932059c1798c2d06dd0de641580fd13460bcc1a78a130681059e24c837902cd37ae083811706da284c5d34cdf841a0f1a53eca1313e70cec58c82d586d212641c5401980520ebc33e82931b9e19f45ee8d550052335400c4271800a302c50a8a7b03aa23f444e89568033373c33e8bdd1aaa266401482c9053a2f0c33a80190e0a1cec5888c9105aa0d9c616834f12621034259833b17e209c453e42d59b9e19f408c8bdd1aaa11941b78bf505ee26cc07dc86b10c500666e7867d17ba35541f38465133200a4164829d178619d46e984290152289c1b38c2d069e24c419d83fd05aa02740b68d85160e2c445858ca1012e319c4778209040e35ec00c8003016603ec2d585a7101a137426f8a050f5e075c026877914321dec3c88c1110da1f4c49640fb8dea1c0c37e86f7107a34ac4b8887111ee24a200cc01919be03ec27189f30a4a147c55087bf0c2e130216ac42913320b2433a809d1b0a2be45838b111616328404b816511de082410381751af60484094812501fa0b544358c410ef606746058a7b182221cc47c8928833b00840ce851f1bab137c4224dd397ba02a46e8c42f1aaa30b45134dcf874200a224ec497093a0f1a6e2c22104ad36fe4398d2299bf337c07d40a791be029c2924dbd91fa24a268ec00d1426370a685c3e7078d33b610e8c450c9607b2675c98b17c910864398420998f1cec39e87030d96267c3818c3c884310844704c99901a218a614c4d300192ea60ec800c966b1c943054af583ba0a8a55bc1c1054929fe0e080f693870bdc19c497f82ea095c0908ba8918b12d42c4488f90e6214e47e88f915051a7e311869e8feb355466a429d80520ebc14e461591de14922c6c4c11546128a14ec029053a185433e8119020e045c1d08d15062e0564432883d10d626cc17b835b06761264509804f041a0b942c64685862e0564502467d875200a230ac029075221940148d15074220f441f8933095626cc49c855d0b1517ce4f88a4f05dd16ee6088aa50c2916be26f893a860321941a082f702d10a76014867513320a7415a8b1116162c1414a8c67195a0c041d0886509121c1c4cc880d107e21ac5db8959025a16ac3bd80b10d5a1f7c185844b16fa2432180c029053a26cc13d429d80520e846e4416785e60dba067c5530b9d029e31e88ac805317cc0b3802904d62cdc0b385f3005209ac16680a7019e04340818113172a060c2728d0b10ca0e5c701886b11c623a426287910a6e0c0402e8d16819f00a405381670be609ac16680cf029a34540c689a90106219459a883f10d620e426285891ba216ea067c029014e059c2f9826b10ca033c58d818c819f1bac0a7814702fa131c61485370d0a1e9428340a782ce17cc014826b059a270c06780a71a2a26cc14e810d0206044c5ca8a7f030613941808865126621ac27d84c50a6e1e4427c888f0d450a7606785f30052029c6f7426b8b2a020c5058b950dd6063a053c0cf12fe059c2f98dd504ee121c1cb8113096600a40b385f3014e0b342ca818f14161baa053ca9919822a5465d8a91195a2f6c06784870be609dc0b38dd5138619e44bf80290cfa029c03080831416081c104800d033621944068ab70e061cdc4ad86b3113e22742c58d2b0a7e04e42d740a78be6059c4e18679019e25fc014818d10161bac38184c70e6e1acc639402982ce17cc1358b37005226bc46285f50d021c6c3b440298be6059c1358029166e0e5c0a68af5031d00a62f98167166e165408980a7031e1bac014814e84d709ac2f98c990be6059c4e18853029a0a74089818f059a0634030827704d61fd42128677019e261c6f5873d1622025c104819b0332081c6fc8b0b11de32445838ca116a612cc5f18003090621144f8863f18632a8c67547f59896139c432429d874e0a722e5c7030e750a7614e8b950072) (ReplayFast.packedGroup 6 0x4b405086df18e6162c29f8dcf0b1e12d4432880d10d616ac3bd878f15b22b4c633836f1922335c5cd837d17ba383405184b319aa19bc63f8526865f1a640bb853a814300a400c837f135a26bc33e85ef07420cbc432886b0c221a4c255831705ee0284491469383d200a400c82b31bea04b44d38715091225cc4d689af065e10a42598a911ab60a2c11088b5038632b4706867d07420dfc406886b0c2225643bd84ab11f21dc4006800f116d0cbe014867d003226b41d0837f0bde2194308882b065e10d42384611875e00a21bfc029003207a44d389ad135e19f42f780d50232041c08b837f1b9e37d4432897305660ebc096871509122034435877b071e10a433d8763096633ec3088c4c871f284c18b82f706750dfe01481e91bea04b400c89a70e2a373c4d6867d023203541598489135e25cc2f78865101a21ac3bd84c50d26196c34c8429096633ec3688c4c83d307a46e7837f0cfa046400c85ef18e62f0c2c5886515fe21ac3c7836f069e15721bfcdcf03d20e3c00c89ad135e19f42f7802906fe31cc2c783af01432194050882b087e0f14238458f803217bc38f437f803226b46e781e9135e0e3c01489a712e619f42f780d5020e045c0ac837f1bea0ebc18b858f10ca2034435877b11c60bdc19d804f1a721d443c884b50ec611dc152820d04811d8e33d807508520b142598a91152a2a5c6568cbb19ae33bc6bd851f02ea167c6f4475198d622523a0c3f7087d0dfe6e780190bde0dfc3ae86930e3f131464f46938cfa045c08380190bde380c029853286ff373c33e810703d200642f7837f0ec61c6c30580271c050dfe00c868a83d300644d6867d0dbe17d43ab87411b9e1c7c1bf838f003226bc34980290cfa1b7c2fa87570e82373c38f85ef03d20ebc0508865087e20aa349c67d00321b7c2fa87570e82373c38f8b230ea226b42f786931c320d3c498834d0aba09042c484fb009a0e1a349cdcf00321d442fa85ef0caa2194349886a8e3f045c0f3871e9647373c00c87410eae17d436f89ad0cfa17bc0af883f1c2e2c8c2e885530caa38641c38b0f869a09023ecc8f90fb224aa349c4c50a650e3e00c89ad0cfa17bc1698dcf071e1a4c6e7867d00522c3c1d78dd0961f00646e7867d135a0e3c70882d30bde041c08b81d919f21d1c5878027042a06dc31684990b0a157449889331c2933e633e811703b2373c00c82d30e3d0e3e16986df0bea1d040ee871f06ff38641a7834d04820e1c1bf838e8e3f041c08b815905460e1c24982408d270464639871f1c3633e41b7869317ba009c30f81b5181d386e34c84c3161d38661b783db08e2114c227838e9c2f045c2c0815b09fe324a471c4cf11c538462f7871e9c170d0c4df4c278f7e309a644c4e314550bf60068a1305fa0d0263fc41d08262334429895498fb0cec1a083f906451c7e4b7871e966323e44954b0f85a62c3a353c8fb0d4e24aa58fcaf3039a0efa587cd390ec524e647c895891c731cc2c280c50ab916f62de8b31163d021e34c876a8033021c6e7883d003231f22f5c4530485027e0af8c88810f00642f58dcf1a2a238c04f89a912e600a46fa88650e06203443584c5010e0e4c5858c671c220ea463f8938810f00646e7809f0bd6219443584c51a2a00a458780870752041c49cc93918e5238e1648028813f00642f58dcf1a2a00a433e8e0b178621944358933098a385c4718c7f0b12157404f84aa98ff041c1d7855e91c7131429e88e3075e31fa70bc0191b9e17ac705886510d61314014869d0a7a0ebc0bb4e159346015c1c64e138886095a04fc0090016027a708c5370a7a137432385a50d4614fc30e85849c1f131c6c1c15d1b05382e00c85eb146d37d66e78bc29bd72abc2774dd3891e256a612c3631822128c1158c0a950721cc5414bb9993a281c0d64b5390e2128a401c86f100624b253ec9ef03462bca45ec3df07b61e42281c55f0b6e14da03bc4c5184a31cc45e85530abd006603b8019136e373c61e4077803201dc2818ce89233048409684991345140e6e7867d003201dc014886b08ce11841e383af05ee2f4c131cd55067101de4c380290592373c33e801917861c0c5a98077075e027439c8b11160a324414a8165195a29f413180a10a0605d448c8489116a02c425980af081a106c4e2800f01c62f746aa8c2d1a2e2ee44df491986f205640a9800d05ea0dbc1a6837b17a630b2281c121025a0de2050c887062e02821bcc49901f9098e01480190cfa373c1d7809d14fa0b245e18703130e1ce458882951922098c6e9850305c20de2281c43b065e2f0c2328bdd1aaa30b468b8339071a26fc50982f70806032c28187af12321de2281c5030c12191c44b82b09ba737ac6e94a7d803219f46e7807706da29f203bc02900c201d403b8df50876045c68b83411aaa0bcc1e3832f889e0cba131c029025a04846e7867d003237ac1314b538cfa373c00c802910d62d4c1d7809d05ee29f4415836f069a2f4a53ec029059219f46e78bc30e06261c39c8b1102ca025c6488b0719422fdc00c80d50232041c08b825702ea0c5c05a8121025a29f25a9c02900ea01dc6fa843b022e20aa131cbdd08660b2c2328bdd0932076c2c880f704c60cda53eca7d067210345a94df580ea01dc21d8d809bdb23f463c4c3f8f1623c220fc41f187d331e24c81531345))) (q (ReplayFast.packedGroup 6 0x25cc1d78073135226dc2448707070a2c4414a8c91137601a405284b30012103421282d7189206c46ab8c45024236aa052c06913762b9c1d3839b075e377c005834f014901a600c8073136e1c1c15b89a915ce0e145828cad161623bc5888c91052a2c1c65084890d8e25cc63784b300d20ca420784191532149402280490519029646180a510be268c4df83ff17b902960c6818f014a0b5a6efc3af0736230c4dd801900e626dc38382b713520e145888c91091225cc006803918de355c6eec4250965355e16b8e6298df006403989b70e0e0adc4d48ae7070a2c146568b0b11de2c446488b0719422fdc24486c712e612cc1948327081e10642128a990a4e12dc25d82591a36037c66c49bb803201cc4db8707056e26a45738385160a32b458588ef162232445838ca117ee122436383a7075e25cc06a89bb0202042c00684b300720ca4193840f0832096454c8e7a95cf01cc4db8707091226a41cd83af12e60adc5734c3f831a377c0c74bbd838a071c53a8d5695cf2d9c00c8865101a21ac1c28b11160a3244656895b113212cc20684250d3a30fc6fa4a998cd219742358c6f18f22b9c5ae40739cba1c1400c842707360ebc4b982b715321b1c4d98739107a2c445858b09177a324463388ef13821f2433a842109661f24748842711be120423d8a7514f62d7474980731816151409885ab0b4e1e6c6ee4e939af6029a748c0691b312a6672e87050032109c1d38973056e267c24484b31532330439c86c9052513be2d285ab008a13ba747c88115c61e143c085410ae939761d7839b107e3972746c3a705253a2e00c86c90e713a261118ae31702243a743ca1112b13a1606d8c0a9d0721cc4704d5d9816357453d4d439aaa345a20ac4151a853a0650b81d49cff329c44180fa84db049c1364e7d8c0212dc2784e7b8976149a73cc12700ca05d273bc3e1037d1eb63d6805d0a0d39d64418c5a9ce71c1439c4e7197a2218a737c22304ad39b62ef8c129cd720fc734c5df10c9399e49889a29ccb019c6c94db792d6143a016c21d043602fc0168db69cc731240c54aef91f21fcc5774e618a1e1dc447c8aef8a8620745774e5f8322063c0418c5e911f115c495888f1259396e40688271cb5214e44f88529cbb179c4324e5b8bce304a4e4c67913920e4a728c5e71a29143e40087f30ee109ce139825684b3095c728825a816b32744f88a071456151406f8577096e143c0d685a7016a096272cc5e71a91395e413848d13e228ac09985450b55395638387030bce053c0c84e53879a24b2728c3cb0ebd393e33184df113a2a02726c1dd0c15321634d80190bf61dac3798c8483c7078c3054d1b8ebe0aac12a4c858d3626ac68d8c850ed1392e244848702991dae2fd89af0ed53926260851c9c8f02d44494d6182023582148c1d905220034085818a9c8b2fdc60e825b0aee12dc0d64e43829a30cc07b810102162ea2126c9a904991c7e622821b0c461c7a720c461078d38fe17f8dd89c7b076c5ee4e3b910624f271cc4df0b4d38de0da868f04392ae6242813b05151c9e383870517a1079e39381e683bf0a4c1d481de84db048c5154269933e2ae20efcbe704d20a4c13680ff18be31240ef8c45074e10ba6e7c8c3140922f64b48dcf118118d61ed811706de0d3c498800d0ef2134c45e45cb9306172a1f9c15300190c4e37a82a0808f081c31a83f3008e0c4a327c64f0cae0a8a71ac3c50786002c0a98357198e2b1c1c549f995e627e2719c4f7001901de2ea807680d7018c0358c0a92bf03344af4e3183d60a8a717c241054938b63e18bba9c5711dc4d14db986fa0cea614c1531b7105560aa8c289c5321c45714e27954a12fa712c4f7011214ea711c61d0d45038e0718d9a9c4328cc3b8408785ba021a06ec0dd1b8936de02a800c82b7056c6db4da39b4631ca70fc6bf15fb1c3457e4e1d8896095401d82569c372b9c4404e198c320f4467a44bd8ebe29ec25e8ae29c2f008466c4e11849a1d8c305483b907634b223ac8f708e9383e67a822719b1380e3348ae2978321c45e04dfb8caa192c2994df581321a7429e4de9904a0d8a6d3cda70a7937462c485b50a65373e3b7864f12d136ee0cc8c3b145624244f845498332065c4b58a7b0c0e15246054c87912e329a614c239070d2d560418b54899f30a430584d1099e321c0064afb8b12383c57d4db582ba003230ac61516152bf647d822515c92bee57e8afa917f154c2c486250c151ebe0ab8db4863b0c7445f87ae985313f427f8c290ef10d861e2836083cf079c151446b91fa23ec235448d891a37ea6d0c6871b7533e630689ea99ab137c33285248917088c245828a8bbb36842ee87190be931fe1b18b608d031a043b44c6b8ca6141a5e1c06d18152e4e4378926964f25d4051895912b62edc36888fd113e1dc412d81a512d50d861e083609647079c02f4ad791c223743da88ac911b1bc4459860b111a0f1a471c8830f210fa614681c307d113ae10382030796065c4b58a7b0c0e13ac60547638d121bc4630471f8d12182a349c7270c1519f65c989fc8c3723e440e89588c23198c59345ef90e219bc470458f880e0c821bfc89b15d507a626f889d0b5a256c56b8b9c8143164432282a2805321c430d4019803217bc68a867d003217bc0148973135e269c4d681e909120acc1bf8df50e2a) (q (ReplayFast.packedGroup 6 0x10b436b85f50dba34cc64984dd0c8e194c2be818f172a162c36f86dd0dae00641538b370eae13643e18cc518c20f6444b878b0b1113665ca80610a6200340558589096a13643c58cc50cf610a42918abb012e32445fe8d928afb264400c45338bb62e545bb453180561622216c5db085a15f429884f70b8a17045ca858b1d6e1622298c57d0bb616f40a58533181e348430e85308b7b282c6be45338a66182a2dcc295051114ce2be85db192610b400c86450a6614ec262809b073e1caa2bec42d0bb615442df85530b6e2d5429b84fb181e131c26287a30c1510b634385db0b7a16e42be86910aa2154c21685c316aa174427d8c0f1ad11a462be85b90bb6173427b8b950b15170e27b8b9509ea15445e48778885b154c5aa842c8afb16e42de86870bb632fc2e1857d1ba2191471186908b8716e42ed85d10b9e13cc2a885530c162d5430e84fa8b73176c0a58a0b021a131c29b85c30b7217222dec5db0b7a176c505808316aa052c5ca85530b9a13cc2958d8a997f176c0868b950b02052c65f4ed9840a32ec4f14c7f98fe22b2744c2251d113b5e0cc82049dab25ac5ad4dbb92d62e0a35cc2250d72095a60cc1971b752dae5b5895a8d0f02642ed86871daa130c60c860a9dab02642ed853c8afb130c2be860b09e6173275bc4c30afa3ada5e0cc1106c62b8c5b08bc09da70bd47678ed1885e2f72767cc4519da101419e4ecd82a2062a765c84711e1321e3d98c10929f22140c54773887638dc4a7821b18c2195c20488510ee6321a764c07b181606b4113866515c536ae0da81b3093a36aa6d7c88111eb2b8c5ac4787885223c22f9c8f51b5d0f3e01083cf0f0e17ca763c6b50a8215e2410c543104216aa762c7b90ee127be12d8257046e224c51681a513dd3b0e2338e40849b09343054107869e041c1b74db19b620e325d3c7c7174d3b0645b850e8baf175c2c3468385a60774341821a9507237c46e87bb1505049e159812700c605d275fc85111e12f963b8889f12d5263e4c78be49d7b001c005811a911b329c4468c6087c30f046c0834107c233b275dc17706813ae636d860a9d6f09143054eb591f22552759c19b040534d62f18d349d5f2ab47574eb195822b8c36784b70af615dc3eb854e9d5f2b8c3388e7c9a6b0b6469a4b2b8976147a3e5cae916561f2a756cc3b00fb004c03e4eab8da6201c4954ea98c9a14ea430c35110c210c44284ea78d661b7c3fe85789d4b2274389895a8da31b440144ea38ce62b8a750c4bf0aed3a7e0e388aa8f9f2ba459587ce8e5f18243974e9d844a1c34145445b83461b3c129424388b603341214daf9b5e0f1a74dcae10c15212659688491d330bdc31a4e9786de0d3423849e985e610dc63d863586de0d345e983391aaa0c5c31a83c680fb273c4f4807c9d2b2ad41c64917922e1fb2745c0e9117d398e0e182009cbb11ec24089f09c9b119c23083c71aaa10bc19e4d5383da086245dcab5165a03f470a8931069a1de41e388bb085e354a71fcc890a411afe35f86d115c538ee0e1828c94c723bc52343478ee2298c1a34d3f9a7e14826d1c5e91b45085e6fb82168bbb17a42ee4e33972e2562701c1c7050d024e26380930a691e8644d87a09beb1e5c0208b7496631fbc5984db585160fbc14347db8fa61f6a1bdc2f5067a0dec1b74da1876600623d7c5cd0f5e36d260cc4f30a752c764418cc48a0713142c485530a0522fe1da80188b9317542e484f709e616242c584c7117e003256ec5d50aa615446d0490b902e1c542d646c58c2e008467a45af89c216ba2c6c10d0bda2c7225ec58d0042007412d82510d72088c25e458d8ebe242c36286b90b19242e12b82550336130454f8c9d139e306454e80b312162b726efc7070e0a21326d5c2cb1c9a0a8a6abc5cf0ba2155c7194d1b873639aa59ac5d1181e2cd254dc00b09ee2a6a637c6c7100e15ea607c53b0c3e14da4ddc099153118ee44e863b12b50e764dd84f51542177c66d8c6f181e0e740854c6f8012001c2af8c5185ea31f2609c4cd05fe00da607c00910ca20fc0b488311c7d2bf62518aa3097d2b9e16680e69543177c1cb8cda9533053c628426784ce00da0fdc1fb1525282611b84bf154228b24ddc5df001239a441f8169099a14dc2af839d141519a636389790e7919764d48e3a8bd72f5419d455592e6304a052c069014a103e1cd8c3c865317ac09540a5856e261c38380a51ab62c1474580190e721b1c74640a580320e9c2aa82b7130e1c1c052828d075e070439c8b1119220ca46ee8009189206c416b8c4507ff103425943299622324415b80a50162261c007832907fe1d7c20784b287ff10642594329814a02c41118225161623bc5888c91056e261c383828d00d2302401e8049039a073c2598329083214947018a7a8257001c62f81b105ae09ba052c0a50242261c007800900d20adc00c812b160e2c445858bf7192223bc1d78c09074e3124085818d0316179c16b813702621b2451588b7142e0ffc2598329064e103c20c8a091a350ffe00c86c9074e01a46048707056e19a432e8607044a15041448afd03aa0d6c1f38e4082571c1c4c38009056e00641c2873b0e72196c36086b50d9206c40958c4905ae303c5f3412b801e09b4095812d094620fc32e8e6c814b01a460484250e0e261c15b80738cee0d7a034c2b70032) (ReplayFast.packedGroup 6 0x10140508c60892f203440d8493869e268a1edc3db06dd10b640c842c88733284280892c8867203440b8ab513450d4e4ce85f284bf138426f87710d7e2cc20f1c18103c2022c624807f04be10cc1cd81e2849b1bac07b41e386a6230c640820d158e268a0f0c18103c6097c29180190b0a078421c82d108be0b0c3648497130e1c0c39c8b0717ee0e6c61984931c6a390c06a821f0522093224bc4390a46078c12f81810736125c41e834d112110e6291858503c2078c219825f030201a438285d119021184228843917e212242428a29071a385445783208873006436384388ba3264c2304439856e340a0f0c5230b0a078c21c869b05ba17ec4d783dd199636743b4810f0216358439781e10c1516160c085e71ca236741aac069135d094e16e8e0918a606420f0c60903c206fc10a424d84a6211c43441e383020ec42c28355030201a4728870503c6261c4c987630499078e2c2835503c6170e0c0806910c620bc0c0806910c62fc440682ab00321b2439c8b05195a256c44c8b128b7b20f441c88508b6b121409d828c8b0b078c34d82dd14820874291876b0c523212291c3b103010f762fd819286ab0b440f185850dd60d5416883dc836f06dc10e43dd87ba148a2c2c10b186616061cd81808aff096c12a80af046d078e5ee82d71c6e078c38f4523908e08720f6c89911e10606442843b09fe345c1a082f505ee0bcc0c0810f05ae38dc0c586eb03da1c7a0c0c885087613fc18d834105e60bd40c082d10dd60d560c5852302022ea218dc9af043317ec68a4181910a10ec27f834105e60bdc17a8d170afe06042c086090d1e0864006810106aa23c43178cf11aa50866347860908760d0417b8d170636016c18f82190c5e3afc62d4581910a10ec27f8d1706820bd417982f7037e07b4423821886ab101c3d583c70ef20c8c1aa41ed80b610140f686570d1223c46308897135106060c080570a4610140f68ced0c1239da2bfc885087613fc180870500321b24155834105ea332c68a8489130e26a439c8b1116162c1414a8c9118ce32b42598e8711f60db40c6812111860a34413884703820fac54285ad043219040248cf91ced0c062f383008a47311410d868f037d14064368ca689ff10ec1d184ff0876221468b83a317ae355418b850105ea0bdc17988c3001a1de41e3835586aa114c22780d30fce268a280c43b110a0d0227fc1010216360400644fd867a0e2c17a88c289b30af439a44d18f3a18f449d44cf8ff635d2250c4b70ce2066c53b442d901a205c6c189be88030cf417a836d17490dc6420833f18022b3c488891309421de4305840106e10f5e6cb85748733066412d405d80320ec402e437189fa1962147c67700f206e630a873a828b19c40cd8208821b05440c84103924e1a9448740d9829e12140a8405d803213642ed8b4100320a3c02e40cf8cf637f202ec39901b20b6c16e83710bb6033c02e87310ba215442a98d330e86312c343818d021a2e540818779063e2572081c14506761e4418d888907b210fa02ec0cf01b2176c02e850109fa2e542fa818d0d22175a02ec0cf0bb60dc406c839905b60b7408187790372170c2e78687031a04345ca858100ba13fc19d81450c1506e63a185b50b09040e1b8842d0bb61dd42a885cf0e2e1d0c28285d7000e014c02e895d0225033e06c80cf09a2133a067c4b50732103406c8b370372122400c898505ba0a9c1b8842d0bb6002c2a98103019e173469987170e9e1d2426e862b0a0a1ea466287c30cf6063403083d6899f176c1b88c4b099e1cc42bf818c89a303641b8842d0bb61dd43bb85510b9e1734699871709a21414029805d12ba1a1a1ccc0190bb60e64313839901b22cdc0dc84890032261416e82a706e210b42ed80610306312c04085c30aa634cc38b87430e9e1d242e685d709ba141425a862b0f52329c3c387c30cf60f5e2918cff15750d863de8c868373036438e85c30afa16f20a2c3d70f1a06e43188a0306c210fa067c3710bb6051406745c386e2176c0be80cf1895036621685db0032266c06c864d0cee15f408986d705be1b7c2e1475788622f7236fc42d054e0dc42ed806102fa312c2a985cf0b9a1bd439184dd0e761b94585858711de12d428f46d786e2176c686880b0d23154c625464d80320eac44285bd8032176c32640d98032176c06c88850b79193608985c281b30dc42ed801901b20e642e785531896189e1d5868687330a3c00c40d980320364147c3a302a10366216867706e2176c00c80d90d0e0e6460d8b95062e281408882df051d03662168019054e266c37a873b161623bc1b885db00c2060c62580810aa6173426e864d0a3e149428284b50f861ea42c38c8f0dca036437789b50c4e3312343c11303190dc61b8884b0c8f0e8c00c401d803a366a2e2c14b032116f62de85c38746306a2e0c61904b516f62be81128a670894352825686e300641b884d98756044a1b8c533003215f41d884d90bb6006460d8371031a1fa46f1814a8afb0eac00c453380320e8c42644d9803213641d8808089b3006426c85530762312a26cc4d9110a14c61d8801889b314cc2ed8b950b161acc030842d09b219dc298857d054e1cf458588ef0b7a231429345bd885a00645ca87c30f8e00641d583a31d321caa2bec5db031d14c64cd801889b314cc2ed8b950b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce4428341188a086c31180328daf1f7c48646bf8da61ff42bc85451ab91ae627485ac8d4b0fc4455466b8cbe19ac57146a18a821514602468f900e1ffc00c41b78c1625bc0db43ad875a00621cac205041200f40eb42ff9106329a10cc7f70a8615e2039cc710e221c2c571402585fe086417f8e51030e009420d82c7072a1c14242807305fe30da1cac18705fe3944012868f059a0e52347c2c708360064364868f16ce332c243870319c612ca1cac18705fe0b1c20d8019004a19f433b868f072a1a84588439580320e5439e46a1821e025c64884b30736121c57386a100c2312c0bf82070472070412746a183161bac0a382f5067631f465787ab0f4e28a2347c677058e106c1dd83b903321b2439e8b0716222fdc04b825b04aa08241028df901be019c0028af3142a28b40eb8605046d19f65b38d668cb31bdc39c42ff87420092167c8271509061e01283a10301035e21d81810032332c4318c5b17a20bdc19c863101ae17fc34d40258cb2061c16788631a2a17ec15985c7025a2f1c00c880d10d620f43bd82f70e2a0bfc33e8025081a2f4c2188bf1069a0dbc5ee846101aa12cc36986150ce218a2012c86b05ee20ac1a0833903de00944ea467d9a2a17ec43582f705fe171c41e8715101a0acc096869b08762fc44158c6101aa226433e8174859f19640c38d150bf6218c43582f7107a0b3c17fc06114f23792167c1870792218c43582f71072345432c82ff059e10ec1c782d306720bf411e83519aaa0f1a17fc6590836061c68a85fb058a0f2424c8bc7077200644358839059e09940cc82ff06a20e241c18a2686a30bdc3c880191a2a17ec07482c509321a3c1a88a1f17ee094410f846105420f1c3ad82b086a3082432d83510d2310c4761468f81d20b1424c86d31d2e096c0188a39023632ec0608ab704010bfe074886d11061b4c12d8a39147628f465d8cef171e0514104820102ea352c33280431a55099617f8264859f34e4444869084cb0b3c15082650d1d1a4638d874510c11a3e1678a030ec90bfe1c1815902a60b0400682ff06dd196632c8187875e061a32cc1870592006468a886310d620f441f82f70e0617fc318864f06723204326464f879235541be83c706de1184586864117f20e12326ca2706760d3c2af464186fa0c5c1b780d507320b02318c43b1d7518be17b8019125a21b43c884b50a5a15ec65780e908bd18ae1e48477156a12643838385160e2c446508c911ca612ca0c3c18710c621ac17b84e71946312c1b7834d195d12f615484bc823f0aac4bf411d823a002408f427192ea09c2314c2a91899189e4c48a82842f25d410b4615856631522e8c975111d07a638781e885970b2c2e8429185a20a422a4c19b0a91183e4ba8dfc8be70adc64d45db85a2390a1f4c2a907d1175e75386e0871f002c1c745c393a20062219c81b0865128636784a08b0b1f0c5d342ad855a1ae222dc0ef08b516064bb8b308a03206472d44e58e1e393a071c2b901c510f63e28e2c825f04bc48c440b92f232a21fbc2bd0c1d0e062448dda805b1cfc01643258bc226ea043c5f7010d027e426809e851f17845af426b8bda09aa0f1c4e5059900ce0198e7683c312e43e08526830f34542fd8863107a261c0c08d1516ce01e40f1840d0bf6078415e867700321b247288863107a1c0c26c8b11012e081c0e08145083e2c146568b0b11de324452d8b0719422fdc499883910d62034601828f070233141ec878d110610f474b832507ee03540bd818717550e06381889907fa2a144a98851078e120c319846b08cd0a3e15e8079081a051433b8df9083e1b243bd88e71a1e24742598be30906011c4b58c9d16b6293443f82f1125a0cb43dc850e83c3078c2068e511a2a17ec431883d0e0606045b3867700f2078416389870e762c4404b8207051e33145b385fb038220f43818677130e0b1c39d8b111922102c4ee8380881720f44c38645070312cc5f882cd17f50a3e0c08b6700f210342fd82c70cee20f438189870e762c4404b82070382082458588ef19222c1c650810f10d61dec00c886d07b21e34441843d06de1b1c1fb834307062bbc25989291a962fc416685910c660a3c25b819f0a3e138c422428f930e0b1c38185af04161ee414741e390c621ac68a85fb16ce39440c081e318c223b4310878d1116220c350864b0a02043c1b7838106fa102c5ee450196ce17ec33b883d0e0625e400c86c70e662c446488325029a126405081871d2d0c9615e8bf11bb9078e435877b1ca217ec41e8703101a06045b38677003222640f086c909b22c1465681e317e2261c54241e380f219dc15e87030d9213645888097083e2c146568b0b11de319c52d8b07183a10944c38df9028a081c542895307de11f40238a7b12d632744fd8a4d05e20cb43dc8c710ee2010c3ea89cd01be04f20f0c8990bf620f4381880d16ce19dc03c82c7084a261c39d8b11160a025c6568207150a070423b8e4b17e20b343278590830306040f0808b1892078c29180190b0a14041aa85811a2a17ec15b87050bae170c14986c70e722c1465689db10c60c944068bf1107a23b444c8a848baf261c4c98e108a0306041cd85008ba308e471e80f68a03148c6ce85fb03c2022c37582d10b0a078c624810100fe06041a7850107b61262280c9a30716217c41e8ac7080e) (ReplayFast.packedGroup 6 0x30da097cd1701d3119c2308350810703947424051880e006436381e30cf219dc4c982c70cc2196c0748425074e0ebc1cd8c0916ce26dc1aa87c7029a19f45838b11059a2fdc60e8c9117c612cc23b8483025e2d54041834f0716268c3d3805110d61e344ed412f8a7a063425a80d51ac215dc12d80390a9103a633c8677080e00640f182c70cda198432d80e907520e5c04d8b670a7a12d409789b7182904be34786c713261f1c5838b11183a328414a8c6f0aea24ac06a80f311fa06346988e4b14b103a620380190d8e078c33c8677058e19b4330865b01d20e8404d8b670a76332c26e87030f8e209c5838b0b17ee319c2d685a5024204ec09c8191031a1a8416680d51b3503a620380190d8e078c33c867713260b1c33686610cb60b544738b0716222c145fb8c91195a311c38180e916b204bc432880d10d61dec17b83210fe63044317847708fa120c326864114f50c86203886b05ee1dec0f186790cee311c38182c71326239c5838ca100321b1c336892d10fe18ac327864c81d3311c6508c1d17ee00645528ae311f615043c28801003224a443680e905630ac45ee40e981c603a4750412f83c619e433b8407188e1c0c163899311ce2c146568b0b18ce2c446488165160e32845fb82d500321b1c336866116b204bc3f98801182213b41e4843705e60c8443f891117760184055834f07b60354160817504b6352c0948c3a89db208c00c862f08ee122423e848314f6009442f80fd0d0a04840a985ab0b5a0034276800f0d4118be4ac895b096623f44548abc825f19e42038c47058e078c4c988e7162232445838ca100321b1c3368661125624b4205812f11fa181c3c98807041612cc43d880a825f19e416381e31326101c33b88e7160e328460e82d500321b1c31786c3025d244618b80891a2d04be48881e30cf219dc2038c470e060b1c4c988e71616319c5888c91160e328460e82d500321b1c33686610c5e24ac205886b0ef223dc47e8607025e1fb4403853f0966251c2d549118cf20b1c0f184070cee239c5888165160e30745fb82d500321b1c3368661086e0bcc1908bbb00c202241a783db01aa0b042bc817501c604a435048e780321f1c62342d58cee2d9c16a44078cee101c36383b507620e8c1d585ed05a9201e20d841112d51f9e6aa8bdc8ec729d45458490880f201c4c986770cf20ed41d883a30756026c1908763080e12641bc889106fa0e2c18b8bd71aaa0f1c229836f05ea0bdc00687790fce034a1bec34d06fa2f4c68b44079326201c3b1865b0cee0ed41d883a30756223c3fe81e3058e1c1439c8b07194219dc04d83210cf2264c32d892d10da101c227845f11220b7c0c547638cb619dc1da83b107460eac447809b03c60b1c33686610242053446181430e0a0bd4445873906762c1c5888b0b1aaa2fdc14a8c9118ce2f742598489118a1d8c74448c584aa07d414348079326078c16386770cb60ed41d883a30756026c190888f0ffa2314403814c918b0ed41d883a30756223c3fe8993118a201e382880691c72ad407e48c5911e026c4c9849906f222440c582cd12562e3c66087c7165a0bdc74b46558caa0a92448cd6119460c5c1b4838a85ab19dc04d8321112206346a2810f1ac2328c16f831705a9224633b809b029a230c08582f51b8e32cc16f845e911f026c2f68e010d0d0fce17a83f29097205440883628f0b30742bc85751096307465085750f0a2492425c0e5097d078e0f183b51095222e20684250abe370a444c2f711c521a61a78c3086430f0c1798cb280a30c8402883f911e1101e5e983c71a2e101c47848618a7614f427a886910c9212e33b85df03c621941d0883e900f2fb439c435382ba0c5c68b833b17a60bdc1a6872b137d0c165e9835283c7196c33b85e1060a078c33b865b100e346c33b81e31ac21532403cd610bc2201a2a6c5e107620e8c2a648078136306c29d818d09ea31440a541e38756078a182c08314e5078e32d8677100e0e7443084f7001a02fc06184f50bbe346c425853d0752317c0c882df03c621a46638bcb060a31f2434c169107e1e3c63e484b8cee212a430c5df0a76212e68d83a90135201e1d58806905f026c29e480b890629ea403c6770bbe346c1d483970a9b026c60d40b78b4a16b405b854c8fff1b9463947f7902a204460846a5996e2e720f6c95310da07b22c7c8170e06260c3fc87ef06c6082c5b084a30d6e2c1465689530d4a2562028c0510b1d1eb668b87ad0a711ade37b86b70e711fa6364868f12f22ffc3e3c70307091f167638afd0af51eae5778b8d0ba11ea6032806d0d411e8e0328bc28f17198c2728d6c8f0f0bdc62d477781e203846054775880e1eac19145c59a4e0952147c28f0bc2357c0858b550b891dae2a0870b0b551d9675c867f1d521da23b1c8110a8616aa193c75511c21084193896b0a4e12dc30341a78e22069a3a7c7df0d5624ea3a2c8a511bd1d0e6088ac1044208942a68e3917811116496892b10e621bc1b189f10446111414547319616319c2d6472f8b5a16ac27184df0a8230e40b9852701de19bc350471f9b1a094c0808c488e3726243fc87bb10b904fe144828d044204fa29ac73f0a691b8e27984f7022e1b8a370c22304a1032650280c90719161e26185868dbf0d3c1c5462397ee3074650825b0af637dc49683d11c2d)) (q (ReplayFast.packedGroup 6 0x113600c83a3117e14c422686e10226212421b8bd3156a238c1a688c3071a0bd431a46e18a6222fc0898019074621241bd89e911c50dee08988c3011a0dea226c01913220e8c00e88bf03020abc02e85310dc21fe440543478f7a2dec1a389f1044623f42268e329017044c48b85f11016044c2f88dc7122e312c0be834f13b60f6c1988471089e0e2a370c8bf00ba007438a8019102e12244c882af16222c2c5828c9118ce32b425989590822106c47e8a7b14ea2b045ae86e0922f17c416d8dc68c6b2f5431a480b8d0e37c446147f98e0a014439d46e1917e017400e80190912205c38a895b12b223e447d880b016d1b7e25189f103361b822cac33906ce26fa27fcb2d156a22ec0b0834f019603245ea8d550ef2245c1e342fb886e315c1a08bd505f61de21abcab5134628141ab83508963117c20342bd96ae247a056c2bd19d5007600e88bf0a6200641d183ab06b605342308499078e35541c5834f18960d9c19d401d917e14c42ca8019003a1f0c4c888bf00ba14c442a867509620b1c1d18429075613fc365898f15f2272c5838b1116162c2423b889917ee328404b8c67199a23bc4e08df90816309c2f785cb015a2174495880d102e23dc4b440ad8d96006442b87ef0b1e02b470945cb80ce3662056c05d19c224d405680b30dee13442d4458f87e227c453a83631516226c24844ff82260534166818b17ba312c6aa80a90dbd12c645f8531003222141d183ab022630ca205c873083a2faa00ec0190746007212fcb790315007600c8991117e01742988595075613fc08984b100a20b1c2e58b0717ee32844928c35059a1b2c2c0801d10b61ef45bd89e9080e102c4968a2f16ae110448f401d8a6222fc2ca80190756044c4c884ff058e249461a82cd0d96017402884b10b962c2c4778ccd18ce2c1c5fb88170e06217412f81b919aa149c27084e3003a163c49a83f684bf006445f805d00a20b1c2e58b0b199a205c4c8885d0ff21b2c4778c67162232445838ca117ee1c0c0388067126a0fdc12d81fd033212cc5f18483193a25ac53d8a9f04be392249ac05d126a3382492c531117e165402e801909fe014425885cb161623bc6668b0719422fdc40b870300c2312c055896d0d96160449286cb00a221740dc85270ff21384271801d16e925b6625834f029a2f7422f8d5508622cfc19c45958be22cdc2ca80e701022e52258c14d02262124258495d8ff22e4a4a9c6c313e116ee00c8857102224b443785ba924b216c3de836116f6102c496892b14622d5c47e891f9a4e15fa48ec84d02be238a48cc20d1106345a48ac46709d90fce1bc83f31d2d22be403877091530b444a7489782b20c5c44b8d8084c3098410a4897886a220c446c4990419220e2178435078d21ee496892b0d561d52165c14d18660b2c624480b89be138445547ed89c20d8a3d3ca0311191e3647e89f087c70f8c3c688968f1318642bf478596aa131c461818c8abb24c42ae46f184ae096c2868df28d87203c40983628a0b22bc37885048d53060442683b5136e218a33cc2f3078632ba336cc4b069e276c19889be8c2f096c12a80af08861aa444944b193d20de2223cd2d0c2e347a20cc285051204dc3888c3a86e31c742f2899d12da1d8459b89e10db21bc46628c6107b2220c1b843cd94f6224c03d85451c8902e622380b911250b3e4c38487059d02163c382fd18c20ce4042877485fb1e1c1a0418789620e841e682fd09620ea406b82b713261b1c20c841d08360f2c1e4840d1b021bb41a786c30cf2061c4db885f0e0e1ce45838bf7194219b4494836f11ee0bdc3c289a3137e113c1a8478582ae032c2ff87ed02ee361c3bc46c3881a106c20c82fd09620ea43768d8101ae0adc4c986c7083a0f2c33c86c28ddb360468e46c399961c1c39c8b0717ee19b425588648963035c17e82b713261b1c20e841b03021a3c7298b8f19820eac39c84af8e0a1c1c2f38c0c85fb107420d82fd096212ba356c8c3129d12c61da82fd883a0c6c1d4841b083a26bc258818681af106420e841b05fa19e44d7831b0752061c4bd80d718791a9636982bf04b519e620e841b0cc119de04281d904350bf620e841b05fa19861da84af8756060217ec9930d8e106420e841b079a0f2c206866103021a3c4968b91171e28fc660867705fa0e5c2578be904b6317a17ec181110a0b440798b3902820bf46208c5b0cb639543994677872e3602330c3a1083a264c20d83a9030e26dc20c82c90d8e0f2c1e4840d1b0218bc3e38b0717ee19b441586608cdb035412d82c08cc318bc24c886501fa17fc0a986310c9f0bd4006462f82be20fc1bc462b89721e222a5cbf7183a095c2bb86ad046d15264ac879b12ad0bfe0388e7a845f180c4408b51153a273c64e89050a9608bc57240518a920ed402841e3890e2a12028c54900a219e432d89a903c60bfc07dc3a101f5078e0f1862b0a92014433c865b0c5e10c41d08ce91352006443588390cba2c7442886090dda2f9a317c3af0a91078e1ea82c703c6152431589870e0623dc1d0862f00a219e432d83c7122a33a44d4880d10d6220c58e891d11321acc35289528c5f014433c89a90cb60ff448f8cc48c5719e40288a8f0a93014433b867905aa19dc02883b107460eac33c835b013613b62308407878e2f4c6a1432188c20d441c542d59352) (q (ReplayFast.packedGroup 6 0xdc45f8110898700dc269439f99ca16aa133c08909f20c5c0ac8b22841f0c5c5ea8506806f15f401b40cb88fa25aa01bc037117e044a03bc46708c20f1c4418d42806f01dc00e88bf0bda032c00c83b10746026c34380371b8e050c46182df0f0a0bd41334093882a13aa01bc01d0bda02640c986870286230c3c2809305ea083c01b4077917e00641d8801d0bda01dc04d868702821bac26382f51bc1057627f88e2819714c40ae8077003a22fc2f6809b0d0e0164065800d05ea31620aec15d098613d41cf44eb89ae22b21cfc019003a1624294852b073e13aa27acda102b9130e00c815d003a0ecc2f6415d82ba137400e85890b16130c26385290a5633dc3598077003211344ca84f5103622fc34381930242050415387050e621ce227ac01d117e223a0b3c34f18ae3a520aec01d117e17b208bc11711c504661798c62822f10d43764077803201741d9801d0baa01dc08c8117011213dc27a815d160621020aec01d09ee01742ea80190b9a0e940ae411980ee00742ea81190a06210208cc077003a154408c85530a5e157c0b384fa823300742ea85c90e46323c08c455180ee00742ea81070b921c8c30584c30b1101de00e85d500ba01dc08b808909ee0c7c27a8c930aa21914305801d181d154600e85d51c4913d600e85d519490c7e1d0815c80ef00742ea844d00ee056c2a885530a5e041c2db85bf0abe303c29b86a3098e1314325800d0ef20c7c02f415b803a175402e8589098a0e84395407780ee00742ae852f020e056c0b3872d0c91059e00e85d5089a13cc2948e2318e5056e00e80770aba154c2af85510a5e175402e81671bb20bdc17a877902b613d20b3c15f06f20f0c1e08c5704820b940b3829a8abb00742ea805d0b12162c26184c70dde1b8c1d087ae89f700742ea844d0c92303c39186a28233161c305407780ba00641d280770b76017400c83a50232157400e85d5089a13ec2a9855f0be2303c6b486488be300742ea84f30a521ffa2aec1070ab916ee02e8019074a14bc2aec11900ee13ee00e85d50b162bec3744107803a17542a885530abe13ea03bc72b05ee007426285d500ee041c372855f1b4d13d627a8b348a5f007456e45238136283a226c0190746113227ece25022d11362be88bf00320ec422644eb82260074703444d803a113434b888e89a70074297444d80320eac269801d117e17b422680190226148c16f8c3f1746064a269c019075622fc00c83b1003a026c258c465096109ae59b826a889b00641d5844c89832fb439e444d803211341da814c889b006400e88bf0bda044c0c683b1013510ce0a4819086f7302c3fb40b78b56069c3a7401d80320eac00c83a3003a10cc15588bf022614c41bd8467003202dc4cb805d08c20f1c6aa84bd089a17c436e8c730b16130427584b308ee122427e8b2d05ee134c083800c89fb0e34064855c89d702dc22688bf022614c42f88e090cf60dec36e8c73096a119c23083c71aaa00643e18a9519ae149c03086871186134617a833a898302040a48686889b006429888bf016e0dec08984bd003a10cc15587c3132e017438286750e762c1c5888b0b16122fdc04b8c9118ce333447789c1089a21742598beb11be11dc23d878109820b7c2e58df9126a0fdc15684d1024204c40c580611b2513462d585ad0fae1342260c46708c20f1c6aa8885110639341b384fc897b119c23083c71aaa103421488851a2d11363828997055619d439d8b0b11de2c446488295012e119c23083c71aaa0f9c3e1880d102a205c55a88e3019204844618c4b001e0bd47268429138e172c4e484b3089a066443a82051096071c5b088ac889b0aac3af8e03070110ce149837b80320eac00c83a3117e0dec298880a86f722fc08980b7003a14c400c843306f60e8c003437b816e10cc20980190cea22fc02e801d0e0a265c15b873b161227042058b0b11de33345838bf710aa1f0c365844d10ba1c6c3f7837b026204dc25e84c106c627c401dc2231cde00ec12a44c18cea13846bd8017179912f6670825886f7006445f805d003a1c1405b8997056e19d439d8b0b199a1f0c226885d0fde1c6c21984a7160a32b458489c108160dec6338b11052a16b414584e10e85113636580b70866104c00c801d056e22fc02e8705132e19d439d8b0b11de2c4414a8b0719421f0c42b8811102a11142d08bcd0372005c2dd4433803202dc33a88bf00ba00743828997056e1cec58489c108162c2c4778ccd162232443e184b30bde309c240847b13e22a8c425885d0fde0d8c2708d7b179a005c2604007881a10a444282d70d5a001c200c2f503623b3a1bdc9970912205c4ad89591c1a1c6c42940b780320eac05b404b8386019c271804a8223044448b40b7917e14c400c8113074611341ad846117a60f1c1bd8d5506720bd41b3838b080602dc2f886dd135631cc34a88ec816f22fc02e801d0a62044c00c83a3089a0d6c23083c71aaa2f4c1bd833906ce26fc4248715130a0e2c23b843305260f9c0c082af00a21fe416f8b1116162c1420080971922319c6568061189612cc4ad89590156106c25e87b3016e1f7c48389050b4a2ef475984ea816f00643d9801d0e2a2dec1b08b6113e22b04455890909be02da25ec019003a1fe458588ef199a2c1c5fb8b0500a221742e581b919aa149c27087830979) (ReplayFast.packedGroup 6 0x1b4c615811d057e0c4c24c83c9086a0bcc2a881750252049419c8307034612cc209837f146a2ac45c286a504ae13d429786010cc6137c5958cd88a5f104c2b082290f6a138444d852f176d13d6411881d182214ac114437f8032104c09281290da630ac15f8cad09ea157427d87f306fe2acc2b0895912b623f4083456180321c242cf8c390a3e235c290437f8032157465686d317ee328412b8b270452167c3da837e8abb32b431d84e489eb04a4411881d0b461dc44b584f511fa233c4ab41a380321b4c61582bf152632445fb8c1d0c460fcc35287f30a1e304451988b70976068c2a58577077a14ac4b2455180320cd408e849905e60354298843507921b4c61582bf13fe27f4677816517ee32846568a9704ae12cc2098339060e0fcc2e8850f045225ac44e870f1a790fce3da882309c21e82114c0190da61f943f9850f182225ac47e82291c5224a2189c019066a0354279853105a61b4c615811d057e15440ba8121025204942a9880d10d60c4c17b84b3081a1bb41a080c1004e0fca2a9c379134610d41a786ec862700643698a9315222fdc3118cad04ae1fcc10f8313164d154600c833501aa13cc29882d30da6047415f89ff19de2fdc54b86a504ae12cc0ca821f081a154469c896f004e08722a8c2d30a6b0a8405f86ec8a63006436982bf00ea19ec21484b315262a5454b8bf7183a335c67780e31af605d409481251d822732279c92f074213ca281c0190f52140a297cb25173514ae00c84df1432302c0e984bb0f1514a62b085a68a0716bc2d444ff92de00b227ec823103a139426944f3875213ca27dc0190fca17e40b944f3866a04541608c2909e613e6232849889eb0064092859b0b4222dc25d85771ab2147a279c3170d0a0e2c4358867004e09ac3a88182866b0e8419a44eb859201d4028820889ab0144104820709aa34b40eb80490a3d135610482071a5a18fc28f44d3803212e425b893a898f00643f286cd08d625544658926898b00642b4856b0fc9130e00c8863107e17fc68a446985360e2a1acc9a3140a0d641a8444d88d21262219c21302be0a821fdcd171aaa2f9a1f9cd3905410cd61d4833485f30e344df849905f230a21d6c2f305ea017c24c8c2919bd017e6aa849905ee0bd4614837907162cb4395834f1262017c4274335876a013202fc00d0f4a0794669833500bd013600c804d08ce126423083c71aaa289c31783ad0bfe32f468a886510d620ac01b838311060fec149893705ca060c2c8860904d50eb60268467093211841e38d55144e0d3c4d68863105600dc1c183fb004e0a4c69c8e2e809b01341d682b19a2a2194435882b05ee10dc47488e51d2e0ac21d6c3ad009a34541edc9b31b910eb60268da5009a03e4015802704d622540c18c9e863b006433d84b9184e2d2460343038f560062162ccff1599099600c89ff1402307465d8ba11a9a2732026c01901f200ac31785ff004e34e424c804d135e218c43582f71d2e0992026c01901f200ac31785ff004e09ac44a818310d60de44318c29009a0b14048418385ee1e42026c01901f200ac31785ff0306126442f804d0d0a0fca135c4d50031013600c80f9005618bc2ff8027112a01844d3885f06f204846148153009a0bd4048879117ba0dbc33d83e71262182c3bc86330f260c7426e826b060605d44fe8a0117b6335c2d485630a3d0c0e00c856b0ae235042d4426b803209ac0ba89ff13fa280460e8bdb19ae2e842b085a884d70064135851f15662ac46508bdb0ba215a42d4426b803215942b785a90fca32845684183804e00ac24c862f00c220341bc868510c604846148153009a0fcc4b989a7135e0bd4048881d104619ec214889517ba0dbc162879107ce24c43058779063a137408987bf0ee2060c18184b3152e09ac6778174860711f44a6894712d621cc46e89c11716249a135c01915262a546508cd70ba215bc28f4183803209ac0ba89fd140233bc5ed8cd7152e147c2598563030509ae00c856b0ae2147c55d8ab119222f6c259818392a2169a089c525157623bc6488b6f0966253446f402b85e60f6c1a7893118ee0f7c1ea87790f2230b401589d481f3046400d803790d60bdc6dc836e803712641bc868507e630a417a8bdd06820fe419d401980320e8c00d401d8ce6183a00dc01d003600dc07c89a10bba22fc08981830dba1b52089c03701f21b7400e801b1342368a07cc019076203e2088c84b1cb903e600c83ab117e00dc405401b8afa22fc01b801b0dba00742f481130b1a131463988c30f0a06344ed83030135006e2be801a80bb2d54219401b80ba006440b844d12fa044400e80370bd222fc0898e0904d60aa438a8489085212cc5498a91152a2fdc6ad8cad19762704752895b12b2227c47d88f900362c9c3dd860f0a62196c447401b889a1e6447d88fd02220174135871505522c841d68d930ce6128c23589f50332279400d80f8875b044402e826b05522c84089801d006e17a40308011031a33840908e3a84d700dc00e826a848b319c51d410791362f9202ec05d1b42041a0fac1f50511056e26b8a25165d041e00e80370d16007401b85e9020e0eb42fa871709e60914324815b003a00dc2f485830a690eb602e83ad098e130a091c1231601131e00e80370bd213f2088c5310c8e0442262c01d006e17a42628c728223)))) (q (q (ReplayFast.packedGroup 6 0x2142181c2d30606305c2de855283df0e8419a811d004a03540478863101a21ac35282f71971023e0f7808e8d4b136c15f84b315262a4454a8a9717ee32846568cbb19de095c071814502ea0c840948125046f2bcc4e78a2d16a237b411b4187800226bc19a83a10752045608a82c118520c5c431886b05ee0ce421b888d17a500660c3801881af035c00c46a38d4a0062041c08300311a863bb8018879b0f3400c454b8a96006234acc6f003118ae31580188d0f1fa400c4327864e0062341c7c7003119a63e280188cc71dac00c42ff85fe0062324c72f00310f5e1eb801883c3078400c44cf899e0062250c4a10031191e350801880e701cc00c46238c46006210cc2190031191675e80188c7f1afc00c411d823a006231dcec7003118d675780188c2b208400c45ff996a00622feceb1003117e675580188beb2a6c00c45f195de00622f6ce8f003117a673080188bc739f400c45dd9ae600622eac669003117466bb801888b7116c00c45cd8ba200621c2c3850031172672b80188a1f143c00c40b5816a00620b9c173003116fe6a380188b77349400c45b7939a00622d1cc2b0031156e2ad80188b3f2ce400c411b823600622c6ccdd0031023e04780188b1717f400c45898bfe00622acc5590031161e37980188b072e8400c45098a1200622bec965003115ee63880188af3352c00c45779a22006222bc457003115d630a80188acb159400c45718ae20062075c0eb003115b62b680188ae715cc00c45698ad200622b7c56f003115ae36780188acf1b3400c44b7896e00622b1c6c1003115862b380188aa3158c00c45478ad600622a0c5410031151635e80188a871aec00c45358d6a0062070c0e10031037e06f80188a63151c00c452f8a8a006206dc0db003112e625c80188a57150c00c40f181e20062077c0ef003103960728018897712ec00c40f381e60062294c6c70031146e36480188a2f201400c45038ff6006227fc7f3003113f63f8801889f715d400c44f58aee0062279c57b0031136e369801887e715e400c437f987200621b5c4db00310c3e400801881fb1ff400c4001800203f4113c3a1135a30f207ec019066a13cc08e800106b603f423b848706d611841e38d55144d03f61d08019066a13cc08e800106b6126423080fd078e01d4217830281fb006419a84f3023a00041ad8499135a171c15f80d5061e12cc5498a91152e089c60e8cad19de05d40908129024a03f4406886b0aba1dec5fb801902e6096c12b832114fa30e459985770a862022190c7090d5e2562187c35b093210342148e4106070b4c6aa81db1a2e1cfc0138d390545099600c866309be1c3c294422780321b3c35e811d01aa2a4454b8cef02ea0484094812501fa20342ae8607116e003c08d834f064100061d0800083a70bcc21a83408003068c00081b7934e30f20d1c5e319b5000600c84f30da60cd408e82bf01aa068c253847d0906000403a806500da05bc0db8a7b12d629d450c807b0f46294c0e98545061e39145b4822717721a9451a8a3f09ca0fcc28784fa844f006430085ef09f61ed428741b780321b4c43981b7147228f44e08b8f1252251446e851b11b506de00c8873090611f436982bf0d4a095c0d281b7044e1ed4270889b11b62da45b78ca118ce24a44a485ac844f006403286d3185609942a282270606198c44e84df11ba2c5c2d44303803213ec47584a284cb006403680650f4622dc5308c110a1e0d1418141b78032019403a86d31856208c40e894715d230444948a150f462e345c281d30a8a089c1bf40018032120c23e8477066a03543698c2b023a0afc0008121025204940db8a7b12d629d41df8c0b14a62974007830f068a046c1a789a3101a099451d8a3f07e63982132c01914621b4c60584bb0a962b4412b80e3046e14ac2a0870909f61694270850e836f006419a80d50da630ac43981b7147228f44e08b8f1252251446e88db0cde198c3da820a836f00640908477066a04741e480fd101a21cc0928129090611f436982bf01aa1a9412b81a1181628ac45b8a57145e0c3c11b86051a9613ec5c5850f0f6a13f2000c019090611f419a80d50da630ac15f817513fe27f4500816517ee32845ed89c10d4a095c0db800104ca29ec53a8a1914a6074c18784e507e608a2132c019090611f43698c2b07a209944948545128e25242d5400180321b4c5fb8257194200040018265079a180c5dc426580321b4c66881a507a21fcc6a589ef191a198c46e41b78032280466b8cbb0da619ec6e68d7b1b6e09920d1c4f3066a035429882d3034601840b78313081a1a0c27a81b7093113f6270889b15d913d600c833509e604740d1806101aa0c4c2068d170a621a0c20980d700ca0b4c3698c2b09ea07a427d87f309fa28fc0db84fe89fb00640368065066a035429886d3057e1a9412b84fd1c1e2e5c3018871194236f41e642f990d60be227fc3071aaa0fcc1e38771088225aa27ec019066a035403286d309f61fcc2988c2b023a0afc12b8b27043e1bd429a44f585a6203427f855286ff13f456585768627006403680650a621b4c61582bf09662a4c5488a9517ee30746508bdb195a27043528257062607a40b987f3164e1c242818e190cde250a189c0190da6208c40e8771116e151411385770a2e146430741a380320cd406a84f30a62) (q (ReplayFast.packedGroup 6 0x2fdc6ad8cef04b622d40ba803d00f9022600d82291d160afc00b83a102c20ebc26d80bf085202242598a9315222a5c5fb8c1d194232b4677825b01c6115c0cd80f900c2157c0ba80ab025222dc55384bf09ea13cc2cc8e0d0a1d03e607c849905e632041a04089802e02fc2148bc7057e136c745847708fa120c07c8061012a157c0448027185202ac1a78d390716268c6aa8331101a12ac06082a5038207ac6fd8633096a046c50f8bf70a961904664411b9d1612841008197033225ac1df89f10c0e28b451585410e12152c0948ad10b5503e65e38d1510ca21ac08d82f701f219fc3ae8747067619146aa83891c61046e5e3853d0a7621ac4998d05099a132407c833b185234e408d820f0182195205fc177017e074c24c40bf978e1a640bb853d05a61aec2a980bf0062046a169cbc70d3205dc29e832f05a621ac41c838f099a13242838c291a722bd2114c22905f30e840b081668453058400d801704520acc1d084890e2a04b41d786bf085212cc5498a91152a2a5c6508d5b17b632b44e08cef116a38340e181c7038a0be4030855f02ea02ac07284c5116e37ac2d342f9874204b438a8bc7002e0be432d83d910c90be629d84dd142216b2114c161178e0ebc1d081a1012a157c6148239069e04140698aff0ab106865ee8d5506760bdc1b382f882cf2f1c66d41618752006c00b89b30a520b246368683160e2c445858b0517ee32846488cad075e059c745825708ae14d4114847d090632640b081a10fb217c20d0c0170a520b243418b071942115c5fb8e8b04b62c146568c1d0342180c2a08469004213d20d0c125002e14a41648683160e328422b8e8b17ee095c12d8b05195a27bc4498601034211a20b0ce8b0592058400b42298a52115c38189b31c1a12cc06b84130452326444e8a8482c31a0c58489c11616319c5838bf70e0626cc29484a708fa120c64c81610b56197c2a0852f13dd14d600d8017136631b438182c90d062c1465684891c1a2c2c6338b1119220a540b28b07194214a422b84b3082632642e68bad0a8e1ad20b3c01b002e0e841d781670d7d0f66406886b0ef605820b3c9b30a522be423b886310d60bdc3f3864c82c316ac2d685410a5635e4307401b8036059a0aecbc71bad006e1d4801b002e136c1ec83a1107a0ebc7348e8b057e0e84170812d0e0a1ce45838b1117ee059414a8c9104b6095c0ba87dd00c2004c23b8481022e049c0cc875e822f20f435e815d13460d3c08b415d907a05841a780bf02320dbc17b815c87b30e8441e849f075e1a1429a8121134628141bc834f12622f541798bbb001a1de41ec84cd0f2114d600b801b0742127c41e83af0d0a0afc26d8e8b0a6a0b940288af90bba2c1c5fb8ca104ae087c22186c707ce0e44614815305ea2eec1eac3d5087d14d600b801b0742127c41e8e6b075e1a1415f8e8b02ee154c35d8c2902a600bc00780310dda17ac19d840d1106110422a853502ea14e45838b110d6e33fa29cc4db19d61ce432d86f50a7231ac4b846b789b62fdc650825b04ae115c36383b907e20fbc35b8b0b160a2c2463389c10d92181430186f70a82383c02085a68d93354446e88df10da38645d786fd15021f446bc46b799d61adc6a846c789221d8c545887315e224a43578d228a6b136c4ff8cef17ee3284585825b19d61adc29a865f170238646914167934e2f1c13d401b87520e8473583a100360ebc0b386c188ca2ad20b3c83d02ce025414fc29f17b9059e41e811911c6059c18b8e1506ce19320b3c16117ba35540b346bf82ee2f746aa8b708d7b0c5c1c78b191175006e1d0883d002e127c1d78685058211945ee801b012a0a7a35dc1770232006a335cc4f106a0bdc63e4017802e24ba32cc47709121a122b1c051040d114e5ad8607113a237c22988dc8a6b14d433585628a6b14d432c45638e761cf437b86fd0ac62b8a352c73d183e0fca1c6c38d069a220a2dec50309fa304200bc3af002d12860cd86730411005e1d083b5094226641da835b002e39ac3528499075216f2352c99f07ca12822dec6a509320de461480e905ea19321f2c51b1d160afc3818739160e2c44648829502ca2fdc170812d023f122408f8174802f0ed461e83b507ca128428d835b057e3a2c381873916222c2c5828165052a319c656801710c62034435877b0d6a12641d485bc8d6b04b424488b5175a05d42d68e0d1d4a00f43eb8960802f0ed4250851b057e0f943818739160a32b4588829502ca2c1c60e835b002e12641d488630d4b21ac2dec0e905ee193200bce8b0a3613cc38182bf025a122445a81751c1a00f407d80170ef616fa250cbc71bfd11a6745851b17ee095c094812518162bcc4e78c11145a2a7c44d84bf150a110c2a544538efa22021f2c83f1cd90df63d887bb18210cde07483ad067507be17b818781d20cea064c0c91245047600089af074230f400089af066a061c08e85c70742345401284db0c8a03541818075011e07bc431847708fa120c435837d14f627c43bd82f7144e293c6578341060e35541c482eb08a61034234874d0eb60a940e08963198a21b419b8129024a302c25d80e3032e26f451c433780ea136c15f817513fe27f45008cef17ee275c65d84a10d46095c0718ec9040d0c0e4d782d308761a6c64186ed18c200b406083030806126463d83e5066e) (ReplayFast.packedGroup 6 0x2f6c6568cd7152e22d41458e0d09660064209816311fa08b44ab8959119a2274467881d0347134c2934163931a005c1df896b145a143c35385cd046a159c132800313d5048e1d48063002e1fd45ee411f800a0ed403183a901f720fc16c8bdd085e355461689bf06420c7c048840080b7045c55a849b036610d462e8b1900b633b2063c38f10d5018e1598063002e266428d8d851622324414a8165160e2fdc17083b5018e03ec2c4812d0e0a047c65e40fb876a031c49f80c70566005c03189990a36361458881651cf22c146568b0b11de324414a8b07183a2fdc33a83b509121c1c09182ad04ae12cc1d482230826107412c89f114f601b425d8af70bfa149c2798ea50f7e1f4c40440c78566005c03180051332146c6c28b1102ca39e458588ef19222c1c6508c1d17ee19d428685d11cde095c110862309fe031c07d84b30032104c12c89f100da12ec55f836309ea35ec2a740fb84420acc00b8e79090209e40ba806d0f461d7c5c08dbe818f018c00b83b5010726cc2614063875e0ed40318005135a0ea4761842f1aaa270c07d4063876a06dc00281a30912005c26d898d0b460acc09687151b3e088c04180190826018c0ba89ff13fa30746568e0d0175020e4c680170626031a031c4130032122426d898d0566005c032806d04b21d7c51a8a3d1ab62e3c0b78d9f1d3a0a1438981d513d628544388dbd14e900160b180eb1d16020c149842913323a2c07280db002e19ec03a82b303d600145888b09012e32444e08bfd13721ed4031408382c63a2c07583b5052600144d383b502c603ac7458293187a001624489810852039406d80170cf601d4159831d041a32ec66b80050412081c0968d7b0e2a05ac0e1828b010622dc5238c1118ce17a43f0881d17590836244898108520832002c98108523a2c07280db002e19ec03a82b31976335c10484d7040e05ac0e18a2b000a283455484f10ae215bc2b2837f1a5a1c3447d8cd1046f1ac45c7416382c608dc4978429002e01d415981eb0a522c440b2809702ea158c13f8af8846f10a44cc801700ea0acc28d8d85160e2c445fb8165012e05d4139856282c70ed411b89ad187a10a41da89ad002e01d415989810912058c2e34237876a06dc00b8075131a10a4159848902c6068a106c2b31241018e00b867b00ea0acc65d89c1040e23840e28873193a281c03141a3876a068a05dc9f112d60d8c28780958a560fca031c0170cf601d465d8cd71382082417f85ef035d005e00b80bb151e0254031899306d505de60e854b0a5e13d205dc063130e02ea04ac3a50766018c4cd801702ee025403189730d2e0c1448984950419087612d83cf09e505de4c88062812b2614031c06301d63a2c14983a1002e02241d083af00c603ac00b8e8b012a05dc2584095802e0ed4031806b059239ac3418b05195a2c4464882950e06039406d821d01d63a2c04a421d891222d44e28019096508365f78ae113c224f2031c3af00c50686092852f0b4d018e03183b5002e26a41d080fb075209ec444878f01d214b419d40e38ac21692068c49901d20832031c3af0742018c00b8089876a311a031c3a1076a018c07180890d1e02560d080950abe034406284ab0056331a044c0e301760b240448683160e307403183b50a520fcc29f80958752068404a855f185208e4082834f01a506861d481a081c702ec16480890d062c440b2801700c604b40ba83a900c212c205dc3b506d502261d083b51cd5018e1d7806280fb177c03e406b978e3692031c017076a02ec347821d0742311c031843b02ee18c43768d1705ee0bcc0a98bd510d61de424c835880c70ed41b582bf09b6014439e8b0717ee0fdc0718b1102ca307405d83a11cd613fc1878063104602246088e2709e9018e1da80bb074239ac1b58703057e136c028873d160e2fdc1fb80e31616319c60e830f00c613d42d584bf024a04a41714063876a02ec1d08e6b06d61c0c15f84db00a21cf45838bf70d4606641fb825701c62c2c6338b1102ca328410e80170a8214bc035806302ea04a411b406382de018c35c8eac80d713fc187850f182222dc035812902e9087605d868f002e0ed41d0836b05c2049c34e843b02ee18c410e82f305ea06fc3168e6b0c121eb2093c2b309b6014439e8b0716222fdc0b28c9101c61a8c12b812703321d7c2408411096502ee00b83b5017610ec31883a907420dac62382f705e61bb4735886b069e0f9466340bb876a136c15c83d906d60144352873d09822c1c3558bf7183a3284071825707ee13cc2c680bb089628221ecc2b9076a136c1b580510e7a2c1c5888bf7183a32840b280e304ae0fdc279858d024e08846b8436b802e2f1c4d7827a86cf2b3451f8256803705946d44017802e26341da801a865f055c249432182ae0c7c00642f981a2156a169c46511c50a9602185628453163425f41eb80a217720e9c6250b0d0586408852b0b51046e2948e7281f3150438488fb06422b7a044c52f0a56208c2cd8c1100d605d200dc3a900360be203ece2510c1006e00b8229057e136c7458161178e006c1d7808909121c54096807d085212cc5498a970c522fdc6778667024e1bc203ec489057e0e8434c8177065e14f403e84b3081a1bb468b83410012083c17b80bf8c120daa03ece8b0e2a04b415f84891b3e08845498a91152e))) (q (ReplayFast.packedGroup 6 0x1d400088511d9501d61d08074811314a4149407580ea00040444075874201d4041c0db0002005c1da808280eb036c02882c90baa2c1c5888bf702ca0ea403a83af0036000400b833505820c5c0ac808f09f20e2a047c34d06d22f4c19c4075802e0ea406d852900ea0b2400d80011d160b9412b8175043e04841d783350c8a023c33c8499080e0f141c84115803225644ad88fd07da091a06dc3a9075e036a07dc52f181503ae3dc87c101d61f643b840eb8f721f042f440e58ace150c30340db8742006c06d8001076a005c19a830301c9036e1da80eb0742036a075c3b5002e006c19a808f074200044d7801b002e218c072886b05ee0cec074897b0239036e00b801b066a00044d7811480370ea400d40839352130a031c219121d006e1d783b50566000400b8063025a020c21d801b0b12332c1d08d1513521a0c5888165010a01840ba80d5056102161a082f7193d006e000808308760ed44d7869b00360214072401b876a00044d7808308761a6c63088991906018c09682b309120e8438a8e7f00363a2c02682d907c6009c3b9401b800226bc4bd8863101a21ac4ad82f7173e006c1a0408380c604b41da82b30002005c03a80db0e0a16240288ccb19621cec0418bb081b70ed406d83a101cb00044d78c3c81b700041da89af0742036c4318e8b01aa00045ee84311055036e1d0801700ea018c1da800101b6218c406886b01d21dec17b88890aea0cec306826a81b70acc031812d002e01d40ba89fd076a00044bd8025193225ec15984890e2a04b46ad828d195a2f6c000801712b216b44ad88fd016313845de4063876a0004036800100c610ec1da83a1107e1bb41a78157065e26fc032cd55089e1292031c001076a018c032806d01073a2c149816d130e014400b82b5160a32b45888295012e1c1c24480e501b601d400080b1035205ac4e2801909d5019600083b500ca01b64db8e7080cb0ed400083a1107e33a400b82b300ea00041da8063130e014415a8b1102ca05d409083a1107e049c5ee84311aaa1652031c9af0b8d01363f3833880030e840004005891a2564051895b11f2067c08340018752005c00283b5000203541d7804c80030ebc1da80011332005c33a82c9000a018c1ad862f0932162465e87030e762c445858165012e319c477806502ea35ec0908129024a02741bc80d1101a21ac07483c70ef60bdc1c583e706760ce41a78a13081a158c2758af9033a005c6058a2b1822285c2958bb503ad01960028017066a018403a84611d860db44418dc080c7001400b8335076a000403182c100da26cc41e849f0d09018e00082c9002e19d42ee8b1102ca2c1c5fb8529000a0ed412b821f00c605d4090806500da26cc41e849f0aa501b61da801709860002032c0010592005c33a85dd1622025c294800508520b9457c856308ee29fa031c0010a520b2400b86750bba2c1c5fb825b04ae2c2c6338ca1133200141da807500ca01b403180d70826020c24f805b01d6383c301887119ce0f32075c0170c02137c37e81a119b1020e1da801701060002031c01700ea000416486750bba2c446488999000a0ed4259847700b616241ed827a80b720fc0af855280471be41174001875e001400b83b5000226044c68226800b0e841d783b5004603ac745800500b62f74232842f1aaa30b45fa405b804603ac7458293131a036c15980170912016c33a8529056a1c1c5838b11160a328414a8c91195a12cc0b680190826047c05888fb11fa333a02dc02302e20ed401180eb1d16001414982b30912263407d81170966006406d80e5025a1c5402d801702c6290c5238a491942319c4778b9d00c627c447e811f0a86159c13284a280c7001424483b500463a2c07580fb0e2a0a4c0b18a49173a38345238c671486328452282b301b60394096805b002e2954515831109c6018c4ef4163800a0acc244898d022e12cc01180db01ca3a2c096871500b622d4145816311fa05bc0d58957172e2e6c6508c6700c506ae00b84e3025a0acc46688cb119e14942bb8ab317b63284031416f8032263400b8a2b04e2285c5cb8b99173607546508cd718ce099431c88d31251058e00c8e8b01ca036c00b89f1077e28ac51684e3046a15042a188fb0b4e2b446338ca11736047a08bc2b3000a008c06d80e51d1604b438a805b091226345498a911942356c5ed8cad116a0a2c7068063145622dc1388a2f0a1e0eec353823480c71c54096801709c6073c26285a680b712244c683bd0826227c2598a911ab632b414581cd12ae23ec6a74023875e008c031892e8047018c00282b3076a005c02d86750bba2c440b28023107a0ea408b812105a5045e159817500c2046455a8117107a2e24197800d02470bd4048c7e70675008e159801700b619d42ee8b1102ca39e42948b07183a17445828cad192232845858005131a018c2448707136612cc1d4827b0032104c048816f023e162447e8022823f35ac494402391de005c4f88c9d149e2aac1368a0705d6178c25d81ab0045024600282b30912263400b805b0cea17745888c9102ca0a545828cad0e0e12cc2098019081a0ea473c8175051a01b413880ab0dd9016e00283b500c60b6408f89a71a6a0ea4360883d00b6024414f411f800a263403182b3002e122408f812d0e2a048c0ba89ff13fa28046778ca11ab6) (q (ReplayFast.packedGroup 6 0x205c42e8b471382335c5a780971686043c0028477059610a433d811d0b96081c2058844804f00040138005166e0e8c014c5fb07363592013c0010052136c002803f004e0aec6ce85fb0bca03f43e1881710ba2d145a18ccd183a3284656855d01f237dc22b85810fca085c64685af15d60c241868be901aa05ca013c001007e00140a684db166e01542fd8d631aca063c013842701aa358469c84b3009e07ec1c34055800200fc01484db000a03f409387c31b3a179440b885d168a2d3c5a18ca11922157425984130fc900fe002803f0002053459b85fb1ac6063c0138d611a72013c5fd403f800211f4241802909b6001407e87c300aa36742f2881710ba2d145a18b4717ee30746508bdb19ae27047028df708ae1604496892b0b9a1f943088c8d0b5e21cc46a89491af61474575803f097602d202ac0010052001459b80db0762006a014c001000a2cdc02d4011903e24e2005c001186d001600080050e0e0adc4d985290912002c6c28b0716222c146508c91195a115c259811f0826107447c88fd13e2041c1b1895b1c1a1b0c728400b800200144d9800b074630da005c001000a1c1c15b89b30a52122439c8b0716222c146508c91195a115c259811f1812104c20e88f911fa041c4f8895b14de1b0c1db4009885201446614005800200242fd800b021e0b6c1ee80051bce1c7a002c0010022002c16d8009021e0f7403085fb091210a4157867b00aa015c38a8827063a12cc67d8a93152212dc2b38cad000a00a202bc00105b6357c1cd8c4a80ab0004008867b055e10a400582db0012043c1ee806104ba04842fd8489027e371c46187150f92003c18e815b0966021c5488a95103a208c0898d5b1382138c14585ef18490046000800b05b6002408783dd16360172005c001001217ec24482ab00160b7438f8d49104e1c5402c807d00220c3c043840d084e22146a283dd1b6600b46b0846d00ae015458c81bf17e5021e2598cfb152a27042f74011891204ec41381e90e2a0aac26d808717222e345c2829519222b2c63388ef195a2c842da8ab9096616b4706864907d6012420e858300221d7a043c4db08ae37dc3f2841319f501f60008009001601642fd82dd0f9222146a283dd1ac2015c1b6833a80b3000416e85fb01321a641ee81911ac2016429d400b80020aac00485fb091210a42598a9315222a545fb8ca1195a32ec4e0807d019e1ed43e48129010e2194406883702d220c475282f7020a0dbc6ec845108e2002c1e08323110d04a633d8df909b6115c6568d5b022e1c54590850f1d0e22dc47e8e64819f19ec6508bf709b62cbc04e88e111be1f94439889b09fe143c4b580cf1cde131470f40878002002441f85fb10c901f600080090bf60074636828f02ce1d741cd806f8002026c03e401d89b61224155842909662a4c6508457152a27045488cad0e2a383400e8b2f042e13fc608806f1d46183a037c5411c3d007624482ab085212cc5488cad0e2a38346ad8b2109b62a4c6508457152a32ec5fb8c911d0e23e447d8a9d16521f3400e8865101a2c9c05185710ce6066c368401d89b6115c49685cd042e23cc46881c5082a2a240378df480130e8c00089b1003a04a404387c305b6043c07e8489027e1c5440b885d168a2d0c5a38ca1195a157466b89c112b2256c47c88fb11fa227c479812d014611ac31582e908ae1ab43598009065104b6000810f0cde17bc1938006810f000416d85f701321d940434129803a10a415781290f8604b41d1813f80020b6c0878082825b03f4244881710ba33fc5a7412980020b6c1d1805c803b000424482ab003a049c16e81290bca3522094c7c309b603f42448715102e21745a28b43194232b42ae84571bee24ac706820a824f1f0c26d80fd085212cc5498a95194227042c08e05019d007600085f7003a02641d18252803b0aac26d80fd091210a42598a9315222a546488ca11ab632b465d8457003a1ec4093821710323a9200ec00101fa136c24482ab085212cc5498ca1125a21cc54a89c117ee2cbc00e81050a99049e00084db0b0203f470284571bee323449687b106fa234410b89fb0e263a940e38a8909ae205c020813e824b0d845bd8a310579035e06b8e82823b139466a81f7165d045e10b85cd03961392082c0010552136c06a8d6100721bc206dc7c30cf603f426d881710ba2d145a18b471942335c4e08457125a24ac2c08e051bee23f406788f30b5e105c419852503ee1392062c58518c20ce434683e280bb00042fb8075020201746b040a9800203546b080390b6d027620b8d90811f037c60540858002026c19d82f70bfd020e00081510bca063a03ac0010bee363a02dc0010bee359a00ec0fd0e2a205c42e8b43168e333465689c101f2256c4ac8ea5113e23e400e846a803700040a885e51a8900061d48000802f12ec0bb4001875e0e8400b800100ea036c16483b50106264c02d858911ce332c5828703195a006c2538a110229006e1da805b002e006c19a80d5000201d421d80db0b12021403082c90106264c4738b1102ca05d409486ed020a02745838bf704ae1a8c5828cad19223284665870302a602ac2598be308ee120c2a9880d04621abc2bc884703d9016e00b801b066a01d4000843b0dda03140a9805b0d5220fc31780a918f60f7c04786890e4a23c432985d2811f) (ReplayFast.packedGroup 6 0xeda08fc001028504760008140822f00040bd41018002040207fc00101fd044e0008bc48217000409e40f980022962045c00101150236000808c81cb00040c540db80020642067c00102150316000818c816b00040c940578002276a02ac3b10002001407e801103020aec02a881709b62cdc02e814d1aca015c0308c4b015602b423b8499079210dc1ef80b50822031442e8b4516862d1c6668bf7194232b466b80f912563354063c8fd192e11aa062c00101fa00140c087b30f7a01944958b85195a255444c88f10eb223b205ac001000a060415d84db01fa12cc5498a95152e328465d8ccd125a16040a2823310b902b60008c4b069e0e2c19889da80af000461a8d61062e0eb4651405580022cdc04183b10051004600080fd000a0604244801105b604fc02e8715102e015421284110836013c030805710ba2d0c5a38cad19ae02b44ac405780020044087800503020b6c09f805d00aa10940278dc702fe312c1a7808d0836103440b871501fa1ecc3de804d06620e2c5ee845f080603143ac875311e221b40de826f043e015c493806591f223f44574057800200140c082af09122e445c28295195a0a244ad895911fa2ef202ac3b10002205c38a800503020abc24480fd009e312c05584b315222a5c6ad8cad199a256c30d895910ba0d845bd88fb11fa1ecc5188b61046a0a240e28e9e809f0004087818b0246230a008c001000a0604157848900220ec4027881700aa104420d80b500ae01940558c4a816b205c38a84db01fa21745a28b4f168e328414a8cd712562c8447e8a7b010e02b666a846b014712dc3388526810f01c40338c0a80cb10341d880571a2e0d0405583170c9d015600088170e2a136c0028181055e122407e84b315262a4454a8a9717ee32846ad8cbb199a16044968b2110ba2dec3d987bd16ae1dc4693825b01de22dc0338e62809f0004008804f0762179460d806118960234055834f00aa01f45a28087085a0194525408781fa015c42e407d800200140c0841b09b603f460e8ca11c0a1604495892d11fa201c5618b5b0a9e13ec25c8059896e21fa02bc001000a060420d841109b603f402b8b97194216044958b7b0f19015e00087bd0f6600140c0841b0822136c157848901fa015c386871300b2201c47e822312aa24ac59e8b91033628fc12a405996ca1dc44558eb480af1ecc2448939068d015600084db000a0604157848901fa12cc5498a95152e30746508cbb199a38142c0892b028a23f46c986651956128c27d8b7b09721b0c42e404f800200140c080fd09120abc1d881011ac2312c18b8029102e013c68384b2809f000438a84db091200140c08a9315222fdc60e8cad020a02a4453895a805300046b0810118960d4a008c001000a17dc0c082af0912004401383b10136148c0c684dd0242230c0a1890b111633fc56c402780021532008c001000a1a5c2fb84db03020abc24480fd01aa35841d8882f122212d420682c509e500160008005004e14a4014810f059a013c33e867500aa121c02b8e590e06209c3998b07160a2c246508cad13820b3c008848d08ae028c083841d0bde1f24442845f1106097a02bc48700ad01560008027000a00a4087805500b2015e2948af880ab0004013804f0a52001401482cd0cfa19d4087814d14ce179c3818733161227045888097160e32840c5806108ee120c23e82cb08520b1c2b181c101ee08e462587c900a9013e1d18001000a00a4166810f004e05340c5804f00ad016627c82ca80af000429483b115f22212027c0010052043c00282cd029a062c030802701fa14a423b848308fa0b2c21482c700a207ac5838b111616328404b88ef040e08240e08cd101ee327453a8239140e285426a8b548053000401389b30a5200141618029001636145838b11160a32846488cad08ae013c2438af909660e6c168841d110a396472a82cf104e00442468106809f000401382c30a5200144d98029001636145888c91009e2be4259840d084e22145f48d7f1ac1013e0008005029a009c1618529136600a40058d85161227045838ca10cea11dc241847d009e015c02a84270aa62fa40638d6080ab035c22b861100aa237a02bc001029a1f244488be8809f009c4d98029007e11f42418529058600140058d85160e328422b8b0913822c1433a8429009e272c06b8b2f00ab163c27f87e4809f00043da87c9022e0edc538850e807f00047284029804e0b0c29480fd074600a433a8d850f8613045838b0b161223e447d88fd194233344e0860f08ae2174205841312a500a60008027136614a4002814d00522be404c8c331ac2302418b89f280530004002814d004e26cc23b802905a202641928c330bb604046b082911812099c2c8402988fa120c07e82c30a5210a402880ad09822c2447c88fb128a270430787b10c4d009e0008005166e009c01483a3004f0004013810f000a2cdc0a68075027e09740c5881701fa1f0c030885d168a2d0c5a38ca1195a270401f80550aba013c00088170f8603f442e8b430aba2d1c4e08cd7195a01842f783b117d2312c33d85cb063a02ac5b680a30e120dfa02ac0010f8603f4087800508ee120c23e84a90596184433d87e5081625ac072403f8f8603f440b885d168632b45a78c91168a328401f855d0966013e209841d098d00fe00087c301fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1440aa80791bf2078420f896b13e2011c0758a4f05e20cb20aac005030201942128011058e03d43418b11192212cc2418be3012e2c1c65080b30a520e6c09f800700a205fc09280d501be03bc0628061040e082420f81c8824b32845fb852907ee096c0cb819912d629ec5538a31045205da07ac0050302019421280b3000e004402882c70a5205ec0a78d1b00f217545838b111616328404b8a5b192223bc0f080c7083e37e40a28be30966120c4b589f116b6293c63c82f111f20e6c0238ec50659031e087825c80cb02cc00380050302004402882c7018e1c0c3418b1116162c1464888ef195a00ac24388270532078c259848d100e2d940928061013601943ca80f480cb104403288ab097218f428f4125824a00140c08011018e0b1c3418b111922001c059802b090e12cc208841b0e062c146568827091a29ec518840d053223ec5858c67160e2fdc2948d1706820c1c17a81a904be03140a8817f0afe065c0f981fd0b9204e44eb4125800a060400880c7058e1a0c5888c91000e02cc01584870966106c2088b05195a2c2c6338b0717ee1c0c29480d5021e0a7c12d8039032e1722015c12509320bcc33c81430055049609f82bf024a05641a7812d1345049609f8679006e0de2063c00702f62844003800500fa121c0c08011058e01442ea8b11192212cc206827b02b202ac20d8411160e2fdc059817b0366054429481250dfe1be40638007000a01f4243818100220b1c02885d516223244259840d04f6026c5828cad160e32840bd852912aa24a444c886d10ca23c40b481830c3e09aa092c007000a01f4243818100220b1c02885d516223244259840d04f60564055809b00c2106c2088b05195a2c2c4778b0717ee02cc0bd81b302a214a4743848d12b623ec4498255033611ac453863d00ca12e428f40b3800a06040088051058e14a424487070e6e2c446488ddd016503d627081b8816700440598529000a060402882c70e0e1cdc5828cad1616319c5888c91052a122400384b308360494091813b0b6a0a6441381e311fa03d2092c005030200442948051058e1c1c39b8b1119221224259841b08222c146568a6d14e229d447e84c10a92143a07ac5ad0f3a2ef2059c0110a5200140c08051058e1c1c39b8b05195a2c2c4778b1119221224003803f02f60d5474384b311f623f42068411083609ec53d806102b2026c51880ab03ae0b7c11a85f30386071c31a407d82f6336a003c07d021e0e8c1d880b3000e054416a40b3802203f4002818100a20b1c2ea8b0b199a02cc40b885d0e062c146568b07194214a42448959125a1df409240b381fa0044002818100a20b1c2ea83a300fa043c5838ca1136a14a40a080b302a2097407283b101020564434892d0b6616c4436837902aa10dc4b188ec816701f408780050302004402882c70baa2c2c4778b1119222c1c6508c1d01fa14a424484c10b0212cc47e84110836009c53d89f113ee2dec5a582ff0d8612e426784fb016603d203ec0050302004402882c70baa2c2c6668c671622025c5838ca117ee03f429483a31c0a1304496858111fa0ec403e8703102e21743be812508ee08bc2448483094e02b415f80c50b161f3c3cb85a50a5e0a3c0cc857f0412096c1028a2d007a03bc579428f92d6224c5ad85c4824b2c146568b11192200140c08011058e12cc4ad879500c901f6002818100220b1c29480fd00a2130447e85d5160e32842c0892d1c0a0e8c5858ccd1622324460e8bf700520a3c0928947102612cc013807d00ca037c267412590ba009c3de8124851f00140088181058e0e8c014814100a217545888c91160e122416f84b301ca0a3c03e80ab02b100460088185000a3692008c3a3002101560c5809b0169004600282b10022068409f8055021e03941d88007827e13e405640018002001a16ac00118690b4600084bc84bf000412f42cd800222a2165c0010a450b260008370858b000441742c180020b5215fc00111210af6000871e8573000433642b580021ab2147c001051d0ace00084ae821b000408642b180020c6a14fc0011ac106060008180806700040194291800219f2126c001049909ee000830084e700044a7427180023b3206cc00101b109b60008ae68257000409542678002397a132c00116a909760008a6684a7000454c423380021402118c001052108be0008e4a844f00042ed421780023962106c0011b9d07ee0008e54829700040a541ed8002371a0f4c0011c11075e0008d5e839f00046a441cb800236320dfc0011ac506f60008d9c836f00046a241b3800235920a4c001029106ae00082dc82f300040bc414f8002053a0a3c001028d06a600086ea8343000459b419d80020b6a03fc00100fd0426000810883270004624410f8002043a0c8c001185d020600080808133000404c409b8002026a0bec00102f9063e0008c5e831b00042f2418b800217da0c4c0010bc1061600085fa82ff00045b3417b8002179a0bac00102fd05c6000818482df00040c4416d800229aa0b3c00105a1039e00080e682cb00045f44163800231a20afc0011835056e000888482b3000462541578002230a0a9c00105ad054600082cc829b00045e741438002328a0a0c00102a104fe000814c827b0004619412d8002139a094c0011885049e0008bf281eb000407a41238002) (q (ReplayFast.packedGroup 6 0xb64d58141031a00a40af815908c23b0c1a78bd31aaa26fc1c5872b08062f7a00dc00508ce0014149802d003600140608715102e00641558155013a06ac0ad80cf03bb0b4425940f994f60efc5718b7d096e15ac36b84fa819f1c54155881702aa02743e1800515262a4454b8bf71ab632b42ae8ccd176e256c4ac885d113e140c27e830b06c62df4067890d09460eec111856b08b6322c12a40cf844a14cc07c80d501c902763e18817085219ec25980cf152a2a5c44d8cbb19ae33346fc85cb10ba302c2de402d803600140608715102e006402e818b013601d401682a7035612cc0458a9315222a5c5fb8d5b195a33347528bb712b6256442e889f0a0613f4185836316fa02741dd8223121203e436f81d181aa031204ec059121a089407c401b800a006c1538019031a02fc21484b3152e333454a89c119ae32ec5498bf715220684008814106b6009c3e1867b165e237c5f5809d1bf2226c0e8885d101a203c4a0894b03d207742208223078e279c6aa8e0a83d3203c33d88751b9a21dc3618c1100ce021c2518c250a8a14c457241dd913629ec0838aad09722efa0e8c4fd0b7a2ab45df85710ada0a5c26941c983620ad20cfc2ab0576060e44b829f02c905a62a082250e2a05540438e9d051204dc5de8c0b09c212ec69f85a482ab14bc5908131073d04560438d93144623bc2e582ff1815043628980870b4a042e2958360819f2dac46f40c1827e12640568336817f06ac15e40b985ea055a045c09b00b2055c08f82f5087a0cec032c3f9087d016604d80c5053e0afc3a08910804f009c14f80cf062e13dc0424019800a0064021c1851bfd00661d5801880670684041818d086604340608158803311dc1178489034202b415f82d4800b00141cb8018805f1ed41b14019800a0e9c00c401d82ce064c0458239049a31d4150401980ca042c3818529003a0014347805902b6010c05f843b003204fc0b381650b3e360468b8341031e35545ea82e7005e0b0c343803315aa0e140e081dd160e2c44582885117ee299460e8ca1192223c412d825706ca086431d86950ba212cc32d8cd10c3202e436285af07da2a0200cc043017e0164032810b0e0614a400e80050d1e0adc1c28b0716222c1460e8ca1052a3244656892b096623f400c8115048e208c1f5828d024204dc2db80d501e6054c13940bf80ca042c3818529003a001434786750e662c1c5828c1d194232b4495892d1006186c70688710b9a304410584e503a21a842db404380b2056c0028477045e122424182cd02ce010c06d80bf0876360468b8341031e35545ea802f0066003456a81dd018621444d1885f11d902fe032810b0e0614a400e80050d1e19d43998b07160a32843f2863309ca07042c8405980ca042c3818529003a001434782c700a20e142608b0716222c2c58488f911f623f460e8ca1192223bc4e0892d02aa02fc2598019100e104453d8b5b02d20384350808709c6172c28f877f00b102fe05f80050d1e0074032810b058e14a402884c111f61c0c1c28b071616319c5888097183a2fdc47e84770906251c0c184a702a204fc0cf859f00c205642b1823914fd067e02885290d1e1a5435285d1097612dc29785bb0062019c15241838a521a3c07983f704b6095c2e885bb0332391a05fc0050d1e0074032810b058e14a402884c111f223ec3818385160e328458489c102aa24b45888c91052a30745fb88fd091212cc00c880708222d6c53d80bf02d2038407886a1026e33f20b4c5290d2a174402c415580a214a457c84290906183c3da85cc8197120c065410b800a0e9c0028043030a11cc03540ff9aaa0e2a035c19d006b07b407f818f02b2052406d401d800a0e9c032801d0e0614a4002868f0136010c0bf8277070a2c1c650892d10da00d4035869d08762e1c4788d170ca6083a035c01d008605fc51b4035800a1a3c00e852900ca1c0c021817f04ee0e145838ca1125623f45888c91183a2fdc04d806b15f212cc20688070682345c4888b5b017e063c0628157006a369c1078536817f1a3c294892d01e605a42c6869480d70014347852900ca1c0c13b8385160e328449588fd045e122424180db0b3e04940a8401d800a0e9c00e403193f2042a00ec18b00ca010c05f80750062007403540318136062c0d5869903d2055429e803102ad01d60ce8074817f068409f8154805b026c0c5840d005a10a41658d2f1a2e0d043c7820f006a02fa016c18b03561a640f4802d02a904760c28d148213099c08e81a904ca042405a416981e6349c12d41558316026c06d40f5826216aa03ac18b00ea099c084815681d7054c0bd81cb04a603fc0c9405380a61422059c4bb18150196002839700fa010e1d58004802306740c68083021a001e040818e800b00140c080110a520b1c02880070166019421280f50e061a0c1cd8b0716222c2c09f8ca1012e324463388ef096611dc241815502a20a4403c8207041207840e085910c6603ac66883d1033e13fc2bc89290b5e34ac02189470b5903ae00880b302aa0544002818100ca109416380f50d062c4464884b308ee14a41cd813f012e0144003829100f2081c0e085910c66120c5f18b0b11de2c1c650896b108a03ac2e54155800a0604032842500220b1c07a868316223244259848317c62c2c4778a5b012e2c1c65085290736) (ReplayFast.packedGroup 6 0x4b400c82c1013605fc68a8865135a2034393813500de021405ac10f02a602d2042c13b056e123c002851b0e722c445858b05052a319c65685b509163a7418c85ad1d4a374c4ac83f50092075450d86d680df026c13d8217042201ba032c27b00ca021209ac005025a06440bf8d15135a0adc4328727058200642478154825b0e8c00c4055821e067402a4107835606340e7408581360cec17a814b010a031403ec4f7053d00de09a8e3a8037000c7324019800a006403e835b025a04fc24c810702b604f40b3801b053a03dc05082608037006c096813f020e056c0b3800500320d6c01b859f093201f4381851b05861ce45838bf704ae087c0db4107800a006c00c835b025a00dc24c813f00fa1c0c02882c70e762c445828c91195a041c0a881690716058c502880d126621ac4ac895f11ee0a8407b86510dce33cc32e416386b6126409f81690716054401b81631266257c0dbc2a101ee19444ee416982a2126409f8d55078e08ec14d41078032001400d82c700fa1c0c028873b160a32b45888c9106b604b401b851b020e12cc57c840d13520772083c2c70e06014439d8b07183a146c079821917ee095c07a8b0b18ce0014241847d019629ec5188177020e0b0425c8771104613842d2852f0a82224a083c2c70e06014439d8b0717ee146c07a80cb16b6120c23e8a7b183a03cc10c83f716122704002842908a6181431d85ed0a2e041c46e4037893204fc1bc816901d205641c58867006d04b6002812d036e07b421d81e883db006c09681b702a600d40bf80050032122415b807d0e0619d439d8b11192212cc20681e982b60fea0dbc0050032006c24482b700fa1c0c3fc8b11160a324465681b7135212cc20681dd99d22034435895b11322f7a0dbc07d00320adc3fc8b1119221224679412d825a001400c801b09120adc03e87030a3603cc39c8b0716222c145fb8a65183a0a546488cad1cde096c06e84b3079606dc0ee824707da2a144068ce883bb03cc12d83cb04323834209896b13e21dc452f8517069608741b241b781e6096c1e580ed082208bc1f4412d800a0a4c002801b06b604b40b4c101023e0d3c255846106a226fa096c019003601f4381800509120adc28d8739162204b40b48c9107fe1bb2096cce9025a21ac0ac81ee82d30adc28d800882ab34041c9407d80fa006e1d5801a825f070c10240f9800a25ac22940f581e60e6200dc00500360a4a05cc33b00bf02e40624027840a05ac144401b800a006c02f8019004e060400282df01c6162c04d891481c706dc0f68149053d017e00c80270302014400282c70a361cf45888c9101c6119c2308ec317a6017c13140e38052050400c8181000a0b1c24482df04e205641a784b3081a3b0c6aa89bf13861caa013c027000a0a4a067c10f02b6054c26882b4804f0064002802700360b0c28d87030e722c146568b0b199a2c446488295102e122457c8a851c1a3a94259889f119a107442e850309fa16f40838a1904462f642f940278032146c1618005004e36145888c91019e12cc57c840d02b604ba067c0190586146c0138d85161227045858ccd1622025c3e180e3028203d44a680cf1396056a07ac47d09061f0c00c8675000a2174253835b0a0613f45f588df0c22034444c889b0b1e0f1c2de83d1062a28641ca40278312009a071c0190a360b0c002848914d22c4464881dc819f20344a6865913960a7c09e40c18a821b5a059c4230332081413a82548033001402183ab0031027629780f4805b06844ec4019800a0064021401b88ce030200cc005003600b440b89ab030200641ad80c10e2a0abc04e829302aa033c208841b0166140c27e885b01c62e645cd820b19ae319c11189f114f60d8c04384e10a4215442d240e389fa205c38a8155000a256c4ac80f909c205a411180e30512290c5238bf718ce16942a3856104ad038e0fc81f303ee14945598ab117ee2f6c071825482d31c544b58a7b170624342a0816919ca169207cc4fd0a0616f41b1808716c227c44558223038e335453182888167205c00280c10e2a05540c080b310ba2d145a78b43168e2fdc60e829517b632b466b895b12b207a427088a70b4a16b42a0813701f2306411182550ad209420f4c71503d2088c48489070512071c0fc81f7034507a64b58a7b16ca021c66a88aa8167103440b800501821c540aa81810f7a1ecc114889918c2196c0598959172e082c11181e881671ecc3de80b311562d7453a890715d102ce3d987bd102e1c540aa84df038e08d42208223120e101c144836100c2291c63388ef034e147c09b80b2846b071c26f815513e229ec1b180870a5616945688ad917ee025c14a8203051a0a240cb824902d608be09b825884531c540aa800512b62e5c5cc8c1d021a082c112822301f207a2105cb9f052a2e5c5fb828903e6095412885450ad603bc30941e993e2297c1b183450a561f8a086c4df0cca071c54340cf855e1c5440b84b315262a4454a8a9717ee356c5ed8cad1976335c666895b12b21c5440b8155019e217408681e909c216942d685410a8e158409b8c3b04b507a627e8503102e1c540aa85bd15d2021c5ae814511562b8c1dc83bd02d1043666a88a7010e16f2067c715102e1ef43d9810d028a02dc09b80cf1bf2081c0e38b14819f18dc288874f0b490276002809b09d9))) (q (ReplayFast.packedGroup 6 0x2ad4073815705ea03de1a0833b1aaa10fa073c2bf01c9005e1d1800700ea005c00281ab0136062c1ad83ab00b205e40ab80e71b2a1d24265853c81cf001455a818b0d161d8436c81bb18262cb456785d90edd005e0c583ab01c5001e00383b10239001e00280170e42068407b81850ed21d9c073861d0b0e001c08440f7875603f400b81a1131a016c3e1885d168e27041d1800503421c844c6849f027e060c15084290cf6237c44c833f192a210c22e891a802f005c08e40cb8cf60abc4c684db11b212cc0608a93152a03bc06f8ca1197624ac6c989031add005e1d8811d0746005c08e40c1855610a433d84b315262a545fb8c1d19762704011801b0116237a00bc3ab002d011e1f0846e802f03f44c680170f8621745a389c119ae2d3c6488097168a328460e8047031a0114000c10f000202c415780488163043c0ce815b04e6072415a81491da501264c680fd0f8621745a78c9117fa2d1c4e085ef19ae2d0c5ed80970cf6172c20582ff009212ca03ec9f1145604c403e40a1838a22944518027040a15f4385844709f5022e2db88a102e501262408e5d14f628ac03d809d035e0a04102404581fa26343e1885d168e335c5a18bdb169e324414a8097168a328460e8bf709b60aac6fb892d125621cc02281ab009212cc209808b0446008c481825501de037c67a87111915022e43984db12d62e0c01680d504e6048403ec1a70cc61d52024c2ab08f6120472e896b170600b406a80ef01be09cc5dc8a2b02420954271827d0b5900b60028533005a243a022c98d01fa136c496887305561f0c214867b09662ff400d82ff09020112023c0050f8603f44c6806b017e136c15584290cf624ac2598bfd0036102c17f88f708ee120456d80458032037c31f40179812005c00283a302b9005e0c58017003b0eac00e81ab085203f40c5806b0556136c04d898d0062010c42e8b45169e2d0c5a68bf7183a32846488bdb125a115c49584b317fa21cc24080450e221c2c3aa4045800a25ac5c18045018a048433185ab0a56243a022c4db01aa041405d88a10cce071c27486428087026c08c808a8063001404d818b02da01f40af401d8756017200bcc15000b005c4c38004802f00144b9898502390016002803100861c0c00e8017074e06042128051058e0d7a002c47d0906121c01880430e06012400e8017000a0e9c1d884ad094e060416089a900a201e4012873b0106032c53d89f116222c2c50c807b149e025c52d8c6711de135410380471bf20514178832d0f72218c3b8880d0a5615ec2d280451ba9012600e80170092010c15b80310912005c2128d010ff102562a2854107e5020e39d8d0903c101261d38180806300740028083135200fa011c2ab1cdd007600b839b0182010c0028083004600c414e80eb089a059c09f80f701420074130813c8063005c04a87c9084e010c33a82c30a36361458489c111be18444708b0b11de319c5888c91160e30745fb80c10046059c0418005074e085c3818e910966226c44f894d009221dc1e8887504aa096c2bd80af01de00c2024c47d01960efc53d8b5b145a17b43018788804702540968043058e005c03c87c90cea109c002851b1b0a272c5838b1116162c2444f889b113a025c47789c11bf2081c2508dcd03c214944708daf0092008a04ac0c1027e020c0bf80950132059c06d40958106010c06080650a3604fc7358af900861c0c028817f04ee0304032851b0e7a2c244e08b0b18ce2c4404b8017084e120c23e80f913962cbc4a6815514ea025450a80b082ab2c4404b8b0717ee06646e6825b00c2074207cc47d0906010c381805102fe09dc06080650a361cf458489c11616319c5888097002e109c19587b710ca12846e6880d019603e455786050a8213ba09cc10f02790306060812d802e001474640c18086146c0218489002e020c03482b7084e002c6808d84812b032c55786070a8202543b684ee812b2d6c00b8427000a181c440854111b6226c27740858cde15ac2e088e08087001402180838762005a029c13f0342084c0c681d7010606fc029829e805b13f404a4019822a29ea00bc005002e0a4c1cb8018802f00641cb8005025a021400c8017005a26a401f82c30e06146c39c8b05195a0b3c44c82991616319c5888c91160e2fdc413848703020b04259840d1a2618cc70e8411100e2e0c5b280c11b5a22aa016c1850059005e00c8005002e1122084c15104da036c0a3818e80cb05440bf8108802f00641cb8005025a02140aa82c30a360d6c00c848700ca056c0b381fb042e0a444138d85160e2c445858b0517ee32446338cad059e0a6444f84b3083a005c220844b078e09540ed8133832a049a00bc96b14f627c45c18a31018216ac090813302720b3451580d5002d01960aa82c30a36006424380650e060022032c005025a0d6c00c8487007e170c0bd809b00c9058e2178be6826b10bc76140b183360e52042c019072e00141498005025a02c402187070302006409a8827010904d60588181000a04b40218707056e04d433a873b0032123c5888c9102b60ffc13d40b1826a00140968019055e055438380510e762c445858b05052a319c6568163135200fc012823302762ae42da81e3053216b422580b082c70abc0aa870700a21cec5888c910032123c6794155800a04b40214135800a) (q (ReplayFast.packedGroup 6 0x9520a4c00515662aec6508c91125611d4259404599aa068a000c001008a0ac207fc005134a03fa022c3b100890516002818d134a067469b411d83323972022c00105620eac00080450746001439081a1134a127c09f80e702b208f45e987a6821700144218e66808b00140008045030a332a07fc19d18ca1b6c75c8d950d0102de0028a03059101161d18044811729ec4f880871816295409b81c309c60c444e9404580020114035c3ab00af1a4402ac05f00ae05641a0404587560014022819d00d6013c0ac8175069e11945ee8ab501fd011626d8001003e060415780fd132201140c68055011621745a28bf7016e037c6e240b793220abc07e885d169e3244259848117fa136c5a28ca1125a2d1c66b809717ee333405b807100ce021c5158a7b10fa066412a8191044a199425140b78902136c15780ab19a2065c0b48e5d097238fa055c25504ea0802045c005000226940458ab5086e0522045c00500be000400f87b300aa01140c684db03020abc07e8991134a02ac5fe84b3023a0d0419d8bd3060e115405b808b17222e3404b8acb0216000c06f85b682171ef43d981450a32021c08584fa828b364c332858301be05146c9857d0a2a13ea045c4810f7a1ecc26d82af01fa2644496892b10da331444c81690202022c03880670a32021c515836114f614ac47f887d09f6128c564810d8e220432080c00301be096c5d985b68117136c1578101143e288c50e8bf7183a319c12a822504ea09e44eb808a82d3136c4968cd11daa349a080c1451b26199428881010e9e2b145ed85a5050616a208ec05f00ae0562055c01f0f7a1ecc0c684db00be060407e8a93152a2fdc60e8ca1197624b4495886d01560d045e98441023a019c28c85b709f6037c3ef808706c1047626d81450202364c103801b01be071c37841018cca14543a784fa816f00143468e9a815700144d2815902ea05e202ac045000a103402f8001134a0d040b4805480bf001417a82f705e6055c59688e280ab05640ba8100808b001426d8001003e03f44c889a500be02ac5498a91152e32845ed8ccd125a24ac42e886d0efa1ecc0228ab5086e0472022c00501c600044d28033008a05f402a80c50dea3654090860d016d05f600289a502b205f40bcc34f07160ccc08e405f800a103400089a500be05a655a814987be04765018ca680bf10340718045023a017a082c1f3083102e6101825b04aa070c077875e80bf017c1a040ab800a038c26d800103020abc07e8991134a2ff42598477090202e442e8b45169e2d0c5fb8ca1012e2f6c496886d020a01840ac817d01560d3c6c9838b0cb60ccc6534105800a0004019801f0302269402a86f51b2a02743068105018a04840ab81a70b5a16ac00784e30c8d041626d82af01aa04141cc8665003102e6002800108ee00cc07184db003e060407e89a50f661ef40228149018a02e402a812102ae0e2437a8d9505ea18341a0857b17a62b4456c8ad31452307404b8899021a15f42c184fb01be146428a8d92829311dc08ec15902fa04061a7838b0662015a045c4db055e16dc07789cf116e28ac5a88e5d1a4e21f412a860704f2069a02ac00501c6011406280b902ae0e2417a876f068211545e9404582f20afa019c00502822134197802902b2031200fc005134a1a5c0c582cb01360b1400f86791569007e002803100aa026c0c5801f0e32365410784cb09920cec05c8157165a0da44d1401f8316074c3b04015897e13ea003c015003e0822000c005000e269c1d88005000e269c1d18000803b04041184001800a001c4d3801d0f8625cc4d080fd10ba2d1c4e08cd7169e025c5a28c1d00021c840d0849f027e0eac01982a1030610a433d85cb11be0114087805b8472056416a4045800a127c01981830cf610a439081a1027e0a8c0e084db033e022c10380d500c20b5200ec0050002068400389a70756016a000c005000e269c1d18005000e269c1d88005000e269c1d58005003a004403a8007134e00044d0401d800a001c4d383a3000a001c4d084db134e03f44b9801d0f8621745a28b47183a335c1d583b1008a1c740c6814102da21342e7810709ba14fc33d852507e6018406a815e803b001400389a1134e007400280070762269a003c11d0746001a00bc005027e127c0ac82d5031e043c18b86850716210c1ae4007800e005c1d8814882bb109c15d867b12cd052600287210342127c09f82a30756119c0d9813f02ba034416a83c703ca0a7a00bc11d076200140038017030a32f200bc3a3002d04b60ad81bf086a0f8200bc005002e1f0c4cb800706b60eac09682a7033a06ac214867b038a04840bc814102ae05f4074800f05ea0cf40a4843f07ce0ff456786f51b2a18340db8a9716de2fac25981b708f605a40c8885d0332140c48041c5800a001c1ad83ab11c62cb417b80e900ae056419d419194460644102885d04fe0a040b4412d8756001c1ad812d037f0014071815d156a06ec0ab811705ea03a40a4838d067906ee0028ab501ca0a7c18b8918825b001c1ad83ab01c6057409641b798ce23bc0d385ab0b96191a0c8ca3b1446081413a82510ae609520b4cb4f1686025c5ed801b034e191c2d5415d800a2ad40ac8175069e03a41c5414987060dba096c00706b60eac07c4109855628ec5118257073237e43af40f9800a) (ReplayFast.packedGroup 6 0x2dcc6088ca11922022c259401f82b6017c1a040038746000c00f83ab000a1c8409f81a1093e0a8c000880d140a10145ee401f8756001400187210342127c09f82a1000220340298497161e268a001c3b10746000a003c00705dd004603d80f10d4206bc09740038756007c00180750cf61f0c0088001102a20442148997055e013c5c08b630b7a304425c808d152a2b245c584b308f6120453d887511c22dbc477851d0b2613ec149800500d62572046c00509721f0c0008815132e335c4e0851d11be309c26f835b115a118c685404f8006007c03a867b002210a44cb82af0002013c54a8b8b0966215c149808b8f8620444cb805916de23bc038884b0972115c28e85430ace137c5714071800a11ec5bf8e5d10e6040c496406b8a86243a027c003021e007c03a867b0f8600440008815102210a44cb82af033a32ec66b89c10b960bfc46f8c0b026214bc03584b3009e2a4c10f80af045630742eb829304de17bc613819517c20812035c07500020a4c02cc997184e102c088404f855e12cc5488d5b050a0a2c0e3870b0b3a134c28e40038762000a025c1410b9e0cbc085855a806303bc04740038746007c00182a90756001438e818d000220340a085cf0a7e05b426e803111c6011423b80050cf61f0c214899709662a4c54a8c1d19ae2704292851d11be018425c879b02be20b406a84fd07e6136c1ad404597120cbc14f815902bd000e1d580011036011400180198136017c0c340038002215c002801f0cf61f0c02289a10852265c000881b00be0aa4406835b156a238c0908157001e02340748e95067a0d0c21f83e707fa0cfc37a8d950c1a012c00184b315222a546ad89c107d221d45f54003897219ec21482a908f6000c2a2804f0032066443a88e116d22dcc5fb809704a20884055401992d6006430382210a5e278c26f8cd70a39013e2a282a901be092c05586131441000e23d867b0852013c00c800301be088429780bd0211013e154887511c22da45b98bf7012e02ca025c67b0f8610a44cb88151022206c15487f710962ba452983110096151457181c71a520aa423d8e5d022a066406f82210a5e3b62025c67b08520aa402780c10966037c54b804b1815013e154847b1cba04540cc8100808b001400f8429132e000440d8815055203f426d80450316010c027886f08ae308c5c88b8b0cce19cc51f8c91138212cc46d8481070222b40cc8b5d04aa08944f6404f808a026c26d80fd0852265c40d881510220aa43fb884b153a2a945bf8a4d009e39742598a9315222fdc60e8ca11ab637dc4958059004600b202cc0d501de031425f812109f6165c1f4404f89b610a41e488730332016449681571722003c17683d2808b136c07e8429132e1f0c33d8c2310de21cc3fb884b1cba032c06080df010d007e1d8801f0002051440d80ff033a20341d58005009e05640ba846506ad009e112854506ce025200fc3b1003e02dc00f8001103601aa00fc3b1004e0e8c1d580050e3a0634000880d0282173c0b689a5003e00a40af808102b214142ab8458804f0ec41d580050002206c00f810d0dea3654306804500ce01c44c888151022136c07e82a910b2069c08e800500ce01c426d802708f612040458c1d194216dc49580df1191022e0338071143e290c08288b7011602aa082c2a9044204c408081f1050d02ae15486131dae0062013c2a909662a4c5488a95183a356c65d85b71642184c45b802701171994303404593222054408881b09b603f4154880d10b2041402282250a82060c07780df029211ec24080ab143e022c6c940ab89b62fdc60e8ca104aa13ec25c8168811700141548a1f15a2022c1e4819911c602ac0908a3b0b4e2b2c28584fa82930aa407e8811102a2644022818301be03bc2a0822509b612cc0cf8a9519ae0642022c00509b60aa40228ab315762fdc6508097192224ac2598bfd090202ac48781991b75041642c8991102a204426d80fd0552106c20884a702fa104420d84db055201140bc8ab315762fdc04b829501722c840cb810507d204dc3af410d800a000440d801f1322205440884db01fa0aa44d28859034601c403381a7021a047611285410306037c0438a2b182212e427d8acd147e324412a811d09650436002880d0552136c0a4806700e206cc25984770ede0cfc47b889912562e345c58acb021a134c27d85930c8e19c428e41b3800a019c03884db15262a5460e8ca10b6e24b449580df11ee021c5158c011822226443c810d0945069e03380710552106c20884a703fa07dc3af810104aa021c51a8a3b1822356c56584b90512165c27d41a3800a280c000881b003e264440a881109b603f415489a510b2068c20684a70872290c55980450e1608942a0818316420a2407781f90321068e0028991102a204426d80fd055220340a480450e1608942a0818301de037c0c8819f08ee1dbc47b82371255067e15484b315262a445fb8d5b03ea09520c8c3d70b9612e41bd4183812a2ecc2864045800a335405184db0552011426985210b2616742d084fb159a2b2c51f8295171a2314744892a82fb08942a0817d09720f5c27d81f90b722b320bec5410c0603f44258b5713e221fc4818237125905e615486710cca07fc26986070202201c111817904aa148451d8593159613ea0bcc2a915662aec5fb8295020a)))) (q (q (ReplayFast.packedGroup 6 0x146c39e8b0913822c2c4778b0717ee2be4001813f08521f0c2c585cb1396007c1f887630886095c06a8031018a2d8c0308e928013002400b83a30035005e004839700020b1c028802b0dee1bf400b80430a52264c39e8b0716222fdc6488005000226dc004804313260094294803f086200dc5ee403f800a26dc01f8d14806f000400482c7000610345e984b3088211fc4b58033806e185a015c001000a002400b8043132626dc68a8003006600ac0a381750cd6218a015c7570055010e0028ec3086222cc0224033800a005c4db8d1502fe00240128033007f0bf40ba802a8067000416380510a361cd45858c671622324404b8009081a2f4c2598df908820dcc23f837513e216ac2d6852f191100ae00289b71a2a000c3c382fd067202040ac817102de1dd463088ed0c42182c349864b070e03341b7401787460022008c005027e127c0a882a1047208ec00b40098006002400880298756006e002806c80230014426813f093e00cc085891d00820bea004c00900020014001813f093e00ac02f810b057e00442c5809b06820bec5e987571d2e0342008c0050006127c09f82bf015a0312004c3ab000f00146234003807e0014000801b008605ec5e880070dea000c04d839d0296355c06d80c50bea0b7c0c74003800a000400387010df6000c00d804302f632f434785290052266415b8d8515f22c1c23d8481194234ea003c0050002000c00d804302f632f4347852917a200a44cc8429056e014439b8009160e2c4423b847b0902121406c8a651942025c4d18457125a0d0c43988711cba29ec5278011000e0d92021c00300920e5c0214049800200140148999056e1fe45888c91012e2c1c6508c1d0852000c02885290d1e13044968bfd15f221cc4388481077e29ec5be80110c76018a008c001005210a400182b700a203cc0084043800a006c49f40298052010a022c005136e39d44764043800a006c4db8005003630f201fc3a7000500de0cd860680530e5c001401b8756000e0028001056e0144001801b007e10ac0148069133239c400587050ff201e43e489c7139206e45888b0b0106138404b88ef006e08240518b5d07a2386a01fc0050036000c4ce8029081d00de000800508560adc02880928037000400182b713261094014803f00d207ac5888c9117fa006c0058001056e07ac58489c1161623bc588809700a201e43e48415041217bc17f84211a31006e0008425056e264c0f58b1119222ff404b8b0717ee14a40288af901663024240815d003629ec0e38036807f00140008029000610944c98529056e01441aa8ccb007e05fc012814d0e0a01e45838b111616020c5fb8c1d012e324447784150412081c5fe8a7b038e070c4b589f100f600dc69685270f720d8c287852b09f500de0008529056e00c437840298762000a00fc0010a3601440aa400380060a4c000851b003e010c014401f800a00a4001899d003e0e8c01f401f80060a4c00080050e0a00a409d8003090a0adc028851b09b22c44585829518ce23bc01b8d890c2a0e8c65e817f003e33a2014c00305260014000800300ae0b7c0718029008a162c0a0884d06b6238a022c005127d00a604d846701f1000e0148003000214a4021c48515f100a60028003005220f4016804302ea0ae2021c05f023203da020c15902ea124a016c0051b9100a60028029005a010c020814105a501060008029005a017c0204043800a000402f884d0083162c021402d800200a40018529005a0124020804508ee2be2024c05f0087026c0484041800210a415b898b0a52014439e8b1119222ff458489c1161623bc14a8097160e307407e87c30816012417f80590b96309c4e585ef109620542df80a113e100b600080050006262c29482b700a21cf45858ccd01fa10a4014880d109a2174024804280530004002805f0006262c29482b700a20b7c21480e302262be45838b11161611dc23d848117ee3074650809718ce333405984571cba25ac53d8a6f1706048c42a80fd098223dc01489690ede226437a89c90f8603246aa8bd5117900a60028001056e0144406884d1bbe027442e802d1b261ec40188363026e01040b040038002001429482b700a2000c24283a3199626dc01f82b302fe053409d8b1116160a5463388ef006e362430a8863003f00040028051101a313c33185ad013a1dec1bf84e118221f2c04385268007017c00187570099000e0028c47000a0004028899305be038c0898b1119220a5404b8b07194230745fb8529056e03f4496800303120504426802911c609c41e183c900c205641a7832f08ee12cc20880b9047e066c0f980d30a7e1a9427d816b09720a2443f86fb0e0223d2001c00105be038c02f858b0136050c6f780e48003001400081851bad00061d183ab000a007c39080030356127c09f82a3054200040298497032608c200fc3a30756007a027c9971022212c038404782b6011a00fc003003e0ec4058401f8762000c0d5812d01fa0014001815b055600040838815102206040d5805d0f8602fc4cb880d09b6007c206842f110610d424a834d03763a54090815717aa003c22a88bd0e961d644b88899118218cc32b8215032a0404027866f00d621bc22b8c2111b501ae608857d18162b8c271870b044a169c1228254809f205440887c3132e308c46f886f16d2) (q (ReplayFast.packedGroup 6 0x400c8009002a006c012839b0006043c768801e804b002400a801b0736000400180050012009400a8167052206044cc82c31b0a2c446488b0717ee006c0de8467093a00b401880d5053e045c0ec8001058612cc12b821f049d00c60018135003d00b600180050002059c14881bd0302103400f829f022e076433b81e70d3e049a012c003000200540048167052206044cc82c31b0a2c244e08b0b18ce2c446488b071942006c33a8457006212cc1b9837508f211fc012887301ae24b446e87b509fe00fc300802c8063000400181810036059c1488999058636141cd8b0717ee103400f80d5053e096c0ec8132803f000c0ad816704bd006e0018005107a127c09f89a3069e0d340c981390482089a00ac0030302002401880150736056c05a817f0526000c0a980030002266400d8b1119220e6c0ad82950e0a0adc2da81c11572121409d8b0b11de319c5838ca108ae12cc00f840d007a049c10d844b045a1a7c494863316a500560188015052500de00080050cea2c244e08b0b11de26647494015800600040028181001200c40a9810f039605fc33a883d1332006c58489c1161623bc6338b1119222c1c65082b7006e00540078041084e1f247488421014a2ff446f88e10902397403e88b10fb61e6c414404180be0242018c003000200140c0899900362c2c4778c671622324414a8705056e0024018813b090a16d42458041133e002c259803d8002000c33a8615083a104c4f88a7b143200bc00f84b90a4e147401e84df03a9007e30a8de9003d00be3df802e8083000c00082b70e0a06044cc801b16220a54018848516422c2c633813b0c2a122c64888b9160e328422b84b3083a104c4f88a5f06c60d2441283770f3e16b2018c005001224fc00180010012060401d8069181200044cc801b1622324415b8427096612045fe8b071942115c58489c1161623bc60e8bf70cea1f2474884210bde237c53d8031055a02ec4508ae28077000c002883d00be01544418435092a0d3474b8e15053d00de0008003030226640ad8193084e047c1a78e2b096500261d580010012006628d8088802b055c07240098756002401b83b107460062004c00300120e8c1d887e7019d00260048014803b00140018167093e04fc09e8227003a0a8a00ac03707620e8c001800502ce026424f813f01cd002600080fd0012266c00d8b0716163284666892d00762174468801480770004004899b01fa006c5838ca1125a21cc22b8b1119222fdc1618855102a204402787710966104c01d896a802b0004004899b01fa006c5838ca1125a21cc22b8df7161227045888c91183a0b0c01b87b111a6231c2598bfd0902397405d8627154603bc2958014802f000c00b81290326054c14e81631889005e00181b5002d00fe0028c7e806f0004001803702a6162c1d5810f0746072a01bc0010006162c1d581bd07460eac01b83b10006056c03b40378002000c3828009133619d4161851b0e7a2c2c66683ab1622324414a8b07194230743e1858b076203f40ad845710ba2054408804f015212cc062841302421112019c0d5031e00e40b9401b80020adc7394017800600140d88693035236aa004c0030cc1001e001815b02ce04fc06d400380120e9c00180070036005c0a7817b018d001e00483a70002006c0448001000a000c00d8151002e0a4400480070f92266403c8425058e014457c8d8513962c445858b0907e2025c47789c1041235ec29388e107a220ec053400780120e6c003402b800a267c738401b800a0004001802b0a36005c394817b17a2006c0048af9074e0e6c23b804a803700ac00b801a805700241d38001000a005c28d82c700a200ac4cc873d1612270458588ef1622296c04b8009084a000c57c839b08ee04fc41e8a05060e00cc3e4807902ba37e41968d7b083e07841788a5107de2d94053403382fe2192015c009073600aa016c6fd0af500ae0038017876200260048017074600140bd8dca8013005c1cb8001000a0b1c0048429002e0e8c4cc800300a200ac14980650a5207ac57c8b0716162c2423c847f1942319c4e0845706e60dd4012887301ae24b449487b50faa0d8c5bf8b611a46181456b402b800a00041638009002e0e8c4cc800300a2146c57c873d08f211fc583837306ea00ac0bf809b197a049406a80c5028e19ac432402b8002266416380510a361cf45858c671622025c5838bf715f210a40018df9005606646e6839900ce037c5158a17145e0e54302857e8057000428d800312d629ec01586f70dfa00ca015c5ad0b56138c07d40258002001422b89f1077e2df400f86f70dfa1d54691401f8b5a18543f64017800a005c001813f093e007c42689a3075605ec04f87eb05f1007e0028003027e127c00f883d0d0a28146aa802502a2063c02d8390804b0014000801f002e000c004899908520b1c028851b01e62be439e8b0716222c245fb8c1d012e270407a80ed07ee095c10c84430ec60fbc1f88563139623743be8025127e35e434786690dfa2a1a012c0010a3614643da8e2102ed007e1d58017800a0004004801f000600943e1849f002e1ca4426891d0022146c4e58899067e21541ad4025800a127c09f883d06f200b40208118802f0004001813f002e162c063401f80be002404d834106760fe41ea4017800200144cc82c700a2) (ReplayFast.packedGroup 5 0xe60028009109900de00280090e5100d6002849e806700240a74031800601fa017c003032500b60048188805300240bd40278006059a012c00302b5008e0018152804300140048e70803f001465e40198012050200bc2c30001005615b8000802714a400040118a360002007c99b00010036004800300520602004c015072e000c004800f02fe00340a980110069003e0078011874e0052007c015072e00140008003001a002441e8021003219d44cc8011002e1ccc58489c11616319c5838ca10026054c00a800f09be007c011801b0882220c0234023800200644cc852b0fb61692010c0050006127c0b28685031d007e0018005001220f40ad800d02a600541ad8ab517ce118c0ef8d55085e07246d88c45081209a200dc001000a181433a8999125a24ac439890f16fa2dfc1df802f08261d12007c0010006006433a89990022005c3998b11052a2c1c60e801302b600340a9801b02ca09cc0e482b70242003c220847b11060a340e08c448037003401940178002000c0028009107a00343598529002e0d6c55a8be71aaa2fd410682430255003e00080130022006433a8999002a1ccc0078b071616150460e8ca118ce169c27d85ab07e6138c27084b90d4230443ed801a8027001400480150d1e24fa008c001001a1bd43828010801f000c00080190cea26643998b0b18ce2c4414a8b0719420034007803909c6063c2d38165056e073443d801a801f000400180190cea26643998b11052a2c1c60e800d002a05cc06a80e101e205946a78a2b056e36d47408286801b00541cb8015074e00040018005001200340bf80191332005407982c30a3632f4003868f02361c140138b0716222fdc60e8ca1052a096c06e802304321a542fc8cd10c4600844878137163e2df2006c015074e0e5c000801501e60b0c28d8019133236145838bf704ae3284006844b0bf2006a006c001000a146c00a80f3058600644cc8d85160e307410c8bf704b6095c58489c11616319c5888c910cea002400683b9083a06941e884b311c21efc3da802f15d230445468b3b092220a413c8072801b00040028003001220f4161851b002a03cc00c89991b0a2c1c5fb8257043e307410c825b161227045888c910cea007c25984770026059c09f81650d0a1d8c4d182a107e2030c34988df001a1834017800f141a06b2009c001000600644cc851b058636145888c91002a12cc0798b07183a08645fb825b161227042408e5d14ea00bc5ae8085006e004c5dc401f8002001400a80f30a36307410c8ca100322664209896b1706006c34785f9012a243a00dc005001224fa00cc015072e00140048c46802b))) (q (ReplayFast.packedGroup 3 0xc00a800d0016006c000803f009d006e01480190046036c015804080032c1c6508bf7001600a400a800d01e639bc024825b003e1a3c2fc8cd1009e1a3c58489c1160e328460e800107e6011c3ef801a8017000c0218009004600ec022802080070e8c00a8003162232441cd8397004a1214259840d0099000e00a800d007e0e5c1d18003008a002a015c031031d0026004802a8007000c004806e80a7000c00480ea80a30024197404f80122a82000c6950001001600288e2809b002413d404b801209c2024c2ad0001011e00186c4808b01a400040438006002410b40418006072a01fcd85000100f6004800517a1) (q (ReplayFast.packedGroup 2 0x8a000c0130001000e00880018002003c01e80290aa900060008003000a001c1d58052800f00040018005004e00cc01b80350542087c006801701e6095c5fb8b07074e00fc0168006800b00d401c8037003a0144017400387460004013839700850006001800107560ec401c8019004a017c63180048003) (ReplayFast.packedGroup 1 0x80250762001a000c0030002112400383ab00060014087804a800f000400440058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  intro h24 h32 h40 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2751,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z586,Z3394,Z586,Z586⟩,(R u89 Z1379 89),(R u41 Z2085 41)⟩,⟨⟨Z173,(R Z2971 u57 57),Z173,Z173⟩,⟨Z743,Z3570,Z743,Z743⟩,(R u32 Z1559 32),Z2255⟩,⟨⟨Z276,Z3114,Z276,Z276⟩,⟨(R Z930 u81 81),Z3745,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1810,Z2389⟩,⟨⟨Z388,(R u32 Z3271 32),Z388,Z388⟩,⟨Z1189,Z3871,Z1189,Z1189⟩,Z1959,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2803,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z620,Z3434,Z620,Z620⟩,Z1409,(R u105 Z2146 105)⟩,⟨⟨Z189,Z3007,Z189,Z189⟩,⟨Z774,Z3635,Z774,Z774⟩,(R Z1600 u96 96),Z2271⟩,⟨⟨Z300,Z3163,Z300,Z300⟩,⟨(R Z986 u81 81),Z3784,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1841 u40 40),Z2418⟩,⟨⟨Z476,Z3293,Z476,Z476⟩,⟨(R u32 (R u24 Z1209 24) 32),Z3893,(R u32 (R u24 Z1209 24) 32),(R u32 (R u24 Z1209 24) 32)⟩,Z1996,Z2600⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3460,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1447,(R u41 Z2186 41)⟩,⟨⟨(R u65 Z225 65),(R Z3049 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z792,Z3668,Z792,Z792⟩,(R Z1737 u33 33),Z2340⟩,⟨⟨Z328,Z3222,Z328,Z328⟩,⟨(R (R Z1041 u88 88) u116 116),Z3823,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z1873,Z2464⟩,⟨⟨Z512,Z3321,Z512,Z512⟩,(R u89 Z1272 89),Z2020,Z2644⟩⟩,⟨⟨⟨Z141,(R (R Z2887 u116 116) u118 118),Z141,Z141⟩,⟨Z702,Z3524,Z702,Z702⟩,(R u94 Z1535 94),Z2230⟩,⟨⟨Z257,Z3078,Z257,Z257⟩,⟨(R Z827 u96 96),Z3703,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1771,Z2371⟩,⟨⟨Z348,Z3248,Z348,Z348⟩,⟨Z1095,Z3855,Z1095,Z1095⟩,Z1929,Z2482⟩,⟨⟨Z547,Z3341,Z547,Z547⟩,(R u89 Z1322 89),Z2063,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z591,Z3413,Z591,Z591⟩,(R u89 Z1383 89),(R u105 Z2101 105)⟩,⟨⟨Z177,Z2986,Z177,Z177⟩,⟨Z747,Z3591,Z747,Z747⟩,(R u32 Z1563 32),Z2259⟩,⟨⟨Z284,Z3121,Z284,Z284⟩,⟨Z945,Z3760,Z945,Z945⟩,Z1818,Z2396⟩,⟨⟨Z397,Z3275,Z397,Z397⟩,⟨Z1193,Z3875,Z1193,Z1193⟩,(R Z1973 u118 118),Z2548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2809,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z628,Z3441,Z628,Z628⟩,(R u32 Z1413 32),(R u105 Z2150 105)⟩,⟨⟨Z193,Z3017,Z193,Z193⟩,⟨Z778,Z3644,Z778,Z778⟩,(R u32 Z1612 32),(R u41 Z2289 41)⟩,⟨⟨Z307,(R Z3181 u30 30),Z307,Z307⟩,⟨(R u24 Z1007 24),Z3793,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1846,Z2428⟩,⟨⟨(R Z481 u9 9),Z3301,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 (R u24 Z1215 24) 32),Z3901,(R u32 (R u24 Z1215 24) 32),(R u32 (R u24 Z1215 24) 32)⟩,(R Z2000 u40 40),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2831,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z678,Z3465,Z678,Z678⟩,(R u25 Z1465 25),(R u105 Z2199 105)⟩,⟨⟨(R u65 Z232 65),Z3055,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z797 32),Z3674,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1752,Z2344⟩,⟨⟨Z332,Z3227,Z332,Z332⟩,⟨(R Z1067 u17 17),Z3829,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1886,Z2468⟩,⟨⟨Z521,Z3325,Z521,Z521⟩,Z1288,Z2024,Z2648⟩⟩,⟨⟨⟨Z151,(R (R Z2891 u88 88) u116 116),Z151,Z151⟩,⟨(R u94 Z711 94),Z3543,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u94 Z1545 94),Z2234⟩,⟨⟨Z262,Z3097,Z262,Z262⟩,⟨Z898,Z3712,Z898,Z898⟩,Z1782,Z2375⟩,⟨⟨Z353,Z3259,Z353,Z353⟩,⟨Z1127,Z3859,Z1127,Z1127⟩,Z1933,Z2486⟩,⟨⟨Z557,Z3351,Z557,Z557⟩,(R u25 Z1342 25),Z2067,(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2790,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z610,Z3420,Z610,Z610⟩,(R u32 Z1400 32),(R u41 Z2122 41)⟩,⟨⟨Z181,Z2990,Z181,Z181⟩,⟨Z761,Z3614,Z761,Z761⟩,Z1579,Z2263⟩,⟨⟨Z288,Z3133,Z288,Z288⟩,⟨(R Z958 u17 17),Z3764,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1826,Z2400⟩,⟨⟨(R Z404 u88 88),(R u32 Z3279 32),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1198 u88 88),Z3879,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1977,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z639 u9 9),Z3447,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1429,Z2169⟩,⟨⟨(R u1 Z200 1),Z3031,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z784,Z3652,Z784,Z784⟩,(R u32 (R u24 Z1624 24) 32),Z2300⟩,⟨⟨Z315,Z3190,Z315,Z315⟩,⟨Z1018,Z3806,Z1018,Z1018⟩,Z1862,Z2435⟩,⟨⟨Z496,(R Z3312 u96 96),Z496,Z496⟩,⟨(R u32 (R u24 Z1219 24) 32),Z3908,(R u32 (R u24 Z1219 24) 32),(R u32 (R u24 Z1219 24) 32)⟩,Z2005,Z2633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2835,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z692 u30 30),Z3496,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u94 (R u89 Z1478 89) 94),(R u105 Z2209 105)⟩,⟨⟨(R u65 Z239 65),Z3066,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z808,Z3682,Z808,Z808⟩,Z1756,Z2348⟩,⟨⟨Z336,Z3231,Z336,Z336⟩,⟨Z1072,Z3842,Z1072,Z1072⟩,Z1900,Z2473⟩,⟨⟨Z532,Z3331,Z532,Z532⟩,(R u25 Z1298 25),Z2028,Z2681⟩⟩,⟨⟨⟨Z156,Z2958,Z156,Z156⟩,⟨Z724,Z3551,Z724,Z724⟩,(R (R u94 Z1549 94) u96 96),Z2238⟩,⟨⟨Z266,(R Z3102 u116 116),Z266,Z266⟩,⟨(R Z908 u17 17),Z3722,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1791 u33 33),(R Z2379 u109 109)⟩,⟨⟨(R u24 Z365 24),Z3263,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1148,Z3863,Z1148,Z1148⟩,Z1943,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,(R u25 Z1354 25),Z2071,Z2737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2796,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z615,Z3428,Z615,Z615⟩,(R u32 Z1405 32),(R u41 Z2127 41)⟩,⟨⟨Z185,Z2999,Z185,Z185⟩,⟨Z769,Z3618,Z769,Z769⟩,Z1596,Z2267⟩,⟨⟨Z293,(R (R Z3154 u109 109) u121 121),Z293,Z293⟩,⟨Z969,Z3771,Z969,Z969⟩,Z1834,Z2414⟩,⟨⟨Z471,(R u32 Z3283 32),Z471,Z471⟩,⟨(R u24 Z1205 24),Z3883,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1992,(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z88,Z2820,Z88,Z88⟩,⟨Z646,Z3454,Z646,Z646⟩,Z1436,(R u41 Z2174 41)⟩,⟨⟨(R u1 Z211 1),Z3042,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z788,Z3658,Z788,Z788⟩,Z1724,Z2333⟩,⟨⟨Z319,(R u94 Z3200 94),Z319,Z319⟩,⟨(R (R Z1037 u88 88) u116 116),Z3818,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z1868 u116 116),(R Z2459 u40 40)⟩,⟨⟨(R Z506 u73 73),Z3317,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u25 Z1256 25),Z3914,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z2016,Z2638⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u24 Z2847 24),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z696 u30 30),Z3506,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u89 Z1486 89),Z2221⟩,⟨⟨Z250,Z3073,Z250,Z250⟩,⟨Z816,Z3688,Z816,Z816⟩,(R Z1762 u97 97),Z2367⟩,⟨⟨Z343,Z3235,Z343,Z343⟩,⟨Z1083,Z3848,Z1083,Z1083⟩,(R (R Z1918 u97 97) u109 109),Z2478⟩,⟨⟨Z543,Z3335,Z543,Z543⟩,(R u89 Z1318 89),Z2059,(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z161,Z2963,Z161,Z161⟩,⟨Z738,Z3559,Z738,Z738⟩,(R u32 Z1555 32),Z2242⟩,⟨⟨Z270,Z3107,Z270,Z270⟩,⟨Z923,Z3735,Z923,Z923⟩,Z1800,Z2385⟩,⟨⟨Z381,Z3267,Z381,Z381⟩,⟨Z1185,Z3867,Z1185,Z1185⟩,(R Z1948 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z575,Z3385,Z575,Z575⟩,(R u89 Z1369 89),Z2075,Z2745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2752,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z587,Z3395,Z587,Z587⟩,(R u89 Z1380 89),(R u41 Z2086 41)⟩,⟨⟨Z174,Z2983,Z174,Z174⟩,⟨Z744,Z3581,Z744,Z744⟩,(R u32 Z1560 32),Z2256⟩,⟨⟨Z277,Z3115,Z277,Z277⟩,⟨(R Z933 u81 81),Z3756,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1813 u97 97),Z2390⟩,⟨⟨Z390,Z3272,Z390,Z390⟩,⟨Z1190,Z3872,Z1190,Z1190⟩,Z1968,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z61,Z2804,Z61,Z61⟩,⟨Z621,Z3436,Z621,Z621⟩,Z1410,(R u105 Z2147 105)⟩,⟨⟨Z190,Z3008,Z190,Z190⟩,⟨Z775,Z3637,Z775,Z775⟩,(R Z1601 u96 96),Z2272⟩,⟨⟨Z302,Z3164,Z302,Z302⟩,⟨(R Z988 u81 81),Z3787,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1842,Z2425⟩,⟨⟨Z477,Z3295,Z477,Z477⟩,⟨(R u32 (R u24 Z1210 24) 32),Z3896,(R u32 (R u24 Z1210 24) 32),(R u32 (R u24 Z1210 24) 32)⟩,Z1997,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2828,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3462,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1459 25),Z2195⟩,⟨⟨(R u65 Z226 65),(R Z3051 u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z793 32),Z3670,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1749,Z2341⟩,⟨⟨Z329,Z3223,Z329,Z329⟩,⟨Z1042,Z3826,Z1042,Z1042⟩,Z1874,Z2465⟩,⟨⟨Z517,Z3322,Z517,Z517⟩,(R u89 Z1273 89),Z2021,Z2645⟩⟩,⟨⟨⟨Z146,(R (R (R Z2888 u88 88) u116 116) u118 118),Z146,Z146⟩,⟨(R u94 Z703 94),Z3525,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u94 Z1536 94),Z2231⟩,⟨⟨Z258,Z3090,Z258,Z258⟩,⟨(R Z828 u96 96),Z3704,(R Z828 u96 96),(R Z828 u96 96)⟩,Z1772,Z2372⟩,⟨⟨Z349,Z3254,Z349,Z349⟩,⟨(R u24 Z1111 24),Z3856,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1930,Z2483⟩,⟨⟨Z548,Z3342,Z548,Z548⟩,(R u89 Z1323 89),Z2064,Z2705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z593,Z3415,Z593,Z593⟩,Z1392,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z178,Z2987,Z178,Z178⟩,⟨Z748,Z3608,Z748,Z748⟩,Z1567,Z2260⟩,⟨⟨Z285,Z3125,Z285,Z285⟩,⟨Z955,Z3761,Z955,Z955⟩,Z1820,Z2397⟩,⟨⟨(R Z400 u88 88),Z3276,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1195 u88 88),Z3876,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z1974 u118 118),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z633,Z3443,Z633,Z633⟩,Z1414,(R u105 Z2151 105)⟩,⟨⟨Z194,(R Z3023 u57 57),Z194,Z194⟩,⟨(R u32 Z780 32),Z3647,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1613 32),(R u41 Z2293 41)⟩,⟨⟨Z308,(R Z3182 u30 30),Z308,Z308⟩,⟨(R u24 Z1008 24),Z3794,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1848,(R Z2429 u109 109)⟩,⟨⟨(R Z482 u9 9),Z3302,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 (R u24 Z1216 24) 32),Z3902,(R u32 (R u24 Z1216 24) 32),(R u32 (R u24 Z1216 24) 32)⟩,(R Z2001 u40 40),(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z113,Z2832,Z113,Z113⟩,⟨Z680,Z3467,Z680,Z680⟩,(R u25 Z1466 25),(R u105 Z2200 105)⟩,⟨⟨(R u65 Z233 65),Z3056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z804,Z3675,Z804,Z804⟩,Z1753,Z2345⟩,⟨⟨Z333,Z3228,Z333,Z333⟩,⟨(R Z1068 u17 17),Z3830,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1891,Z2469⟩,⟨⟨Z522,Z3326,Z522,Z522⟩,(R u25 Z1291 25),Z2025,Z2650⟩⟩,⟨⟨⟨Z152,(R (R (R Z2892 u88 88) u116 116) u118 118),Z152,Z152⟩,⟨(R u94 Z713 94),Z3545,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u94 Z1546 94),Z2235⟩,⟨⟨Z263,(R Z3099 u116 116),Z263,Z263⟩,⟨(R Z905 u17 17),Z3713,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1783,(R Z2376 u109 109)⟩,⟨⟨Z354,Z3260,Z354,Z354⟩,⟨(R u94 Z1129 94),Z3860,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1934,Z2487⟩,⟨⟨(R Z562 u73 73),Z3361,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1344 25),Z2068,(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2792,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z612,Z3422,Z612,Z612⟩,(R u32 Z1401 32),(R u41 Z2124 41)⟩,⟨⟨Z182,(R Z2994 u121 121),Z182,Z182⟩,⟨Z764,Z3615,Z764,Z764⟩,Z1593,Z2264⟩,⟨⟨Z289,Z3135,Z289,Z289⟩,⟨(R Z962 u17 17),Z3765,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1828,Z2401⟩,⟨⟨(R Z405 u88 88),(R u32 Z3280 32),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1199 u88 88),Z3880,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1989,Z2575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z640 u9 9),Z3449,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1430,Z2170⟩,⟨⟨(R u1 Z201 1),Z3032,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z785 32),Z3653,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u32 (R Z1629 u30 30) 32),Z2329⟩,⟨⟨Z316,(R u94 Z3191 94),Z316,Z316⟩,⟨Z1023,Z3813,Z1023,Z1023⟩,(R Z1865 u116 116),(R Z2456 u40 40)⟩,⟨⟨Z497,(R Z3313 u96 96),Z497,Z497⟩,⟨(R u24 Z1220 24),Z3909,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z2006,Z2634⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2839,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z693,Z3500,Z693,Z693⟩,(R u94 (R u89 Z1479 89) 94),(R u105 Z2210 105)⟩,⟨⟨Z244,Z3067,Z244,Z244⟩,⟨Z810,Z3683,Z810,Z810⟩,Z1757,Z2349⟩,⟨⟨Z340,Z3232,Z340,Z340⟩,⟨Z1076,Z3843,Z1076,Z1076⟩,Z1901,Z2475⟩,⟨⟨(R Z533 u9 9),Z3332,(R Z533 u9 9),(R Z533 u9 9)⟩,(R Z1314 u30 30),Z2029,(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z157,Z2959,Z157,Z157⟩,⟨Z735,Z3553,Z735,Z735⟩,(R (R u94 Z1550 94) u96 96),Z2239⟩,⟨⟨Z267,(R Z3103 u116 116),Z267,Z267⟩,⟨Z920,Z3724,Z920,Z920⟩,Z1796,(R Z2380 u109 109)⟩,⟨⟨(R u24 Z367 24),Z3264,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u24 Z1156 24),Z3864,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1944,(R u113 Z2506 113)⟩,⟨⟨Z568,Z3375,Z568,Z568⟩,(R u25 Z1355 25),Z2072,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2797,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z616,Z3430,Z616,Z616⟩,(R u32 Z1406 32),Z2143⟩,⟨⟨Z186,Z3004,Z186,Z186⟩,⟨Z771,Z3619,Z771,Z771⟩,Z1597,Z2268⟩,⟨⟨Z295,(R (R Z3156 u109 109) u121 121),Z295,Z295⟩,⟨Z970,Z3773,Z970,Z970⟩,Z1838,Z2415⟩,⟨⟨Z472,(R u32 Z3284 32),Z472,Z472⟩,⟨(R u32 (R u24 Z1206 24) 32),Z3884,(R u32 (R u24 Z1206 24) 32),(R u32 (R u24 Z1206 24) 32)⟩,Z1993,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z647,Z3455,Z647,Z647⟩,Z1440,(R u41 Z2183 41)⟩,⟨⟨(R u1 Z212 1),Z3043,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z789 32),Z3660,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1725,Z2337⟩,⟨⟨Z320,(R u94 Z3203 94),Z320,Z320⟩,⟨(R (R Z1038 u88 88) u116 116),Z3820,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z1869 u116 116),(R Z2460 u40 40)⟩,⟨⟨(R Z508 u73 73),Z3318,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u25 Z1257 25),Z3915,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z2017,Z2639⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u24 Z2853 24),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z697 u30 30),Z3515,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u89 Z1490 89),Z2223⟩,⟨⟨Z251,Z3074,Z251,Z251⟩,⟨Z818,Z3697,Z818,Z818⟩,(R Z1763 u97 97),Z2368⟩,⟨⟨Z344,Z3236,Z344,Z344⟩,⟨Z1084,Z3849,Z1084,Z1084⟩,(R (R Z1922 u97 97) u109 109),Z2479⟩,⟨⟨Z544,Z3337,Z544,Z544⟩,(R u94 (R u89 Z1319 89) 94),Z2060,(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z162,Z2964,Z162,Z162⟩,⟨Z739,Z3560,Z739,Z739⟩,(R u32 Z1556 32),Z2243⟩,⟨⟨Z272,Z3108,Z272,Z272⟩,⟨Z924,Z3738,Z924,Z924⟩,Z1801,Z2386⟩,⟨⟨Z383,(R u32 Z3268 32),Z383,Z383⟩,⟨Z1186,Z3868,Z1186,Z1186⟩,(R Z1950 u40 40),Z2522⟩,⟨⟨Z577,Z3388,Z577,Z577⟩,(R u89 Z1370 89),Z2076,Z2746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2753,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z588,Z3399,Z588,Z588⟩,(R u89 Z1381 89),(R u41 Z2090 41)⟩,⟨⟨Z175,Z2984,Z175,Z175⟩,⟨Z745,Z3582,Z745,Z745⟩,(R u32 Z1561 32),Z2257⟩,⟨⟨Z281,Z3119,Z281,Z281⟩,⟨(R Z934 u81 81),Z3758,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1815 u97 97),Z2391⟩,⟨⟨Z392,(R u32 Z3273 32),Z392,Z392⟩,⟨Z1191,Z3873,Z1191,Z1191⟩,(R Z1971 u118 118),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z622,Z3437,Z622,Z622⟩,(R u32 Z1411 32),(R u105 Z2148 105)⟩,⟨⟨Z191,Z3009,Z191,Z191⟩,⟨Z776,Z3639,Z776,Z776⟩,(R Z1602 u96 96),(R u41 Z2282 41)⟩,⟨⟨Z304,Z3179,Z304,Z304⟩,⟨Z989,Z3789,Z989,Z989⟩,(R Z1843 u40 40),Z2426⟩,⟨⟨Z478,Z3296,Z478,Z478⟩,⟨(R u24 Z1211 24),Z3897,(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R Z1998 u40 40),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z671,Z3463,Z671,Z671⟩,(R u25 Z1460 25),(R u105 Z2197 105)⟩,⟨⟨(R u65 Z227 65),Z3052,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z794 32),Z3671,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1750,Z2342⟩,⟨⟨Z330,Z3224,Z330,Z330⟩,⟨(R Z1063 u17 17),Z3827,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1875,Z2466⟩,⟨⟨Z518,Z3323,Z518,Z518⟩,(R u89 Z1277 89),Z2022,Z2646⟩⟩,⟨⟨⟨Z148,(R (R (R Z2889 u88 88) u116 116) u118 118),Z148,Z148⟩,⟨(R u94 Z707 94),Z3528,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1543 94),Z2232⟩,⟨⟨Z260,Z3091,Z260,Z260⟩,⟨(R Z829 u96 96),Z3706,(R Z829 u96 96),(R Z829 u96 96)⟩,Z1773,Z2373⟩,⟨⟨Z351,Z3255,Z351,Z351⟩,⟨(R Z1120 u30 30),Z3857,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1931,Z2484⟩,⟨⟨Z555,Z3343,Z555,Z555⟩,(R u89 Z1324 89),Z2065,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2787,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z599,Z3417,Z599,Z599⟩,Z1394,Z2117⟩,⟨⟨Z179,Z2988,Z179,Z179⟩,⟨Z749,Z3610,Z749,Z749⟩,Z1568,Z2261⟩,⟨⟨Z286,(R Z3130 u57 57),Z286,Z286⟩,⟨Z956,Z3762,Z956,Z956⟩,Z1821,Z2398⟩,⟨⟨(R Z402 u88 88),(R u32 Z3277 32),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1196 u88 88),Z3877,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z1975 u118 118),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z634,Z3445,Z634,Z634⟩,Z1418,(R u105 Z2152 105)⟩,⟨⟨(R u1 Z195 1),(R Z3025 u57 57),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z781,Z3649,Z781,Z781⟩,(R u32 (R u24 Z1614 24) 32),(R u41 Z2294 41)⟩,⟨⟨Z309,(R Z3184 u30 30),Z309,Z309⟩,⟨Z1013,Z3801,Z1013,Z1013⟩,Z1857,(R Z2431 u109 109)⟩,⟨⟨(R Z483 u9 9),Z3304,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u24 Z1217 24),Z3903,(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R Z2002 u40 40),(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2833,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z682,Z3488,Z682,Z682⟩,(R Z1471 u30 30),(R u105 Z2207 105)⟩,⟨⟨(R u65 Z237 65),Z3061,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z805,Z3679,Z805,Z805⟩,Z1754,Z2346⟩,⟨⟨Z334,Z3229,Z334,Z334⟩,⟨Z1070,Z3831,Z1070,Z1070⟩,(R Z1896 u33 33),Z2470⟩,⟨⟨Z529,Z3327,Z529,Z529⟩,(R u25 Z1292 25),Z2026,Z2651⟩⟩,⟨⟨⟨Z154,Z2946,Z154,Z154⟩,⟨(R u94 Z714 94),Z3546,(R u94 Z714 94),(R u94 Z714 94)⟩,(R (R u94 Z1547 94) u96 96),Z2236⟩,⟨⟨Z264,(R Z3100 u116 116),Z264,Z264⟩,⟨(R Z906 u17 17),Z3716,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1784,(R Z2377 u109 109)⟩,⟨⟨(R u24 Z356 24),Z3261,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u94 Z1138 94),Z3861,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1941,(R u49 Z2490 49)⟩,⟨⟨(R Z564 u73 73),Z3365,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1345 25),Z2069,(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z613,Z3424,Z613,Z613⟩,Z1402,(R u41 Z2125 41)⟩,⟨⟨Z183,(R Z2995 u121 121),Z183,Z183⟩,⟨Z765,Z3616,Z765,Z765⟩,Z1594,Z2265⟩,⟨⟨Z290,Z3140,Z290,Z290⟩,⟨Z967,Z3767,Z967,Z967⟩,Z1832,Z2402⟩,⟨⟨Z459,Z3281,Z459,Z459⟩,⟨Z1200,Z3881,Z1200,Z1200⟩,Z1990,(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z643 u9 9),Z3451,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1434,(R u41 Z2171 41)⟩,⟨⟨(R u1 Z205 1),Z3034,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z786,Z3654,Z786,Z786⟩,Z1712,Z2331⟩,⟨⟨Z317,(R u94 Z3194 94),Z317,Z317⟩,⟨Z1029,Z3814,Z1029,Z1029⟩,Z1866,(R Z2457 u40 40)⟩,⟨⟨Z498,(R Z3314 u96 96),Z498,Z498⟩,⟨(R u32 (R u24 Z1221 24) 32),Z3910,(R u32 (R u24 Z1221 24) 32),(R u32 (R u24 Z1221 24) 32)⟩,Z2014,Z2636⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2840,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z694 u30 30),Z3503,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u94 (R u89 Z1480 89) 94),(R u105 Z2211 105)⟩,⟨⟨Z247,Z3068,Z247,Z247⟩,⟨Z812,Z3684,Z812,Z812⟩,(R Z1760 u97 97),Z2351⟩,⟨⟨Z341,Z3233,Z341,Z341⟩,⟨Z1078,Z3845,Z1078,Z1078⟩,Z1907,Z2476⟩,⟨⟨(R Z536 u9 9),Z3333,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u94 (R u89 Z1315 89) 94),Z2057,(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z159,Z2961,Z159,Z159⟩,⟨Z736,Z3555,Z736,Z736⟩,(R (R u94 Z1552 94) u96 96),Z2240⟩,⟨⟨Z268,(R Z3104 u116 116),Z268,Z268⟩,⟨Z921,Z3726,Z921,Z921⟩,Z1797,Z2382⟩,⟨⟨(R Z375 u40 40),Z3265,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u24 Z1157 24),Z3865,(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R Z1945 u40 40),(R u113 Z2507 113)⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,(R u25 Z1357 25),Z2073,Z2743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z617,Z3432,Z617,Z617⟩,(R u32 Z1407 32),(R u105 Z2144 105)⟩,⟨⟨Z187,Z3005,Z187,Z187⟩,⟨Z772,Z3620,Z772,Z772⟩,Z1598,Z2269⟩,⟨⟨Z297,(R (R Z3157 u109 109) u121 121),Z297,Z297⟩,⟨Z971,Z3774,Z971,Z971⟩,(R Z1839 u40 40),Z2416⟩,⟨⟨Z473,Z3291,Z473,Z473⟩,⟨(R u24 Z1207 24),Z3885,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1994,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2822,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z658,Z3456,Z658,Z658⟩,(R Z1441 u96 96),(R u41 Z2184 41)⟩,⟨⟨Z218,Z3044,Z218,Z218⟩,⟨Z790,Z3665,Z790,Z790⟩,Z1727,Z2338⟩,⟨⟨Z321,(R Z3205 u118 118),Z321,Z321⟩,⟨(R Z1039 u116 116),Z3821,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1870 u116 116),(R Z2461 u40 40)⟩,⟨⟨(R Z509 u73 73),Z3319,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u25 Z1261 25),Z3916,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z2018,Z2640⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2861 u40 40),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z698,Z3521,Z698,Z698⟩,(R u89 Z1492 89),Z2228⟩,⟨⟨Z255,Z3075,Z255,Z255⟩,⟨Z821,Z3699,Z821,Z821⟩,Z1765,Z2369⟩,⟨⟨Z345,Z3245,Z345,Z345⟩,⟨(R Z1093 u81 81),Z3852,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1923 u97 97) u109 109),Z2480⟩,⟨⟨Z545,Z3339,Z545,Z545⟩,(R u94 (R u89 Z1320 89) 94),Z2061,(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z165,Z2965,Z165,Z165⟩,⟨Z740,Z3561,Z740,Z740⟩,(R u32 Z1557 32),Z2247⟩,⟨⟨Z273,Z3109,Z273,Z273⟩,⟨Z925,Z3739,Z925,Z925⟩,Z1808,Z2387⟩,⟨⟨Z384,Z3269,Z384,Z384⟩,⟨Z1187,Z3869,Z1187,Z1187⟩,Z1955,(R u49 Z2524 49)⟩,⟨⟨Z579,Z3392,Z579,Z579⟩,(R u89 Z1371 89),Z2077,Z2748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2754,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z590,Z3412,Z590,Z590⟩,(R u89 Z1382 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z176,Z2985,Z176,Z176⟩,⟨Z746,Z3589,Z746,Z746⟩,(R u32 Z1562 32),Z2258⟩,⟨⟨Z283,Z3120,Z283,Z283⟩,⟨Z936,Z3759,Z936,Z936⟩,(R Z1817 u97 97),Z2392⟩,⟨⟨Z394,(R u32 Z3274 32),Z394,Z394⟩,⟨Z1192,Z3874,Z1192,Z1192⟩,Z1972,(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2807,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z627,Z3439,Z627,Z627⟩,(R u32 Z1412 32),(R u105 Z2149 105)⟩,⟨⟨Z192,Z3016,Z192,Z192⟩,⟨Z777,Z3641,Z777,Z777⟩,(R u32 (R u24 Z1611 24) 32),(R u41 Z2283 41)⟩,⟨⟨Z305,(R Z3180 u30 30),Z305,Z305⟩,⟨(R u24 Z1006 24),Z3792,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R Z1844 u40 40),Z2427⟩,⟨⟨(R Z480 u9 9),Z3298,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 (R u24 Z1212 24) 32),Z3898,(R u32 (R u24 Z1212 24) 32),(R u32 (R u24 Z1212 24) 32)⟩,(R Z1999 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z676,Z3464,Z676,Z676⟩,(R u25 Z1464 25),(R u105 Z2198 105)⟩,⟨⟨(R u65 Z231 65),Z3054,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z796 32),Z3672,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1751,Z2343⟩,⟨⟨Z331,Z3226,Z331,Z331⟩,⟨(R Z1065 u17 17),Z3828,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1880,Z2467⟩,⟨⟨Z519,Z3324,Z519,Z519⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2023,Z2647⟩⟩,⟨⟨⟨Z150,(R (R Z2890 u88 88) u118 118),Z150,Z150⟩,⟨(R u94 Z709 94),Z3536,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u94 Z1544 94),Z2233⟩,⟨⟨Z261,Z3094,Z261,Z261⟩,⟨Z883,Z3708,Z883,Z883⟩,Z1775,Z2374⟩,⟨⟨Z352,Z3258,Z352,Z352⟩,⟨(R u94 Z1126 94),Z3858,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1932,Z2485⟩,⟨⟨Z556,Z3345,Z556,Z556⟩,Z1341,Z2066,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2789,Z35,Z35⟩,⟨Z604,Z3418,Z604,Z604⟩,(R u32 Z1399 32),(R u41 Z2121 41)⟩,⟨⟨Z180,Z2989,Z180,Z180⟩,⟨Z760,Z3613,Z760,Z760⟩,Z1573,Z2262⟩,⟨⟨Z287,(R Z3131 u57 57),Z287,Z287⟩,⟨(R Z957 u17 17),Z3763,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1822,Z2399⟩,⟨⟨(R Z403 u88 88),Z3278,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1197 u88 88),Z3878,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R Z1976 u118 118),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2815,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z638,Z3446,Z638,Z638⟩,Z1428,(R u105 Z2153 105)⟩,⟨⟨(R u1 Z199 1),Z3030,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z783 32),Z3651,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u32 (R u24 Z1623 24) 32),(R u41 Z2295 41)⟩,⟨⟨Z310,(R u94 Z3188 94),Z310,Z310⟩,⟨Z1017,Z3803,Z1017,Z1017⟩,Z1859,(R Z2434 u109 109)⟩,⟨⟨(R Z484 u9 9),Z3307,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 (R u24 Z1218 24) 32),Z3907,(R u32 (R u24 Z1218 24) 32),(R u32 (R u24 Z1218 24) 32)⟩,Z2003,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2834,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z689,Z3493,Z689,Z689⟩,(R u94 (R u89 Z1474 89) 94),(R u105 Z2208 105)⟩,⟨⟨(R u65 Z238 65),Z3062,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z807,Z3680,Z807,Z807⟩,Z1755,Z2347⟩,⟨⟨Z335,Z3230,Z335,Z335⟩,⟨Z1071,Z3832,Z1071,Z1071⟩,(R Z1897 u33 33),Z2471⟩,⟨⟨Z530,Z3328,Z530,Z530⟩,(R u25 Z1296 25),Z2027,Z2652⟩⟩,⟨⟨⟨Z155,Z2957,Z155,Z155⟩,⟨Z719,Z3548,Z719,Z719⟩,(R (R u94 Z1548 94) u96 96),Z2237⟩,⟨⟨Z265,Z3101,Z265,Z265⟩,⟨(R Z907 u17 17),Z3719,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1789 u33 33),(R Z2378 u109 109)⟩,⟨⟨(R u24 Z359 24),Z3262,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1144 u88 88) u118 118),Z3862,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1942,(R u49 Z2491 49)⟩,⟨⟨Z565,Z3366,Z565,Z565⟩,(R u25 Z1353 25),Z2070,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z614,Z3427,Z614,Z614⟩,Z1404,(R u41 Z2126 41)⟩,⟨⟨Z184,(R Z2997 u121 121),Z184,Z184⟩,⟨Z768,Z3617,Z768,Z768⟩,Z1595,Z2266⟩,⟨⟨Z292,Z3146,Z292,Z292⟩,⟨Z968,Z3769,Z968,Z968⟩,Z1833,Z2413⟩,⟨⟨Z470,(R u32 Z3282 32),Z470,Z470⟩,⟨(R u32 (R u24 Z1203 24) 32),Z3882,(R u32 (R u24 Z1203 24) 32),(R u32 (R u24 Z1203 24) 32)⟩,Z1991,(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z87,Z2819,Z87,Z87⟩,⟨(R Z644 u9 9),Z3452,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1435,(R u41 Z2173 41)⟩,⟨⟨(R u1 Z207 1),Z3035,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z787 32),Z3656,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1723,Z2332⟩,⟨⟨Z318,(R u94 Z3197 94),Z318,Z318⟩,⟨(R Z1036 u88 88),Z3817,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1867 u116 116),Z2458⟩,⟨⟨Z501,(R Z3316 u96 96),Z501,Z501⟩,⟨(R u24 Z1224 24),Z3911,(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z2015,Z2637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u24 Z2844 24),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z695 u30 30),Z3505,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u89 Z1484 89),(R u105 Z2212 105)⟩,⟨⟨Z249,Z3072,Z249,Z249⟩,⟨Z814,Z3686,Z814,Z814⟩,(R Z1761 u97 97),Z2366⟩,⟨⟨Z342,Z3234,Z342,Z342⟩,⟨Z1082,Z3847,Z1082,Z1082⟩,Z1913,Z2477⟩,⟨⟨(R Z538 u9 9),Z3334,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1316 89),Z2058,(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z160,Z2962,Z160,Z160⟩,⟨Z737,Z3557,Z737,Z737⟩,Z1553,Z2241⟩,⟨⟨Z269,Z3105,Z269,Z269⟩,⟨Z922,Z3733,Z922,Z922⟩,Z1798,Z2384⟩,⟨⟨Z380,Z3266,Z380,Z380⟩,⟨Z1174,Z3866,Z1174,Z1174⟩,(R Z1946 u40 40),(R u113 Z2511 113)⟩,⟨⟨Z573,Z3378,Z573,Z573⟩,(R u89 Z1368 89),Z2074,Z2744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2802,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z618,Z3433,Z618,Z618⟩,Z1408,(R u105 Z2145 105)⟩,⟨⟨Z188,Z3006,Z188,Z188⟩,⟨Z773,Z3632,Z773,Z773⟩,Z1599,Z2270⟩,⟨⟨Z299,Z3158,Z299,Z299⟩,⟨Z972,Z3776,Z972,Z972⟩,(R Z1840 u40 40),Z2417⟩,⟨⟨Z475,Z3292,Z475,Z475⟩,⟨(R u24 Z1208 24),Z3886,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1995,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z667 u73 73) u109 109),Z3458,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R Z1443 u96 96),(R u41 Z2185 41)⟩,⟨⟨(R u65 Z221 65),Z3045,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z791 32),Z3666,(R u32 Z791 32),(R u32 Z791 32)⟩,(R Z1736 u33 33),Z2339⟩,⟨⟨Z323,Z3211,Z323,Z323⟩,⟨(R (R Z1040 u88 88) u116 116),Z3822,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z1871,Z2463⟩,⟨⟨(R Z510 u73 73),Z3320,(R Z510 u73 73),(R Z510 u73 73)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2019,Z2642⟩⟩,⟨⟨⟨Z139,Z2874,Z139,Z139⟩,⟨(R u94 Z700 94),Z3522,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u94 Z1534 94),Z2229⟩,⟨⟨Z256,Z3077,Z256,Z256⟩,⟨(R Z826 u96 96),Z3701,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1770,Z2370⟩,⟨⟨Z346,Z3246,Z346,Z346⟩,⟨(R Z1094 u81 81),Z3854,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1924,Z2481⟩,⟨⟨Z546,Z3340,Z546,Z546⟩,(R u94 (R u89 Z1321 89) 94),Z2062,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z172,(R Z2970 u57 57),Z172,Z172⟩,⟨Z741,Z3564,Z741,Z741⟩,(R u32 Z1558 32),Z2254⟩,⟨⟨Z275,Z3113,Z275,Z275⟩,⟨Z928,Z3742,Z928,Z928⟩,Z1809,Z2388⟩,⟨⟨Z386,Z3270,Z386,Z386⟩,⟨Z1188,Z3870,Z1188,Z1188⟩,Z1957,(R u49 Z2525 49)⟩,⟨⟨Z581,Z3393,Z581,Z581⟩,(R u89 Z1378 89),Z2078,Z2749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
