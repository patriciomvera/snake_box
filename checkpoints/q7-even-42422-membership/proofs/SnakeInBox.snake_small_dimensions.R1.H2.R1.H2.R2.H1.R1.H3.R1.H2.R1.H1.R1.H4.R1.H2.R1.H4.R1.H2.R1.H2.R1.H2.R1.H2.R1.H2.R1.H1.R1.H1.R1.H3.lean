import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s688615 : Store4 := (node (node (node (node (node (lf 141837671120900) (lf 129204227498123) (lf 7584096273) (lf 115457138711701987074490430)) (node (lf 11476787339) (lf 16443220149) (lf 14832853147) (lf 3391773)) (node (lf 9731932296) (lf 139100906021021) (lf 194620672491620) (lf 1638472)) (node (lf 1286173) (lf 963883583378350214) (lf 131407411798191) (lf 1286173))) (node (node (lf 13221798021) (lf 105015105904783) (lf 14832803989) (lf 70927023611969)) (node (lf 95117487743115) (lf 16577388695) (lf 139103322218715) (lf 3440961)) (node (lf 954862087250813060) (lf 69823350956079) (lf 15503777959) (lf 954862087250813060)) (node (lf 17044242358287) (lf 120410416455883) (lf 2023543) (lf 17044242358287))) (node (node (lf 40133852274697) (lf 4362461225) (lf 1777753) (lf 141304224686305)) (node (lf 7527046286980775231620) (lf 106115288703145) (lf 69825498701903) (lf 3408225)) (node (lf 48929945346069) (lf 9371810785588751548574) (lf 16980517099) (lf 48929945346069)) (node (lf 999903581552459918) (lf 990904631520952460) (lf 113643749955257345633878072) (lf 999903581552459918))) (node (node (lf 110511187435657) (lf 11216124835160998084624) (lf 123709622493337) (lf 3350935)) (node (lf 96217938911371) (lf 12819325099) (lf 140202699579599) (lf 3187075)) (node (lf 17044376608779) (lf 125907840344261) (lf 1957999) (lf 17044376608779)) (node (lf 1035927981128999046) (lf 5302231057) (lf 1144052860663316666) (lf 1035927981128999046)))) (node (node (node (lf 9262121092) (lf 11068316684945203691532) (lf 1794261) (lf 9445881521099197104318)) (node (lf 7453250302387237781643) (lf 9002857885867424645268) (lf 14698504347) (lf 3522847)) (node (lf 46731190542357) (lf 106115557073053) (lf 15705358564) (lf 1966192)) (node (lf 33537051025421) (lf 57729259986953) (lf 9372022478413690945710) (lf 33537051025421))) (node (node (lf 9597689991) (lf 131404458746023) (lf 9003002018649834291348) (lf 70926621089857)) (node (lf 112711552835723) (lf 66524279136281) (lf 123709890928845) (lf 3391821)) (node (lf 47830836387863) (lf 106115691405487) (lf 66527500738633) (lf 47830836387863)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 140204444672231) (lf 10551960965571011592206))) (node (node (lf 92918464454791) (lf 7583834159) (lf 66526963769417) (lf 141303956250817)) (node (lf 25840603750407) (lf 106115288604825) (lf 69825364418591) (lf 3539297)) (node (lf 10330573028832560971784) (lf 11806492703664705601592) (lf 15772262573) (lf 10330573028832560971784)) (node (lf 95119098552453) (lf 131406606491847) (lf 1153058410315284696) (lf 95119098552453))) (node (node (lf 7379382255801213173892) (lf 1499317) (lf 123709622395033) (lf 3547567)) (node (lf 113810124955783) (lf 16845856923) (lf 9371950412022486253726) (lf 3539325)) (node (lf 10404224882845128286218) (lf 125907571875973) (lf 69826438094895) (lf 10404224882845128286218)) (node (lf 101716168335497) (lf 7584096335) (lf 114852675792889672658288700) (lf 101716168335497)))) (node (node (node (lf 10000343173) (lf 11611234445) (lf 5973385237) (lf 70927023841393)) (node (lf 42333143965709) (lf 12819308727) (lf 68725718605853) (lf 3227955)) (node (lf 10182981059645284720644) (lf 139100905971885) (lf 1876133) (lf 10182981059645284720644)) (node (lf 10478164998020038557708) (lf 119310502109321) (lf 2007157) (lf 10478164998020038557708))) (node (node (lf 10134610055) (lf 1071961176664260774) (lf 14967054551) (lf 141304358969569)) (node (lf 95118293082253) (lf 66524816023577) (lf 139103322218653) (lf 3293523)) (node (lf 118208171548823) (lf 106115691372703) (lf 108807456308923179341512744) (lf 118208171548823)) (node (lf 105014032031887) (lf 1679437) (lf 136905775308983) (lf 105014032031887))) (node (node (lf 110512261111943) (lf 7583670313) (lf 123709622509769) (lf 3162371)) (node (lf 96216999387275) (lf 9150418326558640242840) (lf 123710025162959) (lf 3178857)) (node (lf 119307280507017) (lf 141300197728441) (lf 16980517069) (lf 119307280507017)) (node (lf 1026919682631049348) (lf 1071978770998051014) (lf 1153058410315055288) (lf 1026919682631049348))) (node (node (lf 7379454317793767399556) (lf 1482805) (lf 9150562459341049888920) (lf 3178773)) (node (lf 7600842271574514024582) (lf 35738221912093) (lf 141302345490653) (lf 1179664)) (node (lf 102815008792731) (lf 1630279) (lf 132507192090799) (lf 102815008792731)) (node (lf 828755251310133384) (lf 7583932489) (lf 17249050813) (lf 828755251310133384)))) (node (node (node (lf 11074117765) (lf 846771849111306380) (lf 16443449557) (lf 70927023808609)) (node (lf 42334217805837) (lf 12819292327) (lf 51132995575837) (lf 3522871)) (node (lf 99516071190661) (lf 9298010295745849426076) (lf 16577847527) (lf 99516071190661)) (node (lf 990895282651873428) (lf 118760746303624) (lf 139104664461493) (lf 990895282651873428))) (node (node (lf 22541666164743) (lf 3154485289) (lf 16577716439) (lf 141304358772929)) (node (lf 112711552835717) (lf 136902151184567) (lf 9298167940976811344076) (lf 3539287)) (node (lf 963870386419851398) (lf 140200686117023) (lf 16846282987) (lf 963870386419851398)) (node (lf 122608365592727) (lf 13758980237) (lf 2039929) (lf 122608365592727))) (node (node (lf 92919001325701) (lf 4362412049) (lf 119311441666201) (lf 3260675)) (node (lf 113809185431687) (lf 94905178124558541550600218) (lf 123710025097375) (lf 3424633)) (node (lf 972878684850667668) (lf 140750441922744) (lf 15369609389) (lf 972878684850667668)) (node (lf 127005875314855) (lf 1071978770998018190) (lf 69827377979483) (lf 127005875314855))) (node (node (lf 10403029131) (lf 12416622757) (lf 104576584825608357357895706) (lf 3424537)) (node (lf 79724123619464) (lf 106115557187757) (lf 140752589668572) (lf 1376296)) (node (lf 102815008776331) (lf 127007486189767) (lf 140203907735759) (lf 102815008776331)) (node (lf 32438613270539) (lf 7583932433) (lf 9445872513900345000124) (lf 32438613270539))))) (node (node (node (node (lf 1106053) (lf 1053944578930204810) (lf 745557) (lf 9445881521099734106334)) (node (lf 13624270987) (lf 12148056213) (lf 14967070923) (lf 3522845)) (node (lf 1220629) (lf 106115557138605) (lf 1892581) (lf 1671244)) (node (lf 15944730714125) (lf 1035945575462789254) (lf 131407143362735) (lf 15944730714125))) (node (node (lf 1105927) (lf 131404458746027) (lf 16443416773) (lf 70926889590881)) (node (lf 112709673787531) (lf 9076653869361651826838) (lf 123709890977949) (lf 3506497)) (node (lf 954862087519248516) (lf 69823350956063) (lf 1108016365720617126) (lf 954862087519248516)) (node (lf 34636696870935) (lf 129206509478091) (lf 69827109511271) (lf 34636696870935))) (node (node (lf 40134926016521) (lf 3154452497) (lf 53332287348761) (lf 141304224686273)) (node (lf 1171471) (lf 106115288703129) (lf 53332689936415) (lf 3440993)) (node (lf 48932092846101) (lf 9371810785588751483038) (lf 16175161549) (lf 48932092846101)) (node (lf 999903581552427150) (lf 1695823) (lf 136905775325369) (lf 999903581552427150))) (node (node (lf 110512261177481) (lf 483381) (lf 119311307448473) (lf 3416479)) (node (lf 113810124955787) (lf 12819325083) (lf 122609976598687) (lf 3375485)) (node (lf 32437673631771) (lf 112713432342661) (lf 69826572574799) (lf 32437673631771)) (node (lf 1035927981531652230) (lf 6510207049) (lf 1135045110511911098) (lf 1035927981531652230)))) (node (node (node (lf 1089541) (lf 95119232770189) (lf 1794263) (lf 9445881518900173848766)) (node (lf 1155085) (lf 1499191) (lf 16846119067) (lf 3391789)) (node (lf 46732801155093) (lf 139101174472877) (lf 1876069) (lf 2031736)) (node (lf 33537050976269) (lf 119310502125765) (lf 1974385) (lf 33537050976269))) (node (node (lf 10134560903) (lf 131403384938639) (lf 1761367) (lf 70926620958785)) (node (lf 86321394720901) (lf 66524279119897) (lf 139103322218709) (lf 3162451)) (node (lf 47832447000599) (lf 106115691405471) (lf 66527500738601) (lf 47832447000599)) (node (lf 10551960982613777399822) (lf 1053962173398221003) (lf 140204444672215) (lf 10551960982613777399822))) (node (node (lf 110510650499207) (lf 7583686673) (lf 53332287234073) (lf 141303956119745)) (node (lf 43432789794823) (lf 136902151184553) (lf 69825364353055) (lf 3162467)) (node (lf 101715094462613) (lf 106115691421881) (lf 16980517093) (lf 101715094462613)) (node (lf 125905692598437) (lf 122609439662223) (lf 1153058410315284664) (lf 125905692598437))) (node (node (lf 7379454313395251101828) (lf 1532085) (lf 136904298930329) (lf 3383707)) (node (lf 113811198697607) (lf 9224227824150619963546) (lf 1843297) (lf 3359103)) (node (lf 10404368998033204142090) (lf 1026932878649892996) (lf 110620845065368920025317422) (lf 10404368998033204142090)) (node (lf 101716168319113) (lf 6510206993) (lf 14020102025499227422780) (lf 101716168319113)))) (node (node (node (lf 11074084997) (lf 12684992677) (lf 7852433429) (lf 70927023841377)) (node (lf 42334217707533) (lf 12416639143) (lf 68725987057741) (lf 3277107)) (node (lf 10182981059645553156100) (lf 139100905971869) (lf 16443547813) (lf 10182981059645553156100)) (node (lf 103914386186389) (lf 118760746303684) (lf 68727597867109) (lf 103914386186389))) (node (node (lf 11208351879) (lf 1071952929991475342) (lf 14564384967) (lf 141304358969537)) (node (lf 112710479126669) (lf 66524279021593) (lf 121510330736797) (lf 3342675)) (node (lf 118209782161559) (lf 140200686117047) (lf 1958123) (lf 118209782161559)) (node (lf 122606218076303) (lf 12249052438445024641036) (lf 140204310192311) (lf 122606218076303))) (node (node (lf 84122371432581) (lf 4362444817) (lf 136904298930391) (lf 3187075)) (node (lf 113809185431691) (lf 1531963) (lf 140202833862871) (lf 3162479)) (node (lf 119309428007063) (lf 106115624304824) (lf 16980517037) (lf 119309428007063)) (node (lf 100617059377319) (lf 999912930287337614) (lf 1153058410180837560) (lf 100617059377319))) (node (node (lf 1138699) (lf 3825639445) (lf 1794139) (lf 3227925)) (node (lf 1187857) (lf 68723839311901) (lf 141302345490649) (lf 1245208)) (node (lf 120407194837147) (lf 47834058006599) (lf 140203907735783) (lf 120407194837147)) (node (lf 101166412513416) (lf 5167980561) (lf 141304224522429) (lf 101166412513416)))) (node (node (node (lf 13221601413) (lf 1433647) (lf 14564368533) (lf 70927023808577)) (node (lf 80999653353768227677749252) (lf 12819292311) (lf 68725718556701) (lf 3359035)) (node (lf 117108257235077) (lf 1564735) (lf 16040911047) (lf 117108257235077)) (node (lf 990895282651873420) (lf 118760746287240) (lf 1135043461982748852) (lf 990895282651873420))) (node (node (lf 40133852209159) (lf 4362461229) (lf 14967038103) (lf 141304224751857)) (node (lf 112711552966797) (lf 101717107875993) (lf 9298154428528259072156) (lf 3391835)) (node (lf 1253401) (lf 105015911243935) (lf 16040943819) (lf 1253401)) (node (lf 855771350710796430) (lf 14832738501) (lf 66528440393833) (lf 855771350710796430))) (node (node (lf 110511187370117) (lf 7583834153) (lf 136903762043033) (lf 3285391)) (node (lf 96217938927759) (lf 12819341499) (lf 140202833862815) (lf 3449251)) (node (lf 972878684850667656) (lf 140750441906360) (lf 1135039063197843628) (lf 972878684850667656)) (node (lf 127004935774343) (lf 5302231113) (lf 69827377979451) (lf 127004935774343))) (node (node (lf 11476770955) (lf 16443187381) (lf 14967087323) (lf 3522841)) (node (lf 79724123619464) (lf 106115557187741) (lf 140752589668568) (lf 1409068)) (node (lf 120409073901723) (lf 113812943986823) (lf 140203907735727) (lf 120409073901723)) (node (lf 102816082665643) (lf 7584096329) (lf 2089087) (lf 102816082665643))))) (node (node (node (node (lf 1138821) (lf 1053944579064422538) (lf 185823505596500) (lf 9445881521099734106302)) (node (lf 11476885643) (lf 16443154597) (lf 16846151899) (lf 3359007)) (node (lf 15944596496389) (lf 106115557138589) (lf 1925349) (lf 1687630)) (node (lf 33537051025429) (lf 1035945575865442438) (lf 140203773255855) (lf 33537051025429))) (node (node (lf 4764803079) (lf 131403384971407) (lf 14295802005) (lf 70926889590849)) (node (lf 95118293049483) (lf 1515577) (lf 121510733389981) (lf 3522881)) (node (lf 17044108140551) (lf 69823216672799) (lf 66527500755017) (lf 17044108140551)) (node (lf 52228882915351) (lf 113813212455051) (lf 69827109511255) (lf 52228882915351))) (node (node (lf 40134926082057) (lf 7583686697) (lf 66526426882073) (lf 141304224555201)) (node (lf 25840603750411) (lf 136902151184565) (lf 69825498701855) (lf 3490145)) (node (lf 10330573011789929414664) (lf 9371806279240076607646) (lf 16175161517) (lf 10330573011789929414664)) (node (lf 1351717) (lf 113813078204559) (lf 136905641107641) (lf 1351717))) (node (node (lf 110512261243017) (lf 483383) (lf 136903762026649) (lf 3449251)) (node (lf 113811198697611) (lf 16845889723) (lf 140202699514015) (lf 3391869)) (node (lf 50029859676187) (lf 125908377215173) (lf 69826572574767) (lf 50029859676187)) (node (lf 1384489) (lf 7583948873) (lf 2072701) (lf 1384489)))) (node (node (node (lf 1409392645) (lf 11611234469) (lf 14631485652) (lf 2105473)) (node (lf 42333143932939) (lf 4228325431) (lf 1810525) (lf 3178801)) (node (lf 10182836931263069331460) (lf 139101174472861) (lf 2007269) (lf 2064508)) (node (lf 10478164980977407000588) (lf 110514274869385) (lf 17248952559) (lf 10478164980977407000588))) (node (node (lf 11208302727) (lf 131404458745999) (lf 6376071255) (lf 141304359002305)) (node (lf 95117487743109) (lf 35737953443865) (lf 123709890928797) (lf 3227987)) (node (lf 47830836371463) (lf 140200686117051) (lf 66528037642281) (lf 47830836371463)) (node (lf 10551960982613777367054) (lf 1053962173263995018) (lf 140204444672183) (lf 10551960982613777367054))) (node (node (lf 92919001325703) (lf 4362444841) (lf 66526963769369) (lf 141303419248833)) (node (lf 43433863667727) (lf 136902151184537) (lf 123710025195727) (lf 3260771)) (node (lf 119307280507029) (lf 141300197744829) (lf 16175112397) (lf 119307280507029)) (node (lf 99517145063557) (lf 131405532684431) (lf 9445854497302812229816) (lf 99517145063557))) (node (node (lf 7379454317793297612932) (lf 1532087) (lf 136903761928345) (lf 3178765)) (node (lf 113811198828687) (lf 1548349) (lf 12987084341976450695256) (lf 3383707)) (node (lf 10404369013426366930954) (lf 1026937276696404100) (lf 140203907735787) (lf 10404369013426366930954)) (node (lf 101166412513444) (lf 7583948817) (lf 14020102025498824769596) (lf 101166412513444)))) (node (node (node (lf 13221568645) (lf 11611185293) (lf 14832836821) (lf 70927023841345)) (node (lf 24740957888517) (lf 12416639127) (lf 53332555702301) (lf 3309875)) (node (lf 99516339658901) (lf 139100905906333) (lf 1892455) (lf 99516339658901)) (node (lf 846763051944411276) (lf 110514207752328) (lf 68727597867093) (lf 846763051944411276))) (node (node (lf 13355835527) (lf 1071961176664260750) (lf 16577667287) (lf 141304358904033)) (node (lf 112711552868493) (lf 106115288719529) (lf 139103053717661) (lf 3359063)) (node (lf 118209782210711) (lf 106115691307167) (lf 1925323) (lf 118209782210711)) (node (lf 105014031999119) (lf 13758980293) (lf 1144050661371592886) (lf 105014031999119))) (node (node (lf 92918464454789) (lf 7583834157) (lf 123709622509721) (lf 3227907)) (node (lf 87420906365063) (lf 4228341787) (lf 123710025162911) (lf 3285391)) (node (lf 828746454143238280) (lf 1153027620231151800) (lf 16174915757) (lf 828746454143238280)) (node (lf 96218610196615) (lf 1071970524325265550) (lf 2056315) (lf 96218610196615))) (node (node (lf 1812045835) (lf 7852171285) (lf 6376087579) (lf 3277077)) (node (lf 139277) (lf 68723570810909) (lf 141302345474265) (lf 1277980)) (node (lf 102814874558603) (lf 47833655336967) (lf 132507192058063) (lf 102814874558603)) (node (lf 101166412497032) (lf 7584096333) (lf 16980549821) (lf 101166412497032)))) (node (node (node (lf 11074183301) (lf 96218744414351) (lf 14832804037) (lf 70927023743073)) (node (lf 81000833945388945089052676) (lf 16577454263) (lf 68725718491165) (lf 3375425)) (node (lf 117108525670533) (lf 35738356211743) (lf 16040911015) (lf 117108525670533)) (node (lf 990895282651824268) (lf 1663051) (lf 1135043461982617780) (lf 990895282651824268))) (node (node (lf 22541666164741) (lf 3154485265) (lf 14430036119) (lf 141304224751841)) (node (lf 6346382602072256233604) (lf 136901614297257) (lf 1826911) (lf 3318163)) (node (lf 13745439023113) (lf 105015642808479) (lf 16040943787) (lf 13745439023113)) (node (lf 999886538786652302) (lf 13758931085) (lf 66528306077785) (lf 999886538786652302))) (node (node (lf 110512261111941) (lf 7583637521) (lf 123709622493385) (lf 3293443)) (node (lf 113810124972175) (lf 12685107355) (lf 140202699612367) (lf 3506553)) (node (lf 972878684850651272) (lf 1613893) (lf 1135035764260307116) (lf 972878684850651272)) (node (lf 127005875364007) (lf 6510207053) (lf 140204713140459) (lf 127005875364007))) (node (node (lf 13624254603) (lf 12685058213) (lf 14832853195) (lf 3162395)) (node (lf 9731948684) (lf 139101174472891) (lf 140752589652184) (lf 1425454)) (node (lf 981886983818403978) (lf 127007083520135) (lf 132507191861423) (lf 981886983818403978)) (node (lf 96218878664843) (lf 6510157841) (lf 115457138711704186634616894) (lf 96218878664843))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 1761493) (lf 9445881521099733975230)) (node (lf 13624369291) (lf 16443154581) (lf 14967070875) (lf 3490079)) (node (lf 29139004497941) (lf 139101174472885) (lf 1925351) (lf 1835104)) (node (lf 51129237069845) (lf 1646665) (lf 9372026984762366017710) (lf 51129237069845))) (node (node (lf 4765048839) (lf 105015105872015) (lf 16443416725) (lf 70926889394241)) (node (lf 112710479093899) (lf 31339772715033) (lf 139103053766813) (lf 3547567)) (node (lf 30238650343447) (lf 69823216607263) (lf 66527500754985) (lf 30238650343447)) (node (lf 52231030431771) (lf 129207314800843) (lf 69827109511223) (lf 52231030431771))) (node (node (lf 84122371432583) (lf 4362461201) (lf 53332287332377) (lf 141303956250849)) (node (lf 43432789794827) (lf 136901614280873) (lf 69825364418639) (lf 3514795)) (node (lf 10330573028832560988168) (lf 1581121) (lf 16980467885) (lf 10330573028832560988168)) (node (lf 99517413531813) (lf 122609439694991) (lf 141303956054201) (lf 99517413531813))) (node (node (lf 6198790635083801870468) (lf 168229171806260) (lf 136904298930377) (lf 3514795)) (node (lf 96217938911367) (lf 12550758555) (lf 9371954918371161194654) (lf 3416479)) (node (lf 50031738740763) (lf 117111478853765) (lf 69826438291535) (lf 50031738740763)) (node (lf 57727112241161) (lf 5302198289) (lf 14020102025499227619420) (lf 57727112241161)))) (node (node (node (lf 9463472261) (lf 12684992683) (lf 1744981) (lf 70927023841401)) (node (lf 24740957921293) (lf 93696104730989123407757334) (lf 51133398229021) (lf 3162419)) (node (lf 10182981046451145187332) (lf 103915996946589) (lf 1876165) (lf 2080894)) (node (lf 10478164998020038606860) (lf 119310502125705) (lf 17181843694) (lf 10478164998020038606860))) (node (node (lf 13355786375) (lf 855780147877691534) (lf 103367511432038939215052822) (lf 141304358969585)) (node (lf 112709673787525) (lf 66524816023593) (lf 123709890863261) (lf 3277139)) (node (lf 100615985504407) (lf 106115691372719) (lf 66527500509225) (lf 100615985504407)) (node (lf 87421577519247) (lf 1053962173398212746) (lf 136905775440055) (lf 87421577519247))) (node (node (lf 110511187370119) (lf 3020234769) (lf 66526426767385) (lf 9482770506747171569856)) (node (lf 87420906365067) (lf 9150449853405433594008) (lf 123710025195679) (lf 3309923)) (node (lf 101715094462601) (lf 141300197744825) (lf 16175112365) (lf 101715094462601)) (node (lf 1026919682362613892) (lf 131406606491791) (lf 1121531563521802424) (lf 1026919682362613892))) (node (node (lf 7379454317793767399558) (lf 12483739828) (lf 9150593986187843240088) (lf 3244301)) (node (lf 6420178585566483398790) (lf 68723570860061) (lf 123710025212121) (lf 3441023)) (node (lf 87421711769739) (lf 1026937276964839556) (lf 132507192090831) (lf 87421711769739)) (node (lf 92919873962120) (lf 6510190665) (lf 139105067049149) (lf 92919873962120)))) (node (node (node (lf 10000375941) (lf 12684992653) (lf 14564368581) (lf 70927023808625)) (node (lf 42333143932933) (lf 16577405111) (lf 68725987057693) (lf 3326259)) (node (lf 117108525703317) (lf 9298023808194401697964) (lf 7047274567) (lf 117108525703317)) (node (lf 990878240020267148) (lf 972888033719779464) (lf 68727597867061) (lf 990878240020267148))) (node (node (lf 1122313) (lf 1071961176664227982) (lf 14564384919) (lf 141304358904001)) (node (lf 112710479093893) (lf 106115288719513) (lf 139103053652125) (lf 3424599)) (node (lf 963870386017198214) (lf 140200686117039) (lf 1925291) (lf 963870386017198214)) (node (lf 122606218043535) (lf 14832738507) (lf 1144050110474928310) (lf 122606218043535))) (node (node (lf 110510650499205) (lf 7583670289) (lf 136903762043081) (lf 3252619)) (node (lf 96216999387271) (lf 8254873627) (lf 140202833862863) (lf 3408249)) (node (lf 972861642219094152) (lf 140750441922748) (lf 16980418733) (lf 972861642219094152)) (node (lf 127005338443943) (lf 1071978770998050958) (lf 69827377979499) (lf 127005338443943))) (node (node (lf 9597722763) (lf 12685090997) (lf 8255135771) (lf 3408153)) (node (lf 79724190736521) (lf 68723570745373) (lf 123709958095064) (lf 1294366)) (node (lf 120409073885339) (lf 118211393167559) (lf 132507192058031) (lf 120409073885339)) (node (lf 1400875) (lf 6510190609) (lf 139104664395965) (lf 1400875)))) (node (node (node (lf 13221666949) (lf 131403384971431) (lf 16443482325) (lf 70927023743041)) (node (lf 86321394720907) (lf 12282290327) (lf 123709890977997) (lf 3408193)) (node (lf 117110136348821) (lf 35738356146207) (lf 16577781959) (lf 117110136348821)) (node (lf 1302559) (lf 58829979623499) (lf 1135041811574325428) (lf 1302559))) (node (node (lf 40133852209157) (lf 7583686701) (lf 16577650839) (lf 141304224751809)) (node (lf 7526974222789667537028) (lf 136901614297241) (lf 53332690034719) (lf 3375457)) (node (lf 31337759301653) (lf 7084410014100092207262) (lf 16846250187) (lf 31337759301653)) (node (lf 999903581552459926) (lf 14832738445) (lf 113643749955258445145505848) (lf 999903581552459926))) (node (node (lf 92919001391241) (lf 7583834129) (lf 136904298930389) (lf 3326211)) (node (lf 113811198713999) (lf 16845873339) (lf 122610245034143) (lf 3539321)) (node (lf 1269787) (lf 117111747322053) (lf 1135039062795190444) (lf 1269787)) (node (lf 127005338427527) (lf 7583948877) (lf 139105067032763) (lf 127005338427527))) (node (node (lf 10403045515) (lf 12685058197) (lf 16846135515) (lf 3244315)) (node (lf 9731948680) (lf 103916399599773) (lf 843877) (lf 1572928)) (node (lf 981886983952621706) (lf 127007486173319) (lf 140203773485263) (lf 981886983952621706)) (node (lf 129204361732267) (lf 7583899665) (lf 115457138711704186097745982) (lf 129204361732267))))))
set_option maxRecDepth 524288 in
private def p688615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bec2078415083e12cc38187650ebe032c385856b81f21da2065c6270f66095408987090ce218bc329870f0b9e19443698753098a16842db80010dc6145433586850dd606b42fe86010192032c2eb856a8ecb189c2e9870b056211341a4869f0d46198c33386e50d8a17ac3a984ed0baa1c3c25e84c307ea182432ac7050af21c2223ac6f5061e1bec180870d02be1bdc3b2847b081a11d416a81690cfe195c32a8001004604dc3b5c76b03750c3e18782ff04dd1d960df81c101aa04da23ac7070c4e0bb4246875f08e9055638381030116060c37a815f032a0c0438686270de20bb40cb848d00ea0034379878701361db40cf833f08821054206847302aa0b540d3816d09da19f436086530cc619c4372810d04ea17b20aac1550ebf09cc13a83490ebe17b219fc15902ba00ac09c42718e0e1bfc081808b03061bd40af819506021c3431386f105da065c2468075001a0c6c16d826f04e20c3c37d87af04aa1c243b28407081612e41d8809d0cda19bc3c386530cae19f43398113080605ac0cf87b306820cfc07c87b78c5e1c2a3b2c1830206022c37a815f032e12340ca82ed0dfe0c0438687070c4e0c6c16d826f061e1bec12a87090f5e1bc43b2819f06820cfc3db862f0f6603e438547b988ee1d423dbc1030116060c37a815f032a0b6c137830f0df609c43788075001a05523d7c1030116060c37a815f032a0b6c137828104e20c6c38386ff06021c3431386f105da065c2468075001a1ebc203840b09720ec404e866d0cde1e1c32986570cfa19cc089840302d6067c3d98341067e03e438585ab0b951ebe081808b03061bd40af819505b609bc18786fb050209c418d87070dfe0c0438686270de20bb40cb848d00ea00343b2819f06820cfc3d7840d08f611f40aa87b301f21c2c2e987b509861c1406f858507ad1ed622084ed0d7e19ac34281ad0e77030c07e40f9856211341a486a10d46199433386790d8a051c276803709861cec07c47b3834a04fc0a087b1869213b435186c70d89055608186f3021a19c432986510002008c09c876102a91ebe0cf81030116060c37a815f032a0b6c137828104e20c6c180870d0c4e0bb40cb848d00ea00342078415022619c432986510cfa0004011813902b21bcc2e9870b05620d2434f86630dca17ac16b87ad88ee05b23d5c6db0cf11d96081808b03061bd40af819505b609bc18786fb04e20c6c180870d0de2065c03a800d0dee11d4206847308f605ac33e867f0ca6195c33686550eda000409d8023026e1dac0de44758e0e189c176848d0dea040c20784b302261c0c33886530cfa1d940b4816b05ae11d42f587a98dca198c34f86c10692050c27647a78ac21e6437e82370462034429b82028f4b134c303860b0a72178a3d1c70b0f431ce42b2479f8cd21ba22b2c5b10ba1158e08186f502be065418282fb04de065c25184ad081a1e74379842b061a1c3414582ed091a18e4326870f0e1203f43ca87530dc619ac37585ff0aca158c39d86fc8f3b0adc09987928e8b1bd425184ad081a10ac186870d060a0bec137828b05da1234081829b05220cbc199834d053a1bf438787930de61d1438587950f32183c2f585ff0dc61e6e37686ea8f3315842b287978b1e1c223cac5db08ee05b433f86570d221ab4133810b08091e4e22a81588f171c1c3c581008f231104224815d0f1f0184380478d8dce1b923c5c0610f130fbc38047878cda19bc32986570cfa19cc086810f04c61e16201816c8f07128c256840d026a13540df474d8e9a05a23c0c6630dca1d4a3bfc3e302021df602b87008ef70cc41ac47798c0e1c3a38dc71b0dc91dde218840c8ee704bc3b9804701aa055c21881bc8ee704bc3b98431037e06f414880cf02aa1dd602980088ee704bc0ac81570522014c0dd80cf00111dc615282af0eb205523b7c5b1057e116c2e6476d8de21bdc2f283470206022c0c186f502be06540cb8075001a027404d83b1040e1d943298671021a043c138840f062e12e416d847b03821dae06d876984761bf23b3c1f30df11d9610383b10de617941a3867d02d205ac1698473062e12e413b84150ec705743b0c05f049a1be23afc6e50dce1a7a3aec6630dca17aa3adc29104dd1d6602f86f88eaf1be402a87368eab095412f809a8ea717ac2f685db0bb209d43a8c4130e9f05b43a6c1130e9719f437086708e930c6c19186f701b6070a3a3c36307351d1639c85d08e870a5c14886068e830d5c1ad832b06620b14137473f89ae161406f83d88aaf086437d44ab8956128420643138aae1bea180c313060209ba39ec1550de51ce622987388e4b041408480010e4a101239dc0df0e091ce622f840c8e6f035c06880088e6b152c2a085088933164c2e0448f87360e641b083630a120df4004418d831a126424784048e6714cc1cd83990a1e1cc628d8508866f0cdc37e472f81be03ea396c4ed0c260f742a8c70d0aa21c0a395c7090e5315ec2c74727893e103238fc71f0b1d1c9635787238daa1962390c6030e1d1c7e29981f503e6144428e85088e3b0ad4160826e8e371b9c36047198ae6163a314c5710df90b1e34286ed0d7d0af616382bd04dd14b6314852d0b811176228845d08191c5e2a6870283b307640e3826e8e2b1be40eb86fc8e270d8c1e883a5001107c60f886f88e230f441ec80830759) (ReplayFast.packedGroup 6 0x1c3c38287430c1615fc2f1416d891a16c415c85d108820d64086c31b065e0ccc37e870f019213140d682c709d903e618a86f50206057c0ca830d0e1a0bb40cb848d0e0e103423984a50e060c741a880f90e16043422684430d82198c37285eb0bda0b5c2cb8750821b03e438581030de61e4422186c10cc61b942f585ed05ae165c0b6874b02190c7608186f502be0654186870d032e0c5420684a50e0611fc23d82fb060a09bc176848d0e0e0c74379844708ee1c2c226835906861d0c36087810e1d11de223847585720d62223c70d091a0a44199829d0e1e13143a986e50cc61b042768441089a0d362e8870a863b1bd4081815f032e1034252878b0e050c5637a810302be0654186870d060a0bec1768197091a1c1c204840f09661c0c18a831d069a03e4385844d08861b0433186e50bd617b416b859c888713b426283f50e1e18dc384434d84de1c34246835905720a5c385844d069a1b0433186e50bd61d4c2ea82d70e1e182425e8742869b0d0c27685e10bc612f429c860a863b1bd4081815f032e12cc381878b0de50c5637a830d0e1a105417d830504de0bb4246810305360a44199834d053a056438785d10de613143a9870b0dca11343b241358116060c3788075001a042c09a809c84c71b0433186e50bd617b416b859704cd04d637b870701fa03741ee870481f3192436940cb8de2040c04581830dea057c0ca81970e0e003437f80cb04d209b414582630e1a12d418a84b70be6129c2f785f70df61c0c2068135063a03e418d8323063e1c3c37e85b30c0a15ec12a8708863b18ac310870b0e1e16c42e5874308621722087c56d0a1103e608186f502be065c246819505da1bfc09a810f0f6603e418e82a5052e0d2435186670d8a0d0c220844d08231724385431d863a1a8c33386c50686110422684038ba61c2a1a1c4ed097a173c369431d86920ac438585b10b9503e60cf826d0dfe0a4414e85cb0e160ac422680f906920d0c35186670d8a13b425e84c307ea1954301410f8856040c37981330ede1c2c315877106921a8435186650cce1b64362831d05760a4437c8403021e19c432986ab080a12fc276844108921e3c0ab44038c56104420984ed0a5a12f42e78708863b056422c8788826b057c37b81350ed60cf43b442638dfe1bc4081808b03061bd40af819500ea00342f28317040e026c336866f0f0e042c32986570ca219f434786730002008c131831f0dfa03f406f87370efe1c12131c1030dea057c0cb848d032a0bb4313826302da099c23b827304ea0b3e167834884c7189c08186f502be06541768197091a098c16b8113088e104c2f486e50cc61a7c360834909da0ab426180fd02021be4382830181a609c602a800882d71c1438080fd0202034c09cc0570011032e37f81030116060c37a815f032a0bb40cb848d0e0e01d400683010e1a0c3c37d80cb054a09dc18b82d305b605ac09c8407081612e41d8809d04e21e1a167c6a50f3e17a209cc1030116060c37a815f032a0c041878277062e0b4c15286fb0e1a1bfc1768197091a01d4006813904e304ec1678627034e0c8c18f870f0dfa0954384862f0e51069e1a4875f0d3e198c37285eb0f7217b209cc19f03061bd4081808b02be065418786fb06021c3431386f105da065c2468075001a09c40d38139081a11cc0b6867d0ca619c4086810f04ea10442f6871b09d904e63798103081e105408786710ca61944000802302721d840ab427186921d7c34f810d0cc619c437286530bd619f43d6416b8206022c0c186f502be0654180870d0de2065c03a800d021602743b683b1027611d40aac407081612e2065c7070dfe040c04581830dea057c0ca83010e1a189c37882ed032e123403a800d04e2032c203840b09720ec404e866d0f0e194c33e868f0216055416a831d034e0c7c0b682670dfa11dc13a85e90dca198c36084ed089603f408081698e02015c39b415580ea00340c183b1013a19b4329865100021e1c085866f0cae19cc33e86f50206022c0af8195061e1bec180870d0c4e1bc41768197091a05a4385815502161e1c2d082550e1e18bc3844169824a15aa0aac1830dea040c045815f032a065c2468075001a1bd4180870d0c4e0bb43af85a102261c3c20185ab02da172c169828104dd042e33786570ce619b4329867d02d205ac13184030225032e0c186f50206022c0af81950e0e0c0438686270de20bb40cb848d00ea00340aa813b08ea032c16a8323063a069c387874f081a11cc0b6867f0cae1a44356826704ea042c2f684050dca110c3b2c6630d8213b23a7c627091a1bd42078415083e12cc38186090e16174c31786d387ea1c22304c44d09da1b0433186e50bd617b42cec4770b2e1d3a065c1030dea057c0cb8195027611d418786fb0e0e0c04386862705da1234065840d08e61d7c12a87090b3a1684387862f0e160ac41a4869f0cc61b942f585ed05ae16543a745a18c4e1d4c26287a88b3b040c37a815f032e12340ca82ed06021c343838627061e1bec09d847501961034252870304aa1c2423f847b0f66173c3da86f506021c3417687650b420a042ce45cf898a130c38787050af218222d0c2ed0dea0c04386830f0df6095438487650ba20a042cf85030b6e18242bd87688197040c37a815f032e12340ca82ed06021c3431387b3061e)) (q (ReplayFast.packedGroup 6 0xa2c099870f0f2a042c37b82fb061203f4132870509961d142ff835905261e9a132c0df09a21bf416f8799028e06942ff41438e720ae42b24133897216cc0a1411382be1bd40818197032a12fc08586f7095a128c206879d0de60a2c139811305aa04cc32586390e161c3c08080fd056600a437c8055001218342b184cb01a61c12099c2a502be1bd40818197032a12fc08586f7095a128c206879d0de61e8438582b30df20d643a283330e1e132c382810101fa0124180410b86621e0a07cc5f10e19026e099810302be060c37a80f50dfe026c07c82650e160b1c3068075001a022c0cb8195091a128c25884af095a0bb43868703081a024c21586fb061e0a2c13a8167059e1c3c31a810a84eb060c37a81030116057c0ca809b01ea065c257870301261bec18784b10e1a0bb407c848d0dfe099438582c70c1a01d400686f70f060c6c1a4869f0cc61b9413a41338206057c0c186f501ea1bfc04d808b0de6065c0ca84a3095e12b4381840d01261bec18781330f260aec08642c781160a9415886f3032e065425184af095a13d4381840d02b2024c099830f0df5099607c809b0dfe03d4323810a81f31bfc07a81830dea057c081808b04ca03e215fc543096909960cb8195094612c4256870d081a1854312870f04ca1c2a156c6fd058e163a0d3c5450a1104f609483490d3a1a8433586650d0a19e40d6842d028d042e12f870881f303e437b810b01361bfc07a81830dea01d40af800d0206022c0cb8195091a128c25884af095a0bb4206870d0e0610ac04986fb061e0a2c0b3813d0e1e0b3c1528342827b060c37a81030116057c0ca809b01ea065c257870301261bec18784ad0946103421584b10e1a0bb424680f90dee042c37f8075001a09942d981430e160c6c15881a681f3026c37f80f503061bd40af81030116065c0ca84af0e06024c37d830f01f21e0a085c09b0dfe03d40c186f500ea057c006810301161bcc0cb8195091a128c25884af095a0bb4206870d0e0610ac04986fb061e04cc3c982a5057e0a5c148870b0f06050c31286f70e1e0c8c0d3409b8dfe03d40c18075001a022c378813d0c1a0c5c04d810b0e1e0c8c16b82b1055a1c2c37c86470e12040407e824900aa1cdc37e42d783061bd407a81030116057c0cb84ad0946103421584b10e1a0654176848d00ea00340d3410b82061bd40af81970c1a12b4251840d085612c4386819505da123431886350e161c2415881a7063e1bf412d81010eae03f204dc18301161bc403a800d0dee042c04d823b01fa036c37e42758bda17ac13a841305ae1d3218bc1030116060c37a815f01ea1bc40cb84f509e2183425684a3081a10ac258870d032a0bb42468075001a1bcc3c3809b062e1bdc25b870f0646069c1528762896f003403a81830f0e03d431a87550e110c5e3b981310f2606fc13b82db04dd04f637f813d062d0d0e15887a285bf110427d42658e7216ac2e88143028309dc16d875a827b03d40c186f50206022c0af819709621c3425684a3081a04f430a86250e1e1c2c269873909f504f607a86f103061bd4081808b02be065c258870d032a0bb42468075001a04f438582b102820994387832306921e0434f426581ea060c37a81030116057c0cb84ad0946103421584b10e1a0654176848d00ea003426984fb086a050c18d81a786921a7c33186e504ca069a0a1c4d30c0e0b7c3d2414183061bd407a81030116057c0cb84b10e1a12b4251840d032a0bb42468075001a1bdc26a84fb086e06fc18d8349034e1a7c16b875c827b1bd4081815f032e12b4251840d085612c4386819505da123439c84fb097a135426984390dee1c3c191873b0ba20a941a4869d028219ac09e84b682830c8c0a0869d0d4219ac33286850cf206b4146813f02ce0b3a0a0c14302820d0c1a445398dda1a1218bc1830dea03d4081808b02be065c25884ad094610340ca848d00ea0034379878708aa026c10384fb0e1a0bb437f810309aa134c21d86f70e1e1e4c30a8323054a09dc0d382d3062d14b637c81d30df913862a2826288ef11dc38244b9865a0ccc137426584ca12e2261c56f0aea142225fc2fb060a09ba146c127035a0a340a344b985ae059c2f444b78d0a06b225ac54d0a110b3e1918795059d129e12086fc821f15cc08744778af2163a223c5530df5044e133868f0d22194c32b86710cfe1e14089416784ea104c08986710ca61a3c355826702ce1012221c6750e46000207ac0f500450d0e35181ad0cce1a1a18ec4e10af20f4218ac4050ce21b8435542c78aee15c4131c54f0a1105b62bb85710a1105ae03286f8826b172c21a85d2821b096437c40f9867a032e12386fc813b19a435240238206022c0c186f502be065438380cb061a0bec182870d04de008c30686230c261c2c38782b906660d62011c1830dea040c045815f032a032c17d830504de0a2c186870d0de20bb40cb848d0e0e01d40068135062a03e420584b90762027433687870ca619443478001004604340b5870b089a098c27684c509861c3c382810101fa18dc069870900120fec3be416b82061bd40af8195061a1c341768197091a192431987090e1e13143a986e50cc61b04276844b07d205aa086c125081609bc246816d0e1611340868359054a0ad414b86f90072051c33c86650d8613b425e84c50986) (ReplayFast.packedGroup 6 0x1c141e986f10c6a1c3c1d5870102ea0a8404880e50195024637a86410e1a193437f82f30de2024424e81b30c1a0d2434f86630d02064408186e50d52102422e86350e1e191c385840f09ee12f41f385450a9e17b4284859106f210a41ea835d073a0eca1f3c5610986142c0b442a186360c8c19086f70dfa038c2be82a087570a2c38283ab07a7024c1e5c0a101a603f2145c5550e060f841ed828b0de10cee1a4869f0cc61b942f585ed0b2605a426382c6812f001419d408d812e023400042c78bae176416343ab87e61bc21b5c2b50ef50d9619884b68677001c03441d38812074c3808555061f1c0c0c982ff87b61c1216ac2410dfd0af620286af0daa049432c800085770d6c1ac830309710a7e2fc870c84c7153c087410d821a1bc2107c51b0725080603e8008817708dc37e40a5800a001c036408786f21382037c6fd06760b52035c06f014a1bc404380bb0e0601ac0ffc3f30e0101ae035840903a7117427e41b184660f540ff83ac80d701bc0358087001e002401680a50de2158c37e82110b1a08ca0acc0cb0de1021e035815902ea021c380417580ba0144004411d84661bf2043c0870e0a01bc05283e70de1021e037806b081204740c980870b1a0f5c2aa8174810f1364043411d82b201bc0358409006e040c08b841b023a1bcc0048555005a00bc0288701034e06c427e81b38c9a191c37f82b10e1506c626c86f7014a1bc40c9860d0c9a191c31a86ff0e161c3c22781490cf2199435083230692091c17686fd033615f42138232834f0f4c1ec853b0759064e2c7854f0985056603780a500d6047c0ac8117023a1094038851f001105d62a283ac82b301bc05286f90de215940ce411f881211742308070814b02c407e406f80d60af420480290012005400780110852117423080a5032e06740d881b3061e0c2437f806f00aa036c25386f880df00a4378806f09f2032c0e9858d041e08c2052c06b005200240088409001e021e0cb819d05fe05fa035c409080e0014052806b010e03f40cb809b01a6106c2bc4087814a01ac08f8007000a1bc40348159010d05be2c985ec82b3102422e8407032e13f427b84250c9a18d41c986ff079613a407080ca823f045c0cb4087800e001403480870402098c0528005000e01a404381fd0dfa01ac204845d02b2146c08f839282b31bc42b1858e810f102422e806b014a0224043811f884a065a043c555072615142a783ab06f21422035c0a502ea01ac187826f023e0672035c0a5010e01fc07e8085000e001415e840902b201ac22e816f053e0d94033842903d6064c10c406b800e001403482bb00d505662aa80a500fe03f40438085000e001415e840902b211740b7829f00ce0d94214839303260de410c81cb034d0d961b2838d09860f5214fc40908ba021c03f82bd022e13f4214838d0b1a0f520acc007000a0af4034806b08c2045c0ac8429053e0dac0e581ec82df05bc20484070af313f431a857189d213da15ec419057a191c27e456b8b1e1514398451f805e0e4a213c2e702fd01c6038800300dd0af615e8427033a0a0428f42658a02099400041698c360d240b4856e8ac7193412386fe8847144c14286470c82166a15ec563001e0294004802f01621064211856b057a003c0528009005a08540f642bd8ac6003c0528009005e00a401680b10832108c15e856a8adf17fc30085d70bb215b62d285a3058d0af6213856f0ada02c4378827b0ae20af428f45718dfe032c0fd822e8adb09ec2138291061e15b4137456f8c9a0c241ab871d0adb0b8c0cc456b872601c22b1c00f014a002405886f1009a158a2b2c3090ac9158e37c85630c9a159612c86fe8ac7106427e455385c615361ab86fe8a3f154c2a7859a89eb003c0044059809a016400444d382b21bca163c4050a020b1c35744b785f20c0c13744b588ea0c1c17e826f0e3a1dea23ac35b06ae0cac38e4443866211d2216c39b07261724017851f0709104e26c870486870b0c137433d865605c40df405b81fa04040678092809f013c02d8008863f155438143178d2e101433086b2862b196c34982668603182c387427584ea099a04dc0cf01350b5e00086610cbd0b5619e826e859f099c2808693058f1b5436642a183fa08d2145c0630e0109d600087230d2509ce11a86fc83af075c2844271854204da132c65d0d7a1b3a0d2c237046a074c0fd826e830716ac38741698f361a7209cc70302721bea088c4430221050e18a811082731554384407580ea011c080413383fe1bf2089c71f0e11042e1e9870481ab011c3ba409b81aa0022049c04904e101d607e8101019e1dd2006c00d0206022c0af807503061bd407a809b032e065424684a3096212bc25682ed061212fc206870d0e061bec145879d0856024c37986f102161bdc0b381130266183432586390bda1c2c38780fd02021b9401b86630cee04e40b48562827300dc01481a50996051c382844f01a604e438041338dea040c0af819709621c3425684a3081a065425f830502661c3c0a1870b0c1e040c37a815f032e128c2588195060a12fc256840d02861c2c099870f02161bdc3ce86f30e1a0bb424685ed0dc61b9433586630dd619dc07e8101006e09940b4c1a3064e051c37e844f02d1099608186f502be065c25184b1032a0c1425f84ad081a1c34215879d0de6))) (q (q (ReplayFast.packedGroup 6 0x1c221b0c70306c21c021dec3bd0e0512ae38187050e261c021afc70306be1c021b3c3670e010d8e38183630e010da61b4870083eb07d437c44a98b9a1c2a0aec15d0de5056e0ad86f28227044c37c435386a61bfa1acc3590dfd129e2e5870a872f0e5c3804395872a1c021cdc39b0e010e661cc870087270e4c380431386261c321adc35b0dfd0d561aa86fe871b0e3438040518e02014437c40638e021bc403186f881ef03dc37841eb83d61be20a8c1510de5018638086f100c21bca252c77d0de1014e37880530de50176380805d0df10196032870080ab1be402a86f080931bc402486f880cf079409d80f300cd01c60f2813b01e60e1c038406981e604ec1c38068875b0ec41d643af87860eba1dac3b50e050ee61dc8702874b1c0c1d287048183081c0c083b1018102f60c0820701e602f2077c21b033e03cc07741c183821bda0e1c1c30ded03fe07f86f087af0f5c382436f87620dba091c1810245048609d812086db0e1c1b644578e02115c38544538e0e114c38541318dee04c437943098dfe1bec18486f486171c3437f830b0df502c605886f4816b1c0c37880b50df502e637d80b90e0502b637880ad0df5127e1e185fb033e13a2078c21b0786067c07840fd81fa1bc207dc0fb0de1040608086f088d31c2c37b87410dfd02de38180b70de902a638180a90df5028e38180a30de102be38180af0de1118638b870888ab1544384443b8e161ce438343bf877e1c0a1dbc3b70e050eee1dd8702885b1bd438684b10e0d10a638684ab0e0d109e381849f0e0d108e38184b30de9107e38184a50de9107638186f5095e1c1a20dc70509a21c1a209c4ef0e0d103e27585fb033e139a1f3c6f709be1c121e9c6f709c61c121e5c7050e1e139437b41b7836e1bda1d5c7070e1e136c37b43a98e0e104c37b43818dee135438343658dee133c383435789fa1c1a1a3c4f70e0d0d0e27d8706868317940c083b109750cee2f285fb068e13ac2dc864e83431c2c38786330dfd063637f870b0c961c1a0a2c65d0d6200040828145025206840c6432d8b02160c28440b18de202c437d431f8bda17ac2cb85db04cd0c5e2df86c3061f1b6c36c42ff88c2115420642d588d21bca150c4fb09fa1344255428b858a0ae413742898b2a164c2b642638a921bea0abc1570de508de2f585ed0bb617640f9c5950b2e07ca11ac07709e908ce2548726843313e427d849f08b907fe08080af013603fa0f9c31704cd06ee0dd81c1087604da0eec1fb065208c20d4c6bf0d8619ac33286850cf206a407a814483af00a4040800883a707cc0f6801303a1073e28381dd046208dc040820283670adc1a1406b80d61bda0acc3f707de1e3c378413d83761bda03ac1c7051101b615d871d05f20cb41ab406b81aa028403a405f86b60d941ac4057857212da026c06b00be015c380804d09520c3a035c1590de2015c380804d09521c0c04983cb05fd017e02f86f302b21bc402b8701009a12b42548703080e12ac386848d081e1024306864d0c8e18d427881b30dfe1c2c387806b01fa003c050806d005e069c17f406b8de61c0422786f90a5e1bd41798703006e030c09e86f706460d2435086650db216fc2d1806a827b037417f406b864604f40eb834880bf0564378804d082a017c06a80530df2028403580fd0e6e034c37e81cf0c9a0b520e7c409080e13ec0b584e8837f08642a78279039d06f60de86f6836306fc37b416b84c6163a0b4c64d09f5056602684a90e06015c0ff408784b2091c37c86fd01ca05d202bc04d082a107402b8705010e0e4a08fc66302be1a040c7405780ae1bc402684a907c21c0a032c16b0de5015e026804b00ae018400486f307961c1408f864d0366019208fc0a100d60f2c2038409082a107408f84e909f5019637f84ad0dea101c255870d05e6107420a841f081e0f0c08f870f00ca1c2c323842c823f18d42c7820f070a0e4a032c625014201ac37b848d00ca132c191816909fe0cea035c0cf01f9019605085690dfa034407e404d80d6013403280fc821b04a4222814681970b1c2f54065809a0194382800f016a0284381800900960562026c1d30c9a1bfc026810c817f020c004409180ea1bda035c02900ca1c140e9864d0dfe013437c806b0c6a102420385550a8a153c2c68703012202fc0d8811f002a032a0d8c40908ba05661ed8700823f00a437f8409080e10a400880cb801215c406780e102b102fe32085090052193437f86350c8e108c2cd826904d60a042da821901020814004821d0a460e0402b81b08123003c03b80f7017d01960e9864d0dfe191c02686f90c820194048802900120054009800f0022153c2a2811f0852166c14080cb0431047e37c811f01be129a0ebc69f0cc61b942f685eb0b260b1a065c26b040a037c0d840918aaa024437e857d00ca074c32686ff009a1be420480cb0012003c07e81b184b21bc2065c02d005e06c2048c1d30c9a1bfc02682410df101960e9864d0dfe013437c8635081215542538007000a15f407281fd046a08cc14c81e10a06141c290871107aa136403e834104d60b6c0e78218809b074c32686ff05161c141e986f101221bcc0328059009a091c37e80e50afa07f420382a1019608cc1d4854f03ad0a861c185210aea08ca065c3d50afa032a048c31f03a601ac32686ff0516) (ReplayFast.packedGroup 6 0x1bea103c7090ad61bea036c6ff0e1e1be403686fa80d71bc4379806b0df5064e38486fb03261c120b5c70f0e1205ac37d41e58df61bfc15d870e839f1bf410381ce837f1c2437d81e5037d017e37d86ff00be1bda1b5c6ff0dee0dac37c44758dfe1bdc23a86f8809f1c0402786f283a7081c0e986f883ff1bdc38181ff0de106ce37981b30dfd016637980590df105660ac86f2841f083c38042338e0608cc38340a583ca0e1c09d80a484331c0c38382190e01069637d86fd034a1be2049c6f101261be206ac6f101aa1bca02dc6f10df2016c37b40918de602443784271827609c219fc7050de21cbc37e409b8de2026c37b419f8de6067c19f431d8e121c3c18e8704857f1c2415f87028b331c0c3a3870089731bfc25c870e897f1bd425f86fe8b1f1c3c2f287a50e0d0b7e16f87068b1b1c3c39586fc855b1c2415686fa88ef1c2423b870e826b04d4385458b8efe1bc22c4c6fd0e921bc207ac4eb01e9055627583b10bca0552011c4eb0045160e38285830df915ce38485730e1d15de38485770df9161e31487088b0b1c342ee870e8b0316bc385457f8e1e16a438541718dea05c437b41738dea05cc37b457d8b321c320d7c1af0ded08be11786fc8af71c2c2d6870e860b1bfc18286f482ff067c0bf411b82361bca08bc6f3022e1bd208ac6f5022a1bca08cc1190de504be379812f0ded0f361e6870487930f2438243798e020de4382418383061c2a2bcc7050dfa161438745758b8a1c2a2b8c5c30e150ade37f82b70de50b2637986ff05921be2161c6f305861bfa0a7c14f0de50b1638582c50dfd0ae638582b90dfd052e0a586f282a7054c37942cd8e161bcc16686fe86231c3418886fa86071bec18186fe860f1c3418386fe861b1c3437a830d0dfd0bee37a82fb0dfd11b6380870b08da1bca0e5c6fb03961be20f6c1ed0df107be0f786f8838f1be40e386fa83931bec0e486f8839b073437c42c18df20b0437f42b58dfe0ad437c45658df21c7437f45638de61d6437842cb8e161be416586fe8abf1c2438c870e86fb0df4380437f86fe1c12025c70100961bc2023c6f3008e1bc20bcc1790ded0f161e28704879f0f3c38240d18dfa034437840d78dfa035c37840d98e0a036437840d38e0a034c37840eb8e0a03ac37e40e58dfa039438240cf8de2033c37b40e18dfa038437b40e78dfa039c37b40e98e0a03a437b40e38dee038c38240db8dee1bf406d86f0895b1c1c25686f488c71c0423186f288cb1c2c23286f289af1c1c38784d70e090dde38283770e010e9e1d3870487471c141d18702878f0f1c382437b8e020dec38240df8e0a1bf406f86f08abb1c142ba87088ab7195438745598e0a1c242be86fc81db1c1437e80ed0ded037638286f101ba1bda251c70709461bd21d0c70307421c1226ec70f09ba1c12266c705099a1c1a1e0c3c10e0513e627c870685ab1c0416a8706829b053437944598de61164380445b8de6116c38544518e0e1144380445d8e021174383439187221c021c7c38f0e0111ae385870708d61bca22fc70708be1c2a1c5c38b0e01119e380870708ce1c2a237c13b09d616e423745558b8e1c2a2a8c6fb0ab21c0a131c2630e05153e39987008a9717d438645478df6151c386420d841a1bea109c2130df5150e38485430e05150638485410e191526384854b0e191516384854f0df514ee38485450df502ce37a870301661bc2108c2110df5082e10586fa842f085c37d4215842a1bea050c6fb01421bc2055c6f501561bc204fc6f5013e1bc2053c703014e1bd2250c70d09421c1a223c709088e1c32279c4f30e0d14be2c6870886a30d4437f451f8e121edc387450b8e161c3431e870689ff1c2c38486490dfd13f6384870b0c8e1c1a27dc7090e1618ec38644f78e161c3431f86fe89eb1bfc387862d0e1913c6384870d0c861bfa277c7090e1e18dc37f44e98e121c3c31a870689cf1c2438386410e19139637f870d0c8a1c1a271c6ff0e0e193438444e18dfe1c1c31c870e88e316e41c3813b08e1074610381d089bf1bf439b86f0878717ec2db4383870e0e0a1c2c3c30709086e10d858b0bf6161a26dc7090e6a1c3226cc2070bca162c1d8855e89ab179410383b10ab913462f2859e87ab0f54382423184621bf20cec19d0de9123e380848f0e05133e1d887110e09131e2f285e28977086c1e185fb0b1106062f283b1040e162c2ad417d830205f20ccc1990de906560ca86f4832f065c37a419b83361bd2101c207040504ce09986fa844b089437e422384461bf20fec6fb03fa1bf2102c21b040908ae11586fc845308a437e421d843a1bf210fc21f0df907a60f486f883ab1bf40ea86f883c307940f041df83be1bf20ecc6f903b21bea0edc1db0df1078e10d81e2868b086c0cf85fb068904de09d8136863306042f2820706310b462dc81e502760b4217cc6fb05f21bfa0fdc6fd03f61bea17ec70d05fa1bfa259c5df0e1905de0bb86f482f705ec37b43338dfe0ccc387434b86961bfa110c2210df908b611686fc844f089c37e43298dfa0ca437f432f8dfe0cbc37e41b983721bda0dac1b50ded0d3e1a786fe86731bfc37b83390e1d0cde37f83370e1d0cd637f86f7066a1bf2198c6ff06621bda195c6ff06561bda1e8c3d10e090f661ec870489631c1c38786f10dfa1cfc38244af8e5a)) (q (ReplayFast.packedGroup 6 0x155c00981be869b055409c84ff06070f740c942c586060d6a0b9c36d058a13fc0aa817300bd0c0e15d83030b020d34253841909a105ce1b68173058b090c165417386da055429d85450a12152c27f82c502d61e5c28c834d094e117c0b9826b04d20c0c2fa42c589fe0b121b6c15509fe0c06166828b00ae0ca42a642cd86b60d6419782ba82ef0cd41ac415582ee055427f828707ba0a02162c3f707d60afc15cc55d0f2d0a1e0cf82be850315643cb417789fe0554140819f057e1e5c2ac83db02ed0a0615c8329065e0a2c28f419f8aee1e5a0c1c2c5097105560aa82bf08c2181411c84ff0f2e146428e84a7050a074a00fc3c1032e007c1b64155860204542a584ff059a05540c1846906b20cac18c82810b55060e16684ff050d055608a846b059a152c27f8183057210e41ad82db068a0c1414d829d02a9060e08a846b0a9613fc166835b06b20b6c18c826904fe0a041a2819f030612a2180c30108da08e42a584ff059611d43cb8359070e14cc195826f09aa09f428185a888db0c0408a854b09fe08f423681770aa6131c3cb853309aa140c28885a88aa7040407f80770182000c07844c7814a17e407e802901e105de2a584ff08ce1e5c1ab83430a6611ec26a83410a06143c203817688db0c0427f8797027614442a584ff0f2e15742fd446586ae0d0c25684a308b70e04206445788ae10ec25184cd09f1115e1ab8343095a128c20d840c88730ae419984b9097e0d56162835a85730d642a682b9097d0c0608a854b09fe1e5c29984d50a061434180845f0876128c1aa84f909761332180c3570686104423d84ad0872103208ac605022909ee34a826682ef0e4c1cd802f070904d606980d9001216740808011032904560bb827b026a0afc08a84ff060215ec28f430189fe0f0c14e835882ef09ec27f830102ee11041a6430189fe0c020bbc27b09fe05dc143c35b070e12fa0bbc54b0c2604d415f849309fe131427686c10dce0d6c37282ed02ed055625484d3022e05ca08ac54b09fe101c1438155059a100c1a6850d087e134408a84d282e714342684155850e152c0aa840709fe05cc145835b06b212fc14e834c86ab05cc145830186b60d6418284b8850f0fbc22b41778be617b20b9c26b05f6154c236413584f6152c27f85070a0613542f88301050e0d540b98605080e152c28184ff026a1344182835a82e7116c204841f02ee05cc2534177858a0a2c17d817688b7103420c8605094d0d5627f85710b210a1e180850309fe0b3422d8465081a107c0b98591094d05ce268828704d609a4182819906aa0d140b942e5881610c417243018ae613fc3cb42e58e420c0417284c68c070e5411a83c08be309ec2f845f5868a0d522f8c4ff0c0a0d342c8c5810a3f12fc1ad4177881a107c0bb846d8336066400b812084f7152c27f849708da180c283850309aa147c3cb86130aba146428d84c10b2213b42208411069a09ec268844b0be1164627f854b05ee1b0437386e50bda16442fa860584720b2a301c54b09fe1e5c29985090a2217ee11c85a9859613fc0f681f50b5209b4134829906320d522fcc00f018117de06c838288db152c27f82cd06b60d6416d8319050217d415f84ff059a100c1f7846c8beb129c28c87968be7164425345f186be0e4a2f7c15b0022134a2bac0e307ad152e27f84db0aea152c1ad433186560cc22a5c54b05fa0c1c253858104dd17a6186835a86630cc413744b3872612cc1cc45e582761e5a2bac28b05fa13fc16584470a9a08e419444b3802a0dba14fc57508761284259829e8bc7111c24981388547120c1ea422383aa07ec111856503da071c0e5826f054614222efc3290bbd17861ec83d509060eb22efc32f04dd177608e80bb05c2080a2e9c1fb041615940f84235805208d2289c1d30a2607b20ebc23103ae02ea2e8c02900110a8e28c876700560a8a2e7c1c70b9e09bc19483528b9f0cbc1a9420d8e2a07742b281ed03ba071c106826f065e08c20e6c30505f615940e9406986520cbc2b2826f0ece07b40e6817500b200a403445cd88da0e622e5c51d03c117261bd83988b8f153c3cb451f8a3e043e230810f0f2d17161ca8399082e0dba2e1c55b07b116e62ec85ea8b6f0f2c1ec45b58dce1a2a27dc4fb0f2d16ce2d185270b7d16c621e83848b5f1104224839a8b5b0d9417f45ab88d6100a2d4c02d03c50a1613d828503d916862a4816c8b3f1e5c28e84da899f102c21884ce8b3b027c05580088b3709dc13e81f08ad71c5426d4311896a0c4411d825304aa115426d87150aee09e4031879707de139a13cc1ef04f21d9a188c4b506220c4c2238547038e142412f82490e2a15ac04981ee8ad707f4050855689d705d40fa44c386f60f6225bc61b0b46180225ac25b049a111a221c71503d90ec62a6835b06521592196c705065a1bf217fc6f305fe1c1a150c7050e1a0a84383428b8e160a2c37f40578dfe1bec02b870a809b1c2437d804d0e0d06a627581a882db1c240b686fc870f1c2c37b84430dfd05a638486ff02d21c1a0bac70102ea1be219ec6ff0df21c3425a86f6834f1bd437f833d0ded021e38080870e0904ee38284c30e1103ce38283b1034d025e09d80f3070e025a087c70f021e1c220ddc13b03761bda037c06f0ded01d637c80750df5077637e86ff03ba1bea15dc6ff096e) (ReplayFast.packedGroup 6 0x1a4c13382a9064a04342df828f03ce0e2429840a78166029c08080fd01a2137c0498011033a065420f817f04d609b419482d106a505b62a4816d0f2d074e11e8012839f08f42bb40718c1e08cc20e842b05ee01c2072c1ed04520d62013c02707c203920e6c4ef0abd0396009823d01c9062e16481ed03a609f41ad40e5857e009c2bb879707d6138a013c013047a009c2ac879707fa138a047c0e50011009e013806989de11da013c013004e08f42ac4027804e07743cb4027804e004c15f879706f2138c034823d011d05161ca83a5009d023e07580e50012013c1b18394804f023c1f08013004e08f4140412187aa0474139837b065e0782047c4610026023c0138796816f065c0ce83c105f60e940bf40a7897e0bec19781ce811f08f40b6402789c60fdc013405d8a0e140c26a402789de138c2628155089a14bc278860d00260afc23085430a2a017417b808f092e13b436086c90d7e1b9c35386ed0d021b9434c86b5031e06442f685eb02c2059408281090b26175c16382890a0204a436686cf085e1b5435e86930cba099c00082a9064a009c147405d80ba08f41278715039a1d9c0f78279069e15940e88231016e00740c5409786f20e541cc83b506be0f44218846e80bb0fac02e40718bda17ac2c98595058d017602e807106f201a411a802900ce00141b180110726025c21183b7083e051420640978c0606740cb83a105f605fa034c3d507b20ed41d083930862103a02ec05d012e08f438a80a7039a01a41a981d70462159400882e7046a0652053c71501760474194820280bb01740ba8379014e0e941ea83d100fe048421183bb083e103421883928243066c1e08197060a0d7c090406b80d603120d4c36508b503de27c834301ee0d02009c1df002603140ec81390a7615141ed8509027606a2062c0ff018a04020ecc04b094a026c00480a101f906a606e802301fa02b4004837f0bc1062e17381948313016c04680c5815a026a040c02301aa03fc0628100807302b400440238142034c07e40138272077c00980230f2e064c01c83db0101040e35884048103018416a854e80730f7409c4013804605ac0ef8155088e04e429d8545004600e40098103055a0c9c0c2854d05da085c040418585220b4413583448207111c09c853b03be008c01c801302aa15141ad8359059a0bb410b831b0103040404080fc81ef102c2384081805200dc24e82b30f2e064c1038561099603c41ee8073014a0134259844108ba11cc0228147021a05240928724808b183c33b86790dce1b6c37286ef0bda05bc2ca856e80270c24058835b0a9a03f400982e10442020410240398046077c29d85450a121e5c28e80390aca0be4046854d05c20114080821503dd01160f580f70aad00e60f6821306b5008e0ef813909c6008c0ac8102804713bc27184c50bc618340ef853b0a8a142428a8139088e055422684ed0d821b2436286e70d4e1b1c35d86e50d1219ec36e8023054a0d4401c8045058a03d401b810381fe04041ee80c98142031605680d9001101160ef84ef09c613140aa844d0c1a178c27686c90d4e1a2433d802306a200e429d85450a12031401b8101042a028405681ef03b6002201cc2a50162040407e803701860524081819d032a12040af807f0356024c0bf832703f6004a011c155088e04e429d85450a12077c27184ef0a5e178c011860d098a113427686c50d8e1b7436486a70cf61a2436086e70dca1aec35485150072032415982c501ea00dc02283dd06f20e541cc835d082e0ecc237839d028b10c41e840f5821a05240a38109024e0b1c13385e70bd61a4c17781850daa07cc3668479073e1402064c1550272077c27185e309de1314306844d09da1b2435386890072031401b81f5042a0402062c53b0a8a1424297820d02aa111c09c81df09c613bc2f180230c1a131422684ed0d921a9c33d86c10dce1b9434080f5019203140a286bd0d2a0d3207ac4ef0c1a138c2f184c502aa113427686c90d4e19ec34486c10dce1b940ef8447051a099c34786e10d1a0982046c0ff01fa02840494039861202c41a980fd0636030c0d5815f07ba04d2011c60d098a113427686c90d4e19ec344808b00460a9407e8101018600dc0a480f503560c9c26f858b01bd008e262844d09da1b1436386dd0d7e1bb437586c90d4e19ec34486c10dce1b9428a802303120acc162818b0072023432c865d0daa1af434986cf04ce14042d383250bae17f20c5c10d029204240c580ca8313131422684ed0d921a9c344867b0046022c36086e70dca083419381a9006e03ec0fa8767018607640d681ab05a6049c094818883530c9c262844d09da1b24353867b0d821b9c37281a90192023432c86d50d260d3613382a9038f049c0a341a9889a13b436486a70cf61a2436086e70dca06a40d5828d0252058c0c4c165031207cc2f6402381161134184835301fa040418d80c3006e00a40d5815f0046066c0ca8149002210841598009024202040e3855680bf017c0d982f90656153218fc2c90ecd0bd61be839484cf0c7c17782f504cd0b16295849883bf077c09c83e10325077e09c81dd87ee138a0dfc5650e2a07720b9c1df023905560b981550a76151428481390a9613fc1a687970aba0b14165828b00ae15341708013014202b400483db08ce012c2a740138202)))) (q (q (q (ReplayFast.packedGroup 6 0x407f807700e6030400b801b0032000c02e800d014e03c40888459070a0e52088c3970b62055a078c16301fd029e16484ea81330004006802700c20f6c009800b001a009c0b385628017000400980730132003401381550c1a138c27884c509260bdc0ac80ff020201dc060800b003616bc27686c10d7e1b9c37686810dca1ad40c8818f02de17b42f5816102ca165c2ca85d70222050c2b6812d085e0dc41ba839480e70034013801300e6029c07f8101024a1672053c0470b3a08e400f40738ac603fc0788100801b009c00680130002029c03984ef01ef16342a98476814f003403984ef004e03fc080859d0066029c06b82390025029e072859b097e12e415a835880e7009c00680ff0202000400980f7014e01cc26d8113026b154c15c411380e6136c006802701fe040407b819e80e7009c00681010026000407f8077014e030400d811301ee055402e849d05ee03d409a87970a6608b425d83cf079a13e41a180730729029e0aa8113001a009c07f810101ee0004009859d01ae029c06c4113801a009c07f810101ee01dc0008013027e030400c81130b3e07ba089c027001a0404009800101fe01dc09f80c10032000c07b805d022505fe1ac822703e1057e1ac81f10532078a089c797022607bc15a81e3045504fe006802701fe0404078801281ef0004013801302aa183427184f1089a131424984ed0d821b9c34086e501ee04942ce82f70269049611c80d681ef01743068077011603c417b80c1031e17ac001801902be17540f781f505260d3c1a8856503c6087417540f18b3a02ac01981ef04f214440e8400d801a13bc009858d047203c207ac54d06b209dc18c826d05a103c6000800d09de009c03183db08ed03961ad854d058212e202ac33306b101161ed8162801b000402284db01ea00343cb83db0ab9011607a800d006e0004013801302aa015404c82f707de0114052813f0bf21e5c07e83cf09f20d0c039c41501ed0116000801300ba0034013809301e203f403d80450f2e14cc06184d50a220ec407281e9069608ba022c027012605540008037001a03d4009805d00aa127407880fd00fa01cc02482f707de113c14083270f2e158409d851102fe0a942b282d3024a011425e810b068610cc1c14125828e05240938125020e041413a417f86b60d640f6829905b60d12078c0f101a1015600080f5001a01541ed801302cf08e414041638472037a02ac0130002017400680270126015404f80fd09be03c607880d281eb0034013801300c603d4090c4db0f2e08e42bb40f5804e1294025800901ea01ec03e859d00ee022c031800d006e0004009815500ba0bdc09f8239024104fe24e81350c1e0acc265813f02ce05fc37486e50d4e1b9c341867b0dae063c08681470b82058c0b2812703e505fe30785eb0bda17642eb82890b7e1b7c353867b021a051c09380cc82cf127430782b30a56149c3cb856102ce1ba437186a70dda1a0c33d86eb031e06440a38109034615ba0b3c49d0c1e17ac2f685d70b2a140416386cd021a1b540228693064a099a09fc44105be0d5c23d8341080e127a090c559024104d630782b3089a13140bf84ed0b46149c18b40f5804e1294031801301fa08e426f40a7814e0174078c0c30f2d03363078236818714cc25d40a78bd20c340c2854c801b000401381550c1a138c278844d0926131427686c10dce1aec37286c90d4e1a2433d86bf0dda1bac36286c70dba0fbc01b8063009612941598009058a051c0a4810d024e003407e859d0b6603d2006c0730186034406983270ad206ac2b785ff02121e52000c2bf039a009c000809508c2004c00684e3014e03fc08080af014600240198239031502de2d385be801b009c0008095064e055422a860f001a004c2628449014e03fc080808b016602bc05182f7092e002427680d90d821afc2b486e70dda1a0437286eb031e17b42f5860102ca175c14440a7812a08e42b14095803e02bc05184df00e3035407f401f820203f406880d4801b0afc0308101026a02bc051837d0011000615f81cd004e055422a82bf0a2a007c00982f702fe138c30780a7064e1e5c2b0855d0996033405b844f032a12341df823300e2040407e842b0dd21b8c3728037005203c435386ed0dce01cc34186890cf61bac36b828d035606b40b18165024a07cc0008191021204fc2b785290b81000604a800d0002052432c82ab062902de28d8219026a012c2528009014603f404180b70776104c10740b7816e0d5a09ac101077a0e5205bc04b094a0e4400480a30781007e0538461004e02cc08080fd016e138c20e84f906ae007c22e838f0722120c30140b7804e02cc080815508aa029c2308013033a131422680b3020203f401480c3006e183c193801f091a108c20f84ed081a1b04364842b0dce1a9c37286890cf60a340d5815f07c6034c09a809300120bb4159800b0bda059c0a4401f8052007c0788009002200540cb83c1091202da00fc08300fe0f0400f8425032d067611c8062814f0afc2bb80a709de1e5a053c013004e0afc2bb815508aa145405382f702fe138c3cb419589f20d5c21884710812127a0bfc60f089a131424b84ed0d821b2435f86c50dce1a9c37686c70dca19ec34c86b50dba17b42f585930b2a17642eb82c70ada140409486cb0d9a10bc37086d50da2) (ReplayFast.packedGroup 6 0x36c19a810305ce05e4117809303aa03ec09b8009003610dc21e83fb072d040e06d81bb005603fa03ac251001d00b60428102801f0cd4185810f001e01d411780c10a3a04ac1a9829303c200b407f412b84ba003a03ac00f04ba043c10880fc801f043c19a800f00ea07f4004815f020901d619a822f01821c54096400f839204ac007819d00ea0304096c5330626142203ac335039204ac007812d0a5a067400b830b03f604cc10f826f0a1215f403a412d8ba608ba095c30b0aae0c4c2a381fb0a121594221410f86160cd407380e10012043c0e483130a8e14240ce823506a6155c11281be821f097406d40e589ca153203ac12b0aca01d2053c47d075902661bd80510731025e0188008811f03a4072404180160102039c04b03210006000813880830ea427c401183de07d414981e280030004129801109c600043cb81cf057d004609c8011021e01cc277403781da16da008c0110271009e075808e8023009c14380010022094c27f401180220fac0004027827208f40004011857e010400080110aba0de40538027006e025c1ca83bd07760262095c06f034904a603780e104e5031e14c829d025a129a021c20b03dd010600080c70082010c053411587ce0f4c20640418272031c000823d057e029c38a803700820c7a086c5970bb6175c167410989e20cf2082c1d501ce02ea07bc1c305c606f2063c13900e7094c000c00100e607fc02584a50342026c07e4073800201cc06384fd01ee08cc2298381068503de1ab84f906ca10ea063c073027200040ff80c701ee138c08280db066a03f41ac854d0146068413b8093005a0b4405d822f04da161c1014105800204e40ff8105014608e40494105800204e411c805a81ef000409c823b01b603f412680f680e701cc0aa8139049a04240d080b305e2028c04581a30c42000408280db018e112c22a81d50126125c13c81ef021a01bc0e286c1045e16d40fb8208821b13b41f184bd0ab20f641eb83a30bba148415f410980020414083c0db01f9041609c807304760452081c2e7040501ce039800103fe00dc05340f78002028c04981fe818f04ac0ff407383b2068c22a82bf0676067a000c00b0002074403940af8ace12da039c00103b200a201dc24100c500a608080fd094a137a008c455057e0cec15c40018002077400884fd050d004600581dd0346004405980af016a068426f82f103be00ec07b8011827200040ee801f034600a400882f100771154265861b06460ac422783490d3e1a74350878d0a721eac094816703ce059401d803f818e05840d540298272077406f80fb006e0004082844f056200440d1861b06460bc41a486a10f5600fc158861b06460bc41a486a10f5605240848147024e041c086869f0f1a1a7422a81e7019a040c039818704f6176c0fc8162802310740d68095020203f4052802909be037c1e080110a860ebc2448196820b041405781a101a6077a0f4c10d071205fa0f3c4910b71077e02380fe81ef0afc2ae80f6820b040407e805301a500ee158803f05ae00ec039403f820a00fc0a441678b2a126c2f640018002002a094c12906e616940b34001800202d411d83e30ab203de07b82be820f0aac083814883bb07640054001800203f20ecc23b0271000609c800103b208ec26f41d9800a076408041db8ab60f2c26141d18342012c15f83bd05e9068e15f85730272068c2a1824d04761c540e880af0146137c2ee40f7877202bc0d080d301ed0766126809283af0eac27c41d1849a08ec0d641cd87ae08ec06f41ad820203f40688092834713bc087419d8e2a07ba014c029033902f60018007017a036402480fe834302bc051800881a70364069800880670f441ec83a502ea00ca036c1a100d9067600a8008832b03f408080d901a606462528008831f03f408080d3012502e622285a50b7d02a605480b9001100ce1e283c7006612ac1ca418b88c61164206403380660dec0c583610729062e1d083a30a120e641ca852306be10d4206405786b2015c2a641038d7a040a0c2c6e10309059e36d816682c71bb40b141858d9614020bfc6b9085d059e35b842e82cb1acc20241638d360b620afc53d04450516205858e82870764062413f886a0b9209ac50b053d04b61428512824b0c842c4405589ea0152089c43f04e1030619a8272814f044c00580a703fe04ac06082bf0a2a1154009815505ee04940e6412b8122028c06a41258982125c311844d095e1b0436486e70d4e1b9433d85eb0bda175c2c985950a020b1c36686d50d26099c154812b028d044e00580a7002602cc07e805b0472036a060c1ff057e03742ae80fd015e028c060837f001104462a6835b065606ca053c3eb014d03de1bf83d481e30cd407680ba81330de404c83d50782038c074836300110396071800881830ee411a83d4814f004c15f855d0016093c11e833501da1c5405d4099876a0512039c10d057a051a02ac0e5060e0bf425c856506b101161278012801b0c1c17e826e8017009c02a80130002003400584ef008a01cc07b84be80e70d6c2a682c3097101560098027001613bc006856304721632022c2b700a9002e0008027002601cc005804509b6026409a816c808b002c000801300e60034013805d013203fc08080770182000c00c80a7008a0b240af817e814f009c04c81010026)) (q (ReplayFast.packedGroup 6 0x1e40484075848a040c12881fc803b005c0d98331003a03fc03881c90ac5007606780d5003901c600b81b302220cc4091809100e208d400e40718662005c0d984e306b609fc04880ff00e201e408b807509a5045e0dc81510685044600b81b306b2025e09184e280bf122c24281b0803b06d408c809a802f005c195801d00be07b41ac401d802e048c195826d09c60074164812c803b048c271825d002f005c091801d09c603fc03582510ac5007600b832b003a044409e401d802e0cac1ac814f01fd005e04b8123022e05e40bd82e705ba06bc17f814b01b6026c06a811b0bde055c00e82c9002e08e42ab411185ba044208bc123065605342d681b102a60d64098814d022e09b415d80db0656048c2d681b102a605c20a6c26d022e0aec091832b0296036c0af814d02e30d6411f84e282bf06a40db811a829b048c1a88342829709b408b82bb024609ac0a5824f037d052e136815f022d04c6091826d022e067c15d411b819e026c06a811b02ad045e091832b022e0d4c2a681970591045e091832b01b60d4c2a682c9048a138a04bc123065609b425f8171022e069c0e08131033a06640cd814b029a025a08bc1a90702045c0cc41f184ae0002060c0ed0ab203020f6c24f0591070e2718358825b095c096417d866a0d4a03fc1b1038601fc0be41eb82ce160a0f3c5a109f5078e1208188839b07340f181e10325078e2338545040e021a0f0c1dd07b60002053c401014d060626c85050301032e30780ca821b183c08640c78522031a0efc433099d025e11a809683af13840eb40378af200da094c1cf0399048e0e78128803b007409141dd835607720e7c401039d07761f883e50165076e04d813c82cb059427e41cf87d20fd405941cd860600020e4c2450669046608c873c817b07d40e480d3042a03ea007c245001d02ce0598001048a037c0e640b38166073c0c780bd034102ce059818e83b308fc19f41d181be03fa0e7c0b5031d07360008251016a03f20e3c3c10a66143c284408983220f5c1bd8379090e002428485370111071611f8336837f138c164833106b106ae1ff83f300010696299821a8347146c1c14199833a06620afc257057501960b3806482bb057415d406580ca068c164831f0a5a0aec0af81f480cb002c1ff80648347095c005419f84ae138a0cec4a3095a10320cbc25d09c5059e1258247001505660ac83988197059c065418b8aa20cb20afc2c90b9d009628b802504c905661bc802c82670fb41f08000825300041fb83dd02b204ca08ec377081902fe05f8559023a00140b2808f000204a429b815f000f001c1bd85e082bf00140b28559023a04a4004824f03f904a60478259018104762ac800502ca023c07f8073009603f403d807d025204741ea826906f2078208fc59d01f902fe11c8045800a064c022855b02be05940b083cb023e0de42e180bf07a10116009818b032614bc0c98447067601120c5c193048213fa0afc55b0089047e07481da810f021c00040ef899a128c1a34045800a00040b0854506f2011422e8087873201342594045881213340c8836f07a2020c2e8839480830724008402187920f340de829b038100562268154800b001401084a5002a0de4099800301fe04041e680df00321e5c0b280108043029c002c0050ab2008411e81630029008600284a5002a0f3407f4005802a0ddc0028021008201142068367073605d4127804c808b0084266804502d1013e08f869e808b00541bc816104a60106010801506f20ddc252839b06d20d9c284840d0f2e14ec27183a7099a0732010c797002a0de40b0838f09c6094c07f810101be08ec0564015802a0114010845d099a013c0c883d1074e11f4284804106d20e5404384a4809f00140274021800a0084027c55902760da41ca817504861292010c015009e1294010839507b206441b38776809f0014000804f07aa064429a83ac804301142528021072a03bc1e8404f800a057c02783d1008a03be1b485350a11008600a8431008a001425280dd072a002c0108367081a13743cb819d01dd013e0228015000a065c02785cd03160f9c26e800b0f2e067619d84da832f0054002819702bf0e540ba815f048603b20cbc431000a00841b3811508de03ba053c3f700010116022800107ee029a0c8c2a307b10116022839500360402077c79702ca155427540a7808a0e5400d80210aba141c00a80050002117426683d907a2029c0808005000606440cb80ef0339065e020824701d901160028175008a12920c8c2590083138c020404584b2011200ac399002a0e4a0c3c37907b105ce1bc84da82cb04ac0b2800b049a09040af852f0a8a14240c380a1015a084426f81730011061e0af800b048200a20b2c00b049a14ea0b1c37902c314ec2a2850882bf0964005415d8a5a1d9a0adc2a7038d048e14181228293040407f809782ba056c03b8017012d051e07f80fd0096167209cc1950b3a012c06c80fe821b05bc2f5810d0bd904ce06e80fe825b0aec1a94039814200e2095c3ef07f6000207cc7210a7e0c7203ac5ad037900b613185510a11003e03a80f900ea00340078257066a036c0bb8293052a02ec117813d0a7a00b2087c3a9038101d6007825700e9040e11785cb018101d619a80e501b60d4c03a8565020604f40bc809301fd040e15a82c90aca) (ReplayFast.packedGroup 6 0x2407e404f8012137a026c00901bd00f600480da8077002404f4035801203fa019c009015900ae00481008047004c01a80090046004c0f180090056008c047402b8012004c015802303c500ae004803d0046036c019801305e600ec062818901fa0134157808b007206a41a4802b009e06f201ec013004600ec00480db018a03f40268039035200ac092403b83ba0214011c013004600d619d8128800f0ac400387b08047002401d803501620404009803d03c200240118241012500f601d803503c202a201dc009006a02c408080130076009a01ac009007a02040f0800900c20b5408080ff006a00e201ec01305e60c8c15883490d3e1a8404e878d0f560c3c01e803f807e1494227803302de17b408680cb0b76049c26481e8807f113c3c680330172025c066403d8012004c041802500d50056004806300290096179803306460ac41a4869f0f1a05bc350830f0d3a1e6c26580af004a02e4065402586460bcc15883490d3a1e6c26580af0a7200fc019869f0f1a05bc35087ab013a17ac2eb85d9030a1b44298803302de17b408680cb051216f4093815b02fe00f401240a9801202c404340a783ba009a050c40b00e9009e00480290142009c01c408d80b2023204bc2a9016d0236004808d0192063a048c00900c607bc0e58090811f02c408340878012037c07e4029801200a2042c0090285004e0098083801201640ee806a80cf10f40d1405389d20eac2ad846509f2067421a843301f204fa004c1ab001100c60e080310361014627e828080130144004402188fa1204010400980ce002c0998083000a023c00b80530182156419a80f1020a14b400480850375014e03381d280430f5c0de810b0042014a041c24f0026019e12980a7026602a40b382ad0ab2020c09980a902ce029c05a8559055a05840028087012e0de4279806701d60f62054c1330151025e0b080050a06025a041c161000a021c281837908ba13cc04883d10322020c0ba40b585aa021e0b0850306f2021a054c0a7048e0ea42ac80ed015100c60188112816713a40b5403782c600da054c18702c1028e2b580ba806b00d41cc4099800a136c2a4809786f2024204ac4e702d900060c080008123171400040898bf2000202ec05d000101d61a0800080e703cc000405987be0002028c3f90001011e1ee8000808712540004033893a0002016c42d09f1006627e82ac8003000400c824500020064019824b005900ce000823f003100b6048806300b100660488019012a028c0d0802780e6033a00cc1f1012e04cc00080b304ba006405a809108ba133421380ef004e00b40688000804f006405a809108ba133421380ef074202cc023800103ae095c0214019812202d400c823308360ddc03a8032803302cc0f8808900a2009c00c402d874202cc04880a906f600b41e8408981220262013c0b50836022411980268033035c0488019078203841c68032808702d41d480a9008603a4073405181ae02d41d4809100a2038c04781750b3103be04880b508ba0e8400c83c107160f42044c1670165009e05a8091099a117406b809100ea0f041af836306c2009c1ea80890239039e048800107ae042c1bc81a480a301d41eb40438152024402881d501ce09e40378043045d01d603a800081c302440ac40d781220e8c1d28175091d026604c80a881ab0ec41ac832f0019034612b80b2818f031c00640cf81ae03fa05fc40b081211c407740b5839e000204dc35905fa0a2a04bc0b50129017e02f8778812b03f408080d100e602460ee800080ef0634180401981660f040e3835f06c6146c0f5801880eb02cc12b824b031501c626b80b3068613e4038842903be10d42c2872080e31054059801700220d04205847f08fa11c439083d707a215fc2fb405f8362017c174807e8097079c11d8446800f073c00083dd000d010612f825b0492095404684df015a06b200ac1630731001e05384410896012c003844b0882010400a8065817e064a00ac0150896001c01c8064808300e4020406584b60924048404180c60cfc1cc80fb06f201040694007802a0954003404b80961722003c4410896019404a800700ea11042258065012a0014003837b001201dc04b807101fd025e22580bf002a094c0314007800e0e641c9823500ba143c284813b0a6a0f52003c00502e60e6411a84db0a821574003820107a9025600a844b049a094c11d809180c60cfa03ac5e50882113428684030822112c1bc8377052e0f0c23b407184a60052032c015008f000412f80b28033023c08a810a802b073c00a401180d6011c001c06300ca018c0358005000600640ec40038006018c0ca81d1003600441bc839480d7065401180ad00e6019606980fe80a70dec09b401d859606341ad4017802e002c00e81dd039e018416a806500a609440404053803a077403081cf05aa01941ef824500a5019600e82c90291016605a810080a7007404a404784a2002a016c1eb0059007600b806504ba002c00bc047003a005c0d9824b04ae097403583350a5a0164023801d04ba092c00b81b300a6095c0ae405980b203840fe822e80d7095c15d8053849605f2023c013002e06cc023809702ed011e11e801d824601ac00e80170366011c07f817101b5011e048812f00e2014c04d8563008e035400e80748123014c00e80d503b6))) (q (q (ReplayFast.packedGroup 5 0x34003824d0036001c12d800d801a004c00084f10242001a009c00d001f0944003400d8002111c0e780070002003c000830b09ca0d6c00b800701ca0a44168826b068a029a003c007000200340098109047602a4009c007002608ec00c801b8002111a00cc0130492001a009c00b001b001c11f808c800f00340238013000201342ac800702120c4403780a2800f0194006801300160c8c2628001088e156427d804305e2001c041812b0131004e0e7800d80020254009800104aa0032009c001088e01640ee8063010a00e401981d506f60242006c4e5001a03540a083b0801b13941ac80e5056a0032000c013004608ec00c81e10032011c0118013049a008c00c8063000200ac014801b004a13f423385c68037018c16a801f00760e6c00d804e805700f401d40238046011c00c40238026008c0158035003100ae0158013004600bc0f08018805f138c00b800b0052055419a80f48047008c015c019008e0064009802b005e00d6271879700ba030a017c02f005700ac00b803d066a000427181c3006a0dac2b28049010205e40dd403b80c600d2017c23f002500ae00c8059001500a601480ad0126013a00cc0130032093401581cf0256006400980b90022025c0308035011201ec11c80c080570064009824d0032004c01781dd001600fc015402f8032004c05c80110076091401f402b80a20ea404b8017017202fc01580af014a00bc039405189fa115a01fc3a9012e005c0b48061006a022403e80a5071e042a01dc097066a043c030803500f20222011c2510025006600a802300b60064011c12b039e00160318005015600d200cc013003208ec03340198032013403380230076014401f80830069008e011806780060774005405b812e0ea4009805b006a0224024806300f201f42ba81bd00ce042a015c02b006a027c0474065810e02dc024808e807f0c8c15883490d3e1a8404e878d0f560c3c01f403b80c602da011c2550025000600080128033004c17b8015816200ec0478081013e00d2009c013008e005400c80130256019200ac0a90026011c00c80230326059400980710032008c0c98165002602d42aa812b002901c609580628033073c009c013004613f40e640138026092401180a70031002600480708023002400840038012000a05cc009027101ae004806a816f00240e84039801200e205ac009017902c6004818e815f002408f40ad8012051a055c00901a5007e004801e815300240c4409f8012036204bc00901b9024e00480aa8093002402440638012018a047c0090b39022e00484b080b7002402d408580120cfa041c0090ac50206004809280c3) (ReplayFast.packedGroup 4 0x1c001807704a20552003c0010006138403682cb02aa07141ac40038006001c0008339075613840eb802d068610a421b843500bd001e001800106720eac270801703ae0d0c20a800700ea103421b8435034e0512003c001090211fc01887788007002c02c800109c2135c27c8343000e10b42508429086e003400480030ab500360008339012e03dc03f40038002138400384d7068613e421484330116091400140078002138426b84f90686000c20a8017000e11c4205843300ea022c122800b00a5001e00084e109ae0d0c27c80170022117422880970041000e0008415002e000c00a847101420152000c00d0002003c00980190c3e18540034019801e05540078019048a004a00cc001003218440aa4013801e0004009861f0c2a012a009c00f00021834165801d06b2055430880c70615003e009801b0472003a00dc0010c2e183c306816c8027000430d86170c1e1834005833c801f000430b860f088d003600086210002186430e81548003004c00040078482079a000c001008e003a000c001001a0064003824502a9006627b80190bbe0c1c1aa401989ee026c072400f800e003c126800f000e000412d8446801f0034003815504a2003c006800102560c2c27b835b054204d4145400f801a0554007806a8027001c00084b4801b)) (q (ReplayFast.packedGroup 2 0x4ac0354007839e000e000800709d2000c1248001000e13a40ee8001000e002427440078022001c007800c802300042c6800783ba001a006c00102d5001e003800d001f08ec001400d8002000c12480b2800f001c004c00304aa009a003c0010b19000e000800309c2001c00482390002015c0c181e48013) (q (ReplayFast.packedGroup 1 0x1a2001c003001e0014020812b049a00040048005008a00da004c009000e002c1268005800e003c0068004801f011c001400d8256000a004c003008e) (ReplayFast.packedGroup 0 0x4001800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688615 : (runProg 5 (evenMask 217) (s688615,get4 s688615 0) p688615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  intro h16 h24 h40 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688615 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z1078,(R u40 Z2050 40),Z3236⟩,⟨(R u65 Z232 65),(R u89 Z1321 89),(R u105 Z2309 105),Z3452⟩,⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z1536,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3907⟩,⟨Z671,(R Z1813 u97 97),Z2829,Z671⟩⟩,⟨⟨(R u65 Z71 65),Z1188,(R u105 Z2150 105),Z3274⟩,⟨Z276,(R u89 Z1383 89),Z2358,Z3616⟩,⟨(R Z509 u73 73),Z1562,(R u113 Z2617 113),(R Z509 u73 73)⟩,⟨Z735,Z1899,Z2999,Z735⟩⟩,⟨⟨Z159,(R u24 Z1206 24),Z2223,Z3304⟩,⟨Z298,Z1431,Z2390,Z3759⟩,⟨Z569,Z1602,(R u118 Z2762 118),Z569⟩,⟨(R Z774 u80 80),(R Z1972 u104 104),Z3078,(R Z774 u80 80)⟩⟩,⟨⟨Z185,(R u24 Z1227 24),Z2262,Z3328⟩,⟨Z340,(R u89 Z1484 89),Z2425,Z3866⟩,⟨Z620,Z1750,Z2787,Z620⟩,⟨(R Z986 u81 81),(R u40 Z2034 40),(R Z3154 u121 121),(R Z986 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z1120 u54 54),(R u105 Z2102 105),Z3261⟩,⟨Z244,Z1340,(R u105 Z2320 105),Z3467⟩,⟨Z472,Z1540,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3911⟩,⟨Z679,Z1828,Z2839,Z679⟩⟩,⟨⟨(R u65 Z115 65),Z1192,Z2169,Z3282⟩,⟨Z283,Z1404,Z2366,Z3672⟩,⟨Z519,Z1581,Z2642,Z519⟩,⟨(R Z746 u16 16),Z1913,Z3030,(R Z746 u16 16)⟩⟩,⟨⟨Z173,(R u24 Z1210 24),Z2240,Z3308⟩,⟨Z317,Z1437,Z2401,Z3764⟩,⟨(R Z591 u16 16),(R Z1629 u16 16),(R u118 Z2770 118),(R Z591 u16 16)⟩,⟨Z921,Z2020,(R Z3099 u116 116),Z921⟩⟩,⟨⟨Z189,(R u89 Z1272 89),Z2267,Z3339⟩,⟨Z344,(R u89 Z1492 89),Z2434,Z3879⟩,⟨(R Z639 u9 9),Z1754,Z2807,(R Z639 u9 9)⟩,⟨Z1023,(R u40 Z2038 40),Z3181,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u118 Z1131 118),(R u41 Z2121 41),Z3266⟩,⟨Z262,(R u89 Z1368 89),Z2339,Z3557⟩,⟨(R Z483 u9 9),Z1544,(R u118 (R u113 Z2555 113) 118),(R Z483 u9 9)⟩,⟨(R Z697 u16 16),Z1859,Z2946,(R Z697 u16 16)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1196 u88 88),(R u105 Z2197 105),Z3296⟩,⟨Z287,Z1413,Z2371,Z3704⟩,⟨Z545,Z1585,Z2651,Z545⟩,⟨Z764,Z1924,Z3035,Z764⟩⟩,⟨⟨Z177,(R u24 Z1214 24),Z2254,Z3317⟩,⟨Z329,Z1444,Z2413,Z3793⟩,⟨Z600,Z1645,(R u118 Z2774 118),Z600⟩,⟨(R Z934 u81 81),(R Z2024 u104 104),(R Z3103 u116 116),(R Z934 u81 81)⟩⟩,⟨⟨Z193,Z1288,Z2273,Z3412⟩,⟨Z352,Z1514,Z2464,Z3893⟩,⟨Z647,Z1765,Z2817,Z647⟩,⟨(R Z1039 u116 116),(R u40 Z2042 40),(R u118 Z3199 118),(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1142 u88 88),(R u105 Z2146 105),Z3270⟩,⟨Z267,(R u89 Z1378 89),Z2347,Z3579⟩,⟨Z499,Z1551,(R u113 Z2612 113),Z499⟩,⟨(R Z720 u80 80),(R (R Z1869 u104 104) u116 116),Z2990,(R Z720 u80 80)⟩⟩,⟨⟨Z149,(R u24 Z1202 24),(R u105 Z2208 105),Z3300⟩,⟨Z292,Z1427,Z2376,Z3724⟩,⟨(R Z564 u73 73),Z1589,(R u113 Z2718 113),(R Z564 u73 73)⟩,⟨Z769,(R u118 Z1960 118),Z3052,Z769⟩⟩,⟨⟨Z181,(R u24 Z1218 24),Z2258,Z3323⟩,⟨Z333,Z1471,Z2417,Z3860⟩,⟨(R Z614 u80 80),(R (R Z1657 u80 80) u88 88),(R u118 Z2779 118),(R Z614 u80 80)⟩,⟨Z971,(R Z2028 u104 104),Z3108,Z971⟩⟩,⟨⟨(R u65 Z225 65),(R u89 Z1316 89),Z2300,Z3434⟩,⟨(R (R Z401 u80 80) u104 104),Z1528,(R (R Z2485 u80 80) u104 104),Z3901⟩,⟨Z658,Z1797,Z2821,Z658⟩,⟨Z1050,(R u40 Z2046 40),Z3207,Z1050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1093 u81 81),(R u41 Z2086 41),Z3258⟩,⟨(R u65 Z233 65),(R u89 Z1322 89),(R u105 Z2313 105),Z3458⟩,⟨Z459,Z1537,(R u113 Z2506 113),Z3908⟩,⟨Z676,(R Z1815 u97 97),Z2832,Z676⟩⟩,⟨⟨Z88,Z1189,(R u105 Z2151 105),Z3276⟩,⟨Z277,Z1392,Z2359,Z3618⟩,⟨(R Z510 u73 73),Z1563,(R Z2626 u116 116),(R Z510 u73 73)⟩,⟨Z736,Z1900,Z3004,Z736⟩⟩,⟨⟨Z160,(R u24 Z1207 24),Z2230,Z3305⟩,⟨Z300,Z1432,Z2391,Z3760⟩,⟨Z581,Z1603,(R u118 Z2763 118),Z581⟩,⟨(R Z775 u80 80),Z1977,Z3088,(R Z775 u80 80)⟩⟩,⟨⟨Z186,(R u25 Z1257 25),Z2264,Z3331⟩,⟨Z341,(R u89 Z1485 89),Z2426,Z3873⟩,⟨Z621,Z1751,Z2795,Z621⟩,⟨(R Z988 u81 81),(R u40 Z2035 40),(R Z3156 u121 121),(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨Z35,Z1127,(R u105 Z2106 105),Z3262⟩,⟨Z247,Z1341,(R u105 Z2321 105),Z3528⟩,⟨Z475,Z1541,Z2522,Z3914⟩,⟨Z688,Z1846,Z2840,Z688⟩⟩,⟨⟨(R u65 Z116 65),Z1193,Z2170,Z3283⟩,⟨Z284,Z1410,Z2367,Z3697⟩,⟨Z522,Z1582,Z2643,Z522⟩,⟨(R Z748 u16 16),(R Z1918 u97 97),Z3031,(R Z748 u16 16)⟩⟩,⟨⟨Z174,(R u24 Z1211 24),Z2241,Z3309⟩,⟨Z318,Z1438,Z2402,Z3765⟩,⟨Z594,Z1633,(R u118 Z2771 118),Z594⟩,⟨Z922,Z2021,(R Z3100 u116 116),Z922⟩⟩,⟨⟨Z190,(R u89 Z1273 89),Z2268,Z3341⟩,⟨Z345,Z1497,Z2435,Z3880⟩,⟨(R Z640 u9 9),(R Z1761 u97 97),Z2810,(R Z640 u9 9)⟩,⟨Z1029,(R u40 Z2039 40),(R Z3182 u54 54),Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u118 Z1139 118),(R u41 Z2127 41),Z3267⟩,⟨Z263,(R u89 Z1369 89),Z2343,Z3559⟩,⟨(R Z484 u9 9),Z1545,(R u113 Z2557 113),(R Z484 u9 9)⟩,⟨Z703,(R (R Z1865 u104 104) u116 116),Z2957,Z703⟩⟩,⟨⟨(R u65 Z126 65),(R Z1197 u88 88),(R u105 Z2198 105),Z3297⟩,⟨Z288,Z1414,Z2373,Z3706⟩,⟨Z548,Z1586,(R u118 (R u113 Z2708 113) 118),Z548⟩,⟨Z765,(R Z1949 u54 54),Z3044,Z765⟩⟩,⟨⟨Z178,(R u24 Z1215 24),Z2255,Z3318⟩,⟨Z330,Z1447,Z2414,Z3818⟩,⟨Z601,(R (R Z1653 u80 80) u88 88),(R u118 Z2775 118),Z601⟩,⟨Z967,(R Z2025 u104 104),(R Z3104 u116 116),Z967⟩⟩,⟨⟨Z194,(R u25 Z1291 25),Z2276,Z3415⟩,⟨Z353,Z1516,Z2467,Z3896⟩,⟨Z648,Z1770,Z2818,Z648⟩,⟨(R (R Z1040 u88 88) u116 116),(R u40 Z2043 40),Z3200,(R (R Z1040 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1148,(R u105 Z2147 105),Z3271⟩,⟨Z268,(R u89 Z1379 89),Z2348,Z3589⟩,⟨Z500,Z1553,(R u113 Z2613 113),Z500⟩,⟨(R Z721 u80 80),(R (R Z1870 u104 104) u116 116),(R Z2994 u121 121),(R Z721 u80 80)⟩⟩,⟨⟨Z150,(R u24 Z1203 24),(R u105 Z2209 105),Z3301⟩,⟨Z293,Z1428,Z2380,Z3735⟩,⟨Z565,Z1593,(R u113 Z2719 113),Z565⟩,⟨(R Z771 u80 80),(R u118 Z1967 118),Z3054,(R Z771 u80 80)⟩⟩,⟨⟨Z182,(R u24 Z1219 24),Z2259,Z3324⟩,⟨Z334,(R u89 Z1474 89),Z2418,Z3861⟩,⟨(R Z616 u80 80),(R (R Z1658 u80 80) u88 88),(R u118 Z2784 118),(R Z616 u80 80)⟩,⟨Z972,(R u40 Z2031 40),Z3109,Z972⟩⟩,⟨⟨(R u65 Z226 65),(R u89 Z1318 89),(R u105 Z2303 105),Z3439⟩,⟨(R (R Z402 u88 88) u104 104),Z1529,(R (R Z2486 u80 80) u104 104),Z3902⟩,⟨Z660,Z1798,Z2822,Z660⟩,⟨Z1070,(R u40 Z2047 40),Z3211,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1094 u81 81),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3259⟩,⟨(R u65 Z237 65),(R u89 Z1323 89),(R u105 Z2314 105),Z3460⟩,⟨Z470,Z1538,(R u113 Z2507 113),Z3909⟩,⟨Z677,(R Z1817 u97 97),Z2833,Z677⟩⟩,⟨⟨(R u1 Z92 1),Z1190,(R u105 Z2152 105),Z3277⟩,⟨Z281,Z1394,Z2364,Z3619⟩,⟨Z517,Z1572,Z2636,Z517⟩,⟨Z737,Z1901,Z3005,Z737⟩⟩,⟨⟨Z161,(R u24 Z1208 24),Z2233,Z3306⟩,⟨Z314,Z1433,Z2392,Z3762⟩,⟨(R Z587 u16 16),Z1605,(R u118 Z2764 118),(R Z587 u16 16)⟩,⟨Z883,Z2016,Z3094,Z883⟩⟩,⟨⟨Z187,(R u25 Z1261 25),Z2265,Z3333⟩,⟨Z342,(R u89 Z1486 89),Z2428,Z3874⟩,⟨Z622,Z1752,Z2796,Z622⟩,⟨Z989,(R u40 Z2036 40),Z3158,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u118 Z1128 118),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z3264⟩,⟨Z256,(R u25 Z1342 25),Z2329,Z3545⟩,⟨(R Z480 u9 9),Z1542,(R u118 (R u113 Z2553 113) 118),Z3915⟩,⟨(R Z693 u16 16),Z1848,(R u118 Z2868 118),(R Z693 u16 16)⟩⟩,⟨⟨(R u65 Z117 65),Z1194,(R u41 Z2171 41),Z3294⟩,⟨Z285,Z1411,Z2368,Z3701⟩,⟨Z530,Z1583,Z2646,Z530⟩,⟨(R Z749 u16 16),(R Z1922 u97 97),Z3032,(R Z749 u16 16)⟩⟩,⟨⟨Z175,(R u24 Z1212 24),Z2242,Z3310⟩,⟨Z320,Z1439,Z2410,Z3771⟩,⟨Z595,Z1636,(R u118 Z2772 118),Z595⟩,⟨Z923,Z2022,Z3101,Z923⟩⟩,⟨⟨Z191,(R u89 Z1277 89),Z2269,Z3372⟩,⟨Z346,Z1500,(R Z2458 u16 16),Z3881⟩,⟨(R Z643 u9 9),(R Z1762 u97 97),Z2815,(R Z643 u9 9)⟩,⟨(R (R Z1037 u88 88) u116 116),(R u40 Z2040 40),(R Z3184 u54 54),(R (R Z1037 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 Z1140 118),(R u105 Z2144 105),Z3268⟩,⟨Z264,(R u89 Z1370 89),Z2344,Z3560⟩,⟨Z497,Z1546,Z2575,Z497⟩,⟨(R Z718 u80 80),(R (R Z1867 u104 104) u116 116),Z2958,(R Z718 u80 80)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1198 u88 88),(R u105 Z2199 105),Z3298⟩,⟨Z289,Z1425,Z2374,Z3716⟩,⟨Z557,Z1587,(R u118 (R u113 Z2713 113) 118),Z557⟩,⟨Z767,(R u118 Z1956 118),(R Z3048 u121 121),Z767⟩⟩,⟨⟨Z179,(R u24 Z1216 24),Z2256,Z3321⟩,⟨Z331,(R u25 Z1459 25),Z2415,Z3823⟩,⟨(R Z612 u80 80),(R Z1654 u88 88),(R u118 Z2776 118),(R Z612 u80 80)⟩,⟨Z968,(R Z2026 u104 104),Z3105,Z968⟩⟩,⟨⟨(R u1 Z199 1),(R u25 Z1298 25),(R u41 Z2289 41),Z3417⟩,⟨(R u40 (R u24 Z369 24) 40),Z1519,Z2473,Z3897⟩,⟨Z652,Z1774,Z2819,Z652⟩,⟨(R (R Z1041 u88 88) u116 116),(R u40 Z2044 40),(R u118 Z3202 118),(R (R Z1041 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1186,(R u105 Z2148 105),Z3272⟩,⟨Z269,(R u89 Z1380 89),Z2349,Z3614⟩,⟨Z503,Z1559,(R u113 Z2614 113),Z503⟩,⟨(R Z723 u80 80),Z1871,(R Z2995 u121 121),(R Z723 u80 80)⟩⟩,⟨⟨Z155,(R u24 Z1204 24),(R u105 Z2211 105),Z3302⟩,⟨Z294,Z1429,Z2382,Z3756⟩,⟨Z567,Z1596,(R u113 Z2720 113),Z567⟩,⟨(R Z772 u80 80),(R u118 Z1969 118),Z3066,(R Z772 u80 80)⟩⟩,⟨⟨Z183,(R u24 Z1220 24),Z2260,Z3325⟩,⟨Z335,(R u89 Z1479 89),Z2422,Z3863⟩,⟨(R Z617 u80 80),Z1712,(R u118 Z2785 118),(R Z617 u80 80)⟩,⟨Z980,(R u40 Z2032 40),Z3133,Z980⟩⟩,⟨⟨(R u65 Z227 65),(R u89 Z1319 89),(R u105 Z2307 105),Z3441⟩,⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z1530,(R (R Z2487 u80 80) u104 104),Z3903⟩,⟨(R Z669 u73 73),Z1801,Z2823,(R Z669 u73 73)⟩,⟨Z1071,(R u40 Z2048 40),Z3234,Z1071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1095,(R u105 Z2101 105),Z3260⟩,⟨(R u65 Z238 65),(R u89 Z1324 89),(R u105 Z2315 105),Z3465⟩,⟨Z471,Z1539,(R u113 Z2511 113),Z3910⟩,⟨Z678,Z1818,Z2835,Z678⟩⟩,⟨⟨(R u1 Z104 1),Z1191,(R u105 Z2153 105),Z3280⟩,⟨Z282,Z1402,Z2365,Z3620⟩,⟨Z518,Z1573,Z2637,Z518⟩,⟨Z740,Z1911,Z3006,Z740⟩⟩,⟨⟨Z172,(R u24 Z1209 24),Z2236,Z3307⟩,⟨Z315,Z1435,Z2399,Z3763⟩,⟨(R Z590 u16 16),Z1606,(R u118 Z2769 118),(R Z590 u16 16)⟩,⟨Z920,Z2018,Z3097,Z920⟩⟩,⟨⟨Z188,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2266,Z3337⟩,⟨Z343,(R u89 Z1490 89),Z2431,Z3875⟩,⟨Z634,Z1753,Z2804,Z634⟩,⟨Z999,(R u40 Z2037 40),(R Z3179 u54 54),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u118 Z1130 118),Z2117,Z3265⟩,⟨Z261,Z1366,Z2338,Z3553⟩,⟨(R Z481 u9 9),Z1543,(R u118 (R u113 Z2554 113) 118),Z3916⟩,⟨(R Z695 u16 16),Z1853,(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z695 u16 16)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1195 u88 88),Z2195,Z3295⟩,⟨Z286,Z1412,Z2370,Z3703⟩,⟨Z544,Z1584,Z2648,Z544⟩,⟨Z761,(R Z1923 u97 97),Z3034,Z761⟩⟩,⟨⟨Z176,(R u24 Z1213 24),Z2243,Z3313⟩,⟨Z328,Z1443,Z2412,Z3773⟩,⟨Z599,Z1639,(R u118 Z2773 118),Z599⟩,⟨(R Z933 u81 81),Z2023,(R Z3102 u116 116),(R Z933 u81 81)⟩⟩,⟨⟨Z192,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2272,Z3375⟩,⟨Z347,Z1510,Z2462,Z3883⟩,⟨Z646,(R Z1763 u97 97),Z2816,Z646⟩,⟨(R (R Z1038 u88 88) u116 116),(R u40 Z2041 40),Z3194,(R (R Z1038 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u118 Z1141 118),(R u105 Z2145 105),Z3269⟩,⟨Z265,(R u89 Z1371 89),Z2345,Z3561⟩,⟨Z498,Z1548,(R u49 Z2578 49),Z498⟩,⟨(R Z719 u80 80),(R Z1868 u116 116),Z2959,(R Z719 u80 80)⟩⟩,⟨⟨Z141,(R Z1199 u88 88),(R u105 Z2200 105),Z3299⟩,⟨Z291,Z1426,Z2375,Z3719⟩,⟨(R Z562 u73 73),Z1588,(R u118 (R u113 Z2714 113) 118),(R Z562 u73 73)⟩,⟨Z768,(R u118 Z1958 118),(R Z3051 u121 121),Z768⟩⟩,⟨⟨Z180,(R u24 Z1217 24),Z2257,Z3322⟩,⟨Z332,(R u25 Z1466 25),Z2416,Z3859⟩,⟨(R Z613 u80 80),(R (R Z1656 u80 80) u88 88),(R u118 Z2778 118),(R Z613 u80 80)⟩,⟨Z969,(R Z2027 u104 104),Z3107,Z969⟩⟩,⟨⟨(R u65 Z221 65),(R u89 Z1315 89),(R u41 Z2295 41),Z3433⟩,⟨Z380,Z1520,(R (R Z2483 u80 80) u104 104),Z3898⟩,⟨Z654,Z1796,Z2820,Z654⟩,⟨Z1042,(R u40 Z2045 40),Z3203,Z1042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1187,(R u105 Z2149 105),Z3273⟩,⟨Z275,(R u89 Z1381 89),Z2357,Z3615⟩,⟨Z504,Z1561,(R u113 Z2615 113),Z504⟩,⟨Z724,Z1879,(R Z2997 u121 121),Z724⟩⟩,⟨⟨Z156,(R u24 Z1205 24),(R u105 Z2212 105),Z3303⟩,⟨Z295,Z1430,Z2386,Z3758⟩,⟨Z568,Z1600,(R u113 Z2724 113),Z568⟩,⟨(R Z773 u80 80),(R u118 Z1970 118),Z3077,(R Z773 u80 80)⟩⟩,⟨⟨Z184,(R u24 Z1221 24),Z2261,Z3327⟩,⟨Z336,(R u89 Z1480 89),Z2423,Z3864⟩,⟨Z618,Z1749,(R u118 Z2786 118),Z618⟩,⟨Z981,(R u40 Z2033 40),Z3141,Z981⟩⟩,⟨⟨(R u65 Z231 65),(R u89 Z1320 89),(R u105 Z2308 105),Z3445⟩,⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z1534,(R u49 Z2490 49),Z3904⟩,⟨(R Z670 u73 73),Z1810,Z2827,(R Z670 u73 73)⟩,⟨Z1072,(R u40 Z2049 40),Z3235,Z1072⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p688615 ok688615)
