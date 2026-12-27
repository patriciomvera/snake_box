import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s652023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192090799) (lf 57349) (lf 57349)) (node (lf 32437673631771) (lf 3228003) (lf 32437673631771) (lf 32437673631771)) (lf 4228309015) (lf 712789)) (node (node (lf 92919001325701) (lf 16980549853) (lf 92919001325701) (lf 92919001325701)) (lf 122606218043535) (lf 35738222026781) (lf 123709622493385)) (node (node (lf 1171471) (lf 3522833) (lf 1171471) (lf 1171471)) (lf 96218610196615) (lf 106115691389089) (lf 52232909873183)) (node (node (lf 10182981059645553156100) (lf 3277107) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 131403384971431) (lf 119311039013001) (lf 1108016365720617126))) (node (node (node (lf 11074084997) (lf 2007157) (lf 11074084997) (lf 11074084997)) (node (lf 120409073901723) (lf 3506545) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 14564368581)) (node (node (lf 5033271307) (lf 991345) (lf 5033271307) (lf 5033271307)) (lf 106113677910161) (lf 106115557187741) (lf 6376087579)) (node (node (lf 96216999387275) (lf 3162395) (lf 96216999387275) (lf 96216999387275)) (lf 101716705222793) (lf 55530236715013) (lf 1004422578034032798)) (node (node (lf 30238650343447) (lf 3522881) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783057) (lf 129207314800843) (lf 7449960523))) (node (node (node (lf 9597689991) (lf 65427854778423) (lf 9597689991) (lf 9597689991)) (node (lf 10478164998020038557708) (lf 3359103) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 136901614297241) (lf 5839052823)) (node (node (lf 15944059559947) (lf 14167657960940944228416) (lf 15944059559947) (lf 15944059559947)) (lf 24741763391493) (lf 9298010295745849426076) (lf 51133398229021)) (node (node (lf 7600770206283894702214) (lf 3260709) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129204361732267) (lf 1026937276964839556) (lf 1013431976446263456)) (node (node (lf 819742003801809030) (lf 3260747) (lf 819742003801809030) (lf 819742003801809030)) (lf 450613) (lf 12322920488879339946054) (lf 16980517093))) (node (node (node (lf 40133315338245) (lf 136905573990584) (lf 40133315338245) (lf 40133315338245)) (node (lf 17044242358287) (lf 1835104) (lf 17044242358287) (lf 17044242358287)) (lf 4094124059) (lf 66526426882121)) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (lf 1026919682631073957) (lf 4228243487) (lf 139103322218709)) (node (node (lf 114909770817673) (lf 3326251) (lf 114909770817673) (lf 114909770817673)) (lf 12685025453) (lf 127007486173319) (lf 2007269)) (node (node (lf 101715094462613) (lf 3277139) (lf 101715094462613) (lf 101715094462613)) (lf 12685090997) (lf 123709085573321) (lf 7584211051)))) (node (node (node (node (lf 1106053) (lf 131407411798191) (lf 1106053) (lf 1106053)) (node (lf 50031738724379) (lf 3391845) (lf 50031738724379) (lf 50031738724379)) (lf 12819308727) (lf 1761493)) (node (node (lf 110511187435657) (lf 1007711) (lf 110511187435657) (lf 110511187435657)) (lf 8191075032088930599054) (lf 35738221977645) (lf 136903762026649)) (node (node (lf 17043571204103) (lf 3326229) (lf 17043571204103) (lf 17043571204103)) (lf 1035927981128999046) (lf 106115288670369) (lf 6376054815)) (node (node (lf 99516071190661) (lf 3359031) (lf 99516071190661) (lf 99516071190661)) (lf 7010555477762724118670) (lf 972891882211819656) (lf 66527500754985))) (node (node (node (lf 13221601413) (lf 139104933028053) (lf 13221601413) (lf 13221601413)) (node (lf 981886983818403978) (lf 3211639) (lf 981886983818403978) (lf 981886983818403978)) (lf 35737953542169) (lf 16443482325)) (node (node (lf 5033517067) (lf 925761) (lf 5033517067) (lf 5033517067)) (lf 123705863938201) (lf 139100906021021) (lf 14832853195)) (node (node (lf 113809185431687) (lf 3293467) (lf 113809185431687) (lf 113809185431687)) (lf 828759099802157192) (lf 117111747322053) (lf 123710025212121)) (node (node (lf 47830836371463) (lf 3342661) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833321) (lf 1679437) (lf 13355992209000575352874))) (node (node (node (lf 10134610055) (lf 136905775308983) (lf 10134610055) (lf 10134610055)) (node (lf 103914386186389) (lf 3211649) (lf 103914386186389) (lf 103914386186389)) (lf 101716973658265) (lf 14564384967)) (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (lf 55528088969221) (lf 35738356211759) (lf 68725718556749)) (node (node (lf 1187857) (lf 3260711) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 43435608825863) (lf 876647)) (node (node (lf 963870386419851398) (lf 3391821) (lf 963870386419851398) (lf 963870386419851398)) (lf 1499317) (lf 12322920488879339913230) (lf 16980517037))) (node (node (node (lf 40133852274697) (lf 13946297033705294348346) (lf 40133852274697) (lf 40133852274697)) (lf 10551960965571011592206) (lf 12819341499) (lf 48933972287513)) (node (node (lf 95117487743109) (lf 3358983) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 106115691372703) (lf 139103322218653)) (node (node (lf 7674638256168252850316) (lf 3457325) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6936768500368374268044) (lf 1646665) (lf 15369543845)) (node (node (lf 119309428007063) (lf 3359063) (lf 119309428007063) (lf 119309428007063)) (lf 12685058213) (lf 123709085573265) (lf 62129856897103)))) (node (node (node (node (lf 1089541) (lf 1080995317645164718) (lf 1089541) (lf 1089541)) (node (lf 10404369013426501148682) (lf 3342697) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12819292311) (lf 1744981)) (node (node (lf 7379382255801213173892) (lf 909375) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8191210140077751713934) (lf 68723839311901) (lf 136903761928345)) (node (node (lf 43433863553039) (lf 3277079) (lf 43433863553039) (lf 43433863553039)) (lf 57728185999397) (lf 869299194305052832) (lf 123710025162959)) (node (node (lf 117110136348821) (lf 3473723) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715618958) (lf 58829174317131) (lf 66527500738633))) (node (node (node (lf 7231862348606289805445) (lf 139104664330421) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33537051025429) (lf 3424633) (lf 33537051025429) (lf 33537051025429)) (lf 66524816023593) (lf 16443416725)) (node (node (lf 11476770955) (lf 8389599297) (lf 11476770955) (lf 11476770955)) (lf 106113677861009) (lf 106115557073053) (lf 14967070875)) (node (node (lf 96217938911371) (lf 3440925) (lf 96217938911371) (lf 96217938911371)) (lf 58827026571307) (lf 117111478853765) (lf 123710025113761)) (node (node (lf 87421443301511) (lf 3293511) (lf 87421443301511) (lf 87421443301511)) (lf 106114751733905) (lf 1495237412451287052) (lf 1925291))) (node (node (node (lf 7305658333200028598407) (lf 113643491687329514818043960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88521223348365) (lf 1294366) (lf 88521223348365) (lf 88521223348365)) (lf 136902151184553) (lf 16577716439)) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (lf 10773348927599370608644) (lf 4362592303) (lf 105181121531399715726983244)) (node (node (lf 149534722342924) (lf 3408169) (lf 149534722342924) (lf 149534722342924)) (lf 1351112876580225060) (lf 56630687883271) (lf 1925351)) (node (node (lf 48929945346069) (lf 3359055) (lf 48929945346069) (lf 48929945346069)) (lf 1482805) (lf 8781650092566125297862) (lf 16980222125))) (node (node (node (lf 92918464454791) (lf 138004414546106) (lf 92918464454791) (lf 92918464454791)) (lf 88521357615247) (lf 12819325083) (lf 66526963769369)) (node (node (lf 112710479093893) (lf 3358987) (lf 112710479093893) (lf 112710479093893)) (lf 30239321546759) (lf 860289795624386718) (lf 9298154428528259072156)) (node (node (lf 15944596496389) (lf 3408175) (lf 15944596496389) (lf 15944596496389)) (lf 11142328850567594852366) (lf 12101460469257547055112) (lf 7449927719)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154597) (lf 132506252353741) (lf 7449960527)))) (node (node (node (node (lf 4630814725) (lf 16175194321) (lf 4630814725) (lf 4630814725)) (node (lf 102814874558603) (lf 3375473) (lf 102814874558603) (lf 102814874558603)) (lf 16577388695) (lf 6241820693)) (node (node (lf 7379454317793767399556) (lf 1024121) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 123705863954589) (lf 68723570745373) (lf 6376104027)) (node (node (lf 43432789794823) (lf 3408153) (lf 43432789794823) (lf 43432789794823)) (lf 10920940896786378424328) (lf 46734412161093) (lf 122609976598687)) (node (node (lf 954862087250813060) (lf 3375425) (lf 954862087250813060) (lf 954862087250813060)) (lf 132503030849709) (lf 58829174300683) (lf 66528037642281))) (node (node (node (lf 2617434119) (lf 2023543) (lf 2617434119) (lf 2617434119)) (node (lf 10478020865789331144716) (lf 3219847) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115288719513) (lf 5973401671)) (node (node (lf 13624270987) (lf 8121098337) (lf 13624270987) (lf 13624270987)) (lf 7084274890716363292816) (lf 139100905971869) (lf 9224371956933029609626)) (node (node (lf 113810124955783) (lf 3473695) (lf 113810124955783) (lf 113810124955783)) (lf 10994736881380184383498) (lf 1026937276964864197) (lf 1013431976714764496)) (node (node (lf 118207768879239) (lf 3424585) (lf 118207768879239) (lf 118207768879239)) (lf 7084346957107568115856) (lf 13758980293) (lf 16175161549))) (node (node (node (lf 22541666164743) (lf 136905708437720) (lf 22541666164743) (lf 22541666164743)) (node (lf 8117414157133615939724) (lf 1572928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9150449853405433594008) (lf 16577650839)) (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (lf 99517145063557) (lf 4228341791) (lf 123709890977949)) (node (node (lf 114910844559503) (lf 3522857) (lf 114910844559503) (lf 114910844559503)) (lf 1351112876580175884) (lf 127007486189767) (lf 7047258149)) (node (node (lf 10330428896601853558792) (lf 3539279) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094074917) (lf 8781650092566125265038) (lf 1135039063197843628))) (node (node (node (lf 110512261111943) (lf 14020088513050675216444) (lf 110512261111943) (lf 110512261111943)) (lf 122606218076311) (lf 16845856923) (lf 136904298930391)) (node (node (lf 7527046280383705464964) (lf 3408145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 10847144912193109426215) (lf 106115691421881) (lf 6510338127)) (node (node (lf 29139004465157) (lf 3522863) (lf 29139004465157) (lf 29139004465157)) (lf 97318524477583) (lf 119310502125765) (lf 16040911015)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228325431) (lf 132505178546321) (lf 7449927727))))) (node (node (node (node (node (lf 90117) (lf 132507192058063) (lf 90117) (lf 90117)) (node (lf 50029859676187) (lf 3260771) (lf 50029859676187) (lf 50029859676187)) (lf 3691307031) (lf 745557)) (node (node (lf 110511187370117) (lf 16980549821) (lf 110511187370117) (lf 110511187370117)) (lf 122608365592727) (lf 33539064438813) (lf 136904298930389)) (node (node (lf 17043571204107) (lf 3178773) (lf 17043571204107) (lf 17043571204107)) (lf 127005338443943) (lf 106115691323553) (lf 6376087583)) (node (node (lf 86321931657349) (lf 3309875) (lf 86321931657349) (lf 86321931657349)) (lf 105015105872015) (lf 972891882211819716) (lf 62129454243913))) (node (node (node (lf 13221568645) (lf 13724918087123332661300) (lf 13221568645) (lf 13221568645)) (node (lf 120409073868939) (lf 3539313) (lf 120409073868939) (lf 120409073868939)) (lf 31339772715033) (lf 16443449557)) (node (node (lf 2885804043) (lf 991329) (lf 2885804043) (lf 2885804043)) (lf 123705863954577) (lf 139101174472891) (lf 6107521051)) (node (node (lf 113809185431691) (lf 3195163) (lf 113809185431691) (lf 113809185431691)) (lf 828759099802173604) (lf 46734412128261) (lf 1843297)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 120410416439435) (lf 7449960491))) (node (node (node (lf 10134560903) (lf 13798705064517816729654) (lf 10134560903) (lf 10134560903)) (node (lf 88521223397525) (lf 3383707) (lf 88521223397525) (lf 88521223397525)) (lf 106115288703145) (lf 7986667543)) (node (node (lf 24740152582155) (lf 3162371) (lf 24740152582155) (lf 24740152582155)) (lf 55528357437477) (lf 1564735) (lf 53332555767885)) (node (node (lf 7600842263877932630150) (lf 3309861) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816082649227) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 963857191877664902) (lf 3293515) (lf 963857191877664902) (lf 963857191877664902)) (lf 483381) (lf 12322848423038629232654) (lf 16175112397))) (node (node (node (lf 40133852209157) (lf 2056315) (lf 40133852209157) (lf 40133852209157)) (node (lf 52228882915351) (lf 1966192) (lf 52228882915351) (lf 52228882915351)) (lf 4228341787) (lf 48934106505241)) (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (lf 1026915284316102788) (lf 106115691405487) (lf 123709890928797)) (node (node (lf 114910844559497) (lf 3375405) (lf 114910844559497) (lf 114910844559497)) (lf 11879686285) (lf 127008023044231) (lf 1876165)) (node (node (lf 119307280507029) (lf 3293523) (lf 119307280507029) (lf 119307280507029)) (lf 12416622757) (lf 132505178595529) (lf 62129856929871)))) (node (node (node (node (lf 1138821) (lf 131407143362735) (lf 1138821) (lf 1138821)) (node (lf 32437673615371) (lf 3539301) (lf 32437673615371) (lf 32437673615371)) (lf 12416639127) (lf 1794261)) (node (node (lf 110512261177481) (lf 974959) (lf 110512261177481) (lf 110512261177481)) (lf 8191210140627843104918) (lf 35738221977629) (lf 136904298930377)) (node (node (lf 43431850270727) (lf 3162391) (lf 43431850270727) (lf 43431850270727)) (lf 1035927981531652230) (lf 7121298999747529801888) (lf 6375989279)) (node (node (lf 117108257235077) (lf 3424567) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 972891882211803272) (lf 57731273269289))) (node (node (node (lf 11074183301) (lf 139104933028021) (lf 11074183301) (lf 11074183301)) (node (lf 981886983952621706) (lf 3252619) (lf 981886983952621706) (lf 981886983952621706)) (lf 31339638497305) (lf 14832803989)) (node (node (lf 80396297311661228071944203) (lf 794689) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106113677893777) (lf 106115557138605) (lf 14832853147)) (node (node (lf 96217938927759) (lf 3326235) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 125907840344261) (lf 123710025212113)) (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 51132458688581) (lf 1958123))) (node (node (node (lf 11208351879) (lf 135805122822326) (lf 11208351879) (lf 11208351879)) (node (lf 121506572230805) (lf 1179664) (lf 121506572230805) (lf 121506572230805)) (lf 136901614280873) (lf 16577667287)) (node (node (lf 24740152582149) (lf 3227907) (lf 24740152582149) (lf 24740152582149)) (lf 55528357404677) (lf 35738356211743) (lf 51132995575837)) (node (node (lf 1224988445433233416) (lf 3309863) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 33538124898341) (lf 56629748359175) (lf 194620672491620)) (node (node (lf 1253401) (lf 3457357) (lf 1253401) (lf 1253401)) (lf 1532085) (lf 131406606491847) (lf 16174915757))) (node (node (node (lf 40134926016521) (lf 139105067163835) (lf 40134926016521) (lf 40134926016521)) (lf 10551960982613777399830) (lf 12685107371) (lf 66526426865689)) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (lf 30239724216359) (lf 106115691307167) (lf 139103053717661)) (node (node (lf 7674638256168252850312) (lf 3506477) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 57730333745223) (lf 1892455)) (node (node (lf 101715631349897) (lf 3473751) (lf 101715631349897) (lf 101715631349897)) (lf 12685058197) (lf 132505178595473) (lf 7584211023)))) (node (node (node (node (lf 872488965) (lf 1076488969238724782) (lf 872488965) (lf 872488965)) (node (lf 87421711769739) (lf 3359083) (lf 87421711769739) (lf 87421711769739)) (lf 16577454263) (lf 5973385285)) (node (node (lf 7379454313395251101828) (lf 778303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88521357631641) (lf 33538661785629) (lf 8265118743802991411352)) (node (node (lf 25840603750411) (lf 3293463) (lf 25840603750411) (lf 25840603750411)) (lf 10920724715757726105608) (lf 869299194036617376) (lf 123710025162911)) (node (node (lf 810733705035423876) (lf 3178813) (lf 810733705035423876) (lf 810733705035423876)) (lf 8781505959233624260750) (lf 43435877294091) (lf 66527500738601))) (node (node (node (lf 1105927) (lf 1135043461982748852) (lf 1105927) (lf 1105927)) (node (lf 51129237069845) (lf 3449251) (lf 51129237069845) (lf 51129237069845)) (lf 66524816023577) (lf 9003002018649834291348)) (node (node (lf 13624254603) (lf 8389533793) (lf 13624254603) (lf 13624254603)) (lf 123705863905425) (lf 139101174472877) (lf 16846119115)) (node (node (lf 113810124955787) (lf 3473693) (lf 113810124955787) (lf 113810124955787)) (lf 32438613270539) (lf 125907571875973) (lf 123709890961617)) (node (node (lf 100615985504407) (lf 3342663) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 1495245658989871116) (lf 16040943819))) (node (node (node (lf 1122313) (lf 136905775554777) (lf 1122313) (lf 1122313)) (node (lf 6936696433977169445004) (lf 1376296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184537) (lf 14967038103)) (node (node (lf 42334217707533) (lf 3293443) (lf 42334217707533) (lf 42334217707533)) (lf 99517413531813) (lf 4362592287) (lf 105181121531399715726983196)) (node (node (lf 149534722342920) (lf 3424553) (lf 149534722342920) (lf 149534722342920)) (lf 1351104630041640972) (lf 12027736550504451858438) (lf 15705358564)) (node (node (lf 31337759301641) (lf 3408207) (lf 31337759301641) (lf 31337759301641)) (lf 4094107701) (lf 8191291231262545068174) (lf 1135039063198040268))) (node (node (node (lf 110510650499207) (lf 2072701) (lf 110510650499207) (lf 110510650499207)) (lf 105014166282383) (lf 16845889723) (lf 66526426767385)) (node (node (lf 112711552966797) (lf 3391755) (lf 112711552966797) (lf 112711552966797)) (lf 30239724199943) (lf 1581121) (lf 1826911)) (node (node (lf 29139004497941) (lf 3440943) (lf 29139004497941) (lf 29139004497941)) (lf 11142328850567594819598) (lf 12101532526851584983048) (lf 6912794663)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154581) (lf 123709085556881) (lf 7449960495)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16175194289) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 120409073885339) (lf 3408241) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651826838) (lf 5704818709)) (node (node (lf 1138699) (lf 1024113) (lf 1138699) (lf 1138699)) (lf 88521357598865) (lf 95509714830349899919687724) (lf 6241869899)) (node (node (lf 43433863536647) (lf 3424537) (lf 43433863536647) (lf 43433863536647)) (lf 101716168335497) (lf 55530505183301) (lf 1008928926708973774)) (node (node (lf 954862087519248516) (lf 3408193) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751783081) (lf 12175328519692063694858) (lf 62129453998121))) (node (node (node (lf 4764917767) (lf 8121147479) (lf 4764917767) (lf 4764917767)) (node (lf 10478164980977407000588) (lf 3391869) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 136902151184567) (lf 5973401623)) (node (node (lf 11476885643) (lf 8121098305) (lf 11476885643) (lf 11476885643)) (lf 8264866511433774596240) (lf 139100905906333) (lf 1810525)) (node (node (lf 113811198697607) (lf 3522847) (lf 113811198697607) (lf 113811198697607)) (lf 10994736881380318601226) (lf 954875284611965060) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3457353) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 14027432077) (lf 16175161517))) (node (node (node (lf 40134925950983) (lf 136905708437688) (lf 40134925950983) (lf 40134925950983)) (node (lf 8117414155484147122316) (lf 1638472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9150418326558640242840) (lf 9076798002144061472918)) (node (node (lf 81000834017453136196747268) (lf 3391749) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 125906229469349) (lf 34638307647519) (lf 121510733389981)) (node (node (lf 114908697043081) (lf 3244331) (lf 114908697043081) (lf 114908697043081)) (lf 11879686315) (lf 113812943986823) (lf 7852564517)) (node (node (lf 10330573011789929414664) (lf 3162451) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4094074901) (lf 8781650092016033906830) (lf 1135035764260307116))) (node (node (node (lf 84122371432581) (lf 16980599029) (lf 84122371432581) (lf 84122371432581)) (lf 122606218076303) (lf 9224227824150619963546) (lf 123709622509721)) (node (node (lf 7527046286980976582794) (lf 3440913) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 10847144912192706764806) (lf 106115691421873) (lf 53332689936415)) (node (node (lf 46731190509573) (lf 3162419) (lf 46731190509573) (lf 46731190509573)) (lf 131403519221927) (lf 110514274869385) (lf 16577781959)) (node (node (lf 7969822190145161560200) (lf 3539297) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655847) (lf 132506252353681) (lf 61029808201775))))) (node (node (node (node (node (lf 90119) (lf 132507192058031) (lf 90119) (lf 90119)) (node (lf 32437539397643) (lf 3309923) (lf 32437539397643) (lf 32437539397643)) (lf 7986405399) (lf 745559)) (node (node (lf 110512261111941) (lf 16980353213) (lf 110512261111941) (lf 110512261111941)) (lf 122608365592719) (lf 68723570860077) (lf 123709622493337)) (node (node (lf 25839664226315) (lf 3277077) (lf 25839664226315) (lf 25839664226315)) (lf 127005875314855) (lf 106115557171361) (lf 6376054863)) (node (node (lf 99516339658901) (lf 3326259) (lf 99516339658901) (lf 99516339658901)) (lf 131404458746023) (lf 936859236700815496) (lf 62129454243881))) (node (node (node (lf 10000375941) (lf 13724936101521842143284) (lf 10000375941) (lf 10000375941)) (node (lf 837756402579759242) (lf 3178869) (lf 837756402579759242) (lf 837756402579759242)) (lf 66524279136297) (lf 14564368533)) (node (node (lf 2885902347) (lf 991297) (lf 2885902347) (lf 2885902347)) (lf 123708011454623) (lf 103916399599773) (lf 8255135771)) (node (node (lf 87420906365063) (lf 3244315) (lf 87420906365063) (lf 87420906365063)) (lf 792726454291169416) (lf 55530505150469) (lf 6510321753)) (node (node (lf 30238247673863) (lf 3178821) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849681) (lf 1053955576194228362) (lf 8255266859))) (node (node (node (lf 11208302727) (lf 136905775440087) (lf 11208302727) (lf 11208302727)) (node (lf 88521223397517) (lf 3473791) (lf 88521223397517) (lf 88521223397517)) (lf 106115288703129) (lf 103367511432038939215052822)) (node (node (lf 42332338626571) (lf 3187075) (lf 42332338626571) (lf 42332338626571)) (lf 29139809902597) (lf 35738356244527) (lf 68725987057741)) (node (node (lf 7600842271574581174410) (lf 3326245) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1053937981860438154) (lf 47834058006599) (lf 843877)) (node (node (lf 963870386419859607) (lf 3342667) (lf 963870386419859607) (lf 963870386419859607)) (lf 483383) (lf 12322920480632667160590) (lf 16175112365))) (node (node (node (lf 40134925950981) (lf 8255266875) (lf 40134925950981) (lf 40134925950981)) (node (lf 52231030431771) (lf 2031736) (lf 52231030431771) (lf 52231030431771)) (lf 3959775259) (lf 66526426882073)) (node (node (lf 112710479093899) (lf 3514795) (lf 112710479093899) (lf 112710479093899)) (lf 1026919682362613892) (lf 106115691405471) (lf 139103322218701)) (node (node (lf 6493974569610265067656) (lf 3391789) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 1035945575462789254) (lf 1876133)) (node (node (lf 101715094462601) (lf 3342675) (lf 101715094462601) (lf 101715094462601)) (lf 12416622741) (lf 114912858284177) (lf 62129856929839)))) (node (node (node (node (lf 1138823) (lf 1080995317913796814) (lf 1138823) (lf 1138823)) (node (lf 50029859659787) (lf 3211625) (lf 50029859659787) (lf 50029859659787)) (lf 16577405111) (lf 1794263)) (node (node (lf 110512261243017) (lf 974943) (lf 110512261243017) (lf 110512261243017)) (lf 8191210140627843104910) (lf 35738221912093) (lf 123709622395033)) (node (node (lf 25840603766799) (lf 3211543) (lf 25840603766799) (lf 25840603766799)) (lf 1384489) (lf 869299194305118384) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3473719) (lf 117110136316053) (lf 117110136316053)) (lf 8781442908838841073806) (lf 1663051) (lf 62129454227529))) (node (node (node (lf 13221666949) (lf 136905641205973) (lf 13221666949) (lf 13221666949)) (node (lf 1286173) (lf 3277175) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 16443416773)) (node (node (lf 9597722763) (lf 8389599345) (lf 9597722763) (lf 9597722763)) (lf 123705863938193) (lf 106115557138589) (lf 14967070923)) (node (node (lf 113810124972175) (lf 3375389) (lf 113810124972175) (lf 113810124972175)) (lf 32438747504683) (lf 112713432342661) (lf 123710025179345)) (node (node (lf 10256777044238889312262) (lf 3227975) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 132504104607917) (lf 1495245658989871172) (lf 2056427))) (node (node (node (lf 13355835527) (lf 2039929) (lf 13355835527) (lf 13355835527)) (node (lf 103914386186381) (lf 1245208) (lf 103914386186381) (lf 103914386186381)) (lf 136901614280857) (lf 14564384919)) (node (node (lf 42332338626565) (lf 3252619) (lf 42332338626565) (lf 42332338626565)) (lf 55528894275589) (lf 4362592311) (lf 68725718556701)) (node (node (lf 1224988445433233416) (lf 3326247) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 33538124898317) (lf 47834057990151) (lf 1892581)) (node (node (lf 13745439023113) (lf 3490125) (lf 13745439023113) (lf 13745439023113)) (lf 1532087) (lf 131405532684431) (lf 16980418765))) (node (node (node (lf 40134926082057) (lf 139105067032763) (lf 40134926082057) (lf 40134926082057)) (lf 10551960982613777399822) (lf 12685107355) (lf 66526963769417)) (node (node (lf 95118293082253) (lf 3424519) (lf 95118293082253) (lf 95118293082253)) (lf 25841275035655) (lf 105015911243935) (lf 139103053652125)) (node (node (lf 7674638256168252833928) (lf 3522861) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 61027123585063) (lf 57730333745221) (lf 7047274567)) (node (node (lf 119307817394313) (lf 3293529) (lf 119307817394313) (lf 119307817394313)) (lf 16443220149) (lf 123709085556937) (lf 7584210991)))) (node (node (node (node (lf 2483200005) (lf 1974385) (lf 2483200005) (lf 2483200005)) (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 5973385237)) (node (node (lf 7379454317793297612932) (lf 7986864223) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 88521357631633) (lf 68723570810925) (lf 9150562459341049888920)) (node (node (lf 43432789794827) (lf 3326231) (lf 43432789794827) (lf 43432789794827)) (lf 10920940888539839889416) (lf 869298094524989600) (lf 123710025097375)) (node (node (lf 954848893111279748) (lf 3244349) (lf 954848893111279748) (lf 954848893111279748)) (lf 97318524526761) (lf 50032947060747) (lf 57731139051561))) (node (node (node (lf 1543577607) (lf 1117027413064843444) (lf 1543577607) (lf 1543577607)) (node (lf 51131384569883) (lf 3187075) (lf 51131384569883) (lf 51131384569883)) (lf 66524279021593) (lf 1761367)) (node (node (lf 10403045515) (lf 8389533761) (lf 10403045515) (lf 10403045515)) (lf 123708011454617) (lf 139101174472861) (lf 14698504347)) (node (node (lf 113811198697611) (lf 3359007) (lf 113811198697611) (lf 113811198697611)) (lf 32438747488267) (lf 125908377247941) (lf 123709890896033)) (node (node (lf 118208171548823) (lf 3375433) (lf 118208171548823) (lf 118208171548823)) (lf 132503030800529) (lf 12249052438445024641036) (lf 15772246187))) (node (node (node (lf 13745036271623) (lf 136905775554745) (lf 13745036271623) (lf 13745036271623)) (node (lf 8117288054694580748428) (lf 1409068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614182553) (lf 16577650887)) (node (node (lf 24740957888517) (lf 3318163) (lf 24740957888517) (lf 24740957888517)) (lf 95119098552453) (lf 34638576082975) (lf 123709890977997)) (node (node (lf 149534722326536) (lf 3457321) (lf 149534722326536) (lf 149534722326536)) (lf 1351112876580225036) (lf 12027736550504854511622) (lf 1876069)) (node (node (lf 48932092846103) (lf 3457359) (lf 48932092846103) (lf 48932092846103)) (lf 3825639461) (lf 8781587041621250719886) (lf 1135039063198040236))) (node (node (node (lf 92919001325703) (lf 8389369917) (lf 92919001325703) (lf 92919001325703)) (lf 122608365609119) (lf 12550758555) (lf 103972048137830297584173128)) (node (node (lf 6346382602072256233604) (lf 3178765) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 56628003266567) (lf 4362575929) (lf 6510338139)) (node (node (lf 46731190542357) (lf 3457327) (lf 46731190542357) (lf 46731190542357)) (lf 97318524510375) (lf 12101532535098123534344) (lf 16577847527)) (node (node (lf 7969822190145161576596) (lf 3408225) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9002857885867424645268) (lf 132506252353737) (lf 61030076637231)))) (node (node (node (node (lf 9463472261) (lf 16174948529) (lf 9463472261) (lf 9463472261)) (node (lf 102815008776331) (lf 3441009) (lf 102815008776331) (lf 102815008776331)) (lf 1515577) (lf 102762974726248130400518164)) (node (node (lf 1006739467) (lf 1024097) (lf 1006739467) (lf 1006739467)) (lf 106113677910169) (lf 95509714830349899919687708) (lf 6241869851)) (node (node (lf 43433863667727) (lf 3473689) (lf 43433863667727) (lf 43433863667727)) (lf 97318121808009) (lf 42336097181701) (lf 1008928926708908190)) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 120410416455883) (lf 66527500509225))) (node (node (node (lf 4765048839) (lf 8121147447) (lf 4765048839) (lf 4765048839)) (node (lf 10478164998020038606860) (lf 3416479) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 101717107875993) (lf 6376054855)) (node (node (lf 13624369291) (lf 8120967233) (lf 13624369291) (lf 13624369291)) (lf 1351717) (lf 7084401006900703232156) (lf 53332555817037)) (node (node (lf 113811198828687) (lf 3178789) (lf 113811198828687) (lf 113811198828687)) (lf 102816082665643) (lf 1026932878649892996) (lf 1013431976714764448)) (node (node (lf 100615985488007) (lf 3539273) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827497320592) (lf 8117504253868195217548) (lf 16980467917))) (node (node (node (lf 13745036271621) (lf 1121531563521802424) (lf 13745036271621) (lf 13745036271621)) (node (lf 8117414157133615890572) (lf 1671244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 1777753)) (node (node (lf 86321394720907) (lf 3416479) (lf 86321394720907) (lf 86321394720907)) (lf 125905424130181) (lf 4228309039) (lf 139103053766813)) (node (node (lf 114910844559501) (lf 3260715) (lf 114910844559501) (lf 114910844559501)) (lf 11611234469) (lf 127008023060679) (lf 6778560549)) (node (node (lf 10330573028832560988168) (lf 3195219) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 3557072917) (lf 123709085573325) (lf 1135039062795190444))) (node (node (node (lf 92918464454789) (lf 16980599005) (lf 92918464454789) (lf 92918464454789)) (lf 122608365592731) (lf 1548349) (lf 136903762043081)) (node (node (lf 7527046286980775231620) (lf 3457297) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 10847144912193109417990) (lf 106115691421857) (lf 6510338079)) (node (node (lf 46732801122309) (lf 3195187) (lf 46732801122309) (lf 46732801122309)) (lf 105015240155279) (lf 119311039013063) (lf 16577781927)) (node (node (lf 1269787) (lf 3162467) (lf 1269787) (lf 1269787)) (lf 3825655831) (lf 8265082710607389065360) (lf 7449731119))))) (node (node (node (node (node (lf 141837671120900) (lf 132507191861423) (lf 141837671120900) (lf 141837671120900)) (node (lf 50029725442059) (lf 3342691) (lf 50029725442059) (lf 50029725442059)) (lf 93696104730989123407757334) (lf 185823505596500)) (node (node (lf 92919001391241) (lf 1139548161054572732) (lf 92919001391241) (lf 92919001391241)) (lf 7010483411371519295630) (lf 68723570860061) (lf 136903762026697)) (node (node (lf 43431850270731) (lf 3293461) (lf 43431850270731) (lf 43431850270731)) (lf 127005338427527) (lf 106115557105825) (lf 52232641437727)) (node (node (lf 117108525703317) (lf 3424565) (lf 117108525703317) (lf 117108525703317)) (lf 131403384938639) (lf 972888033719779464) (lf 66527500755017))) (node (node (node (lf 11074117765) (lf 139104933028069) (lf 11074117765) (lf 11074117765)) (node (lf 981871590655615114) (lf 3277173) (lf 981871590655615114) (lf 981871590655615114)) (lf 35737953542185) (lf 14832804037)) (node (node (lf 5033385995) (lf 925793) (lf 5033385995) (lf 5033385995)) (lf 106113677893785) (lf 139100906021037) (lf 14967087323)) (node (node (lf 96216999387271) (lf 3277083) (lf 96216999387271) (lf 96216999387271)) (lf 828759099802173576) (lf 11953940565910847266820) (lf 1585320401457348696)) (node (node (lf 30238650327047) (lf 3293509) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766697) (lf 1053962173263995018) (lf 7181262891))) (node (node (node (lf 13355786375) (lf 136905775440055) (lf 13355786375) (lf 13355786375)) (node (lf 86322065875085) (lf 3506559) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184565) (lf 14967054551)) (node (node (lf 24740957888523) (lf 3195139) (lf 24740957888523) (lf 24740957888523)) (lf 55528894308389) (lf 4362592315) (lf 53332555702301)) (node (node (lf 7600842271574514024582) (lf 3211559) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1053944578930204810) (lf 56630151028807) (lf 876645)) (node (node (lf 963870386017198214) (lf 3375437) (lf 963870386017198214) (lf 963870386017198214)) (lf 168229171806260) (lf 12322920488879339945998) (lf 16980517069))) (node (node (node (lf 22541666230281) (lf 8255135803) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551816850382935736334) (lf 2064508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 94905178124558541550600218) (lf 53332287332377)) (node (node (lf 86321394720901) (lf 3547567) (lf 86321394720901) (lf 86321394720901)) (lf 1026919682631049348) (lf 106115691372719) (lf 123709890863261)) (node (node (lf 7674566190327676371080) (lf 3440941) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 1035945575865442438) (lf 16443547813)) (node (node (lf 119307280507017) (lf 3473749) (lf 119307280507017) (lf 119307280507017)) (lf 16443187381) (lf 132506252353743) (lf 7584211047)))) (node (node (node (node (lf 9262121092) (lf 1080995317913600174) (lf 9262121092) (lf 9262121092)) (node (lf 10404369013426366930954) (lf 3260777) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12819292327) (lf 14631485652)) (node (node (lf 6198790635083801870468) (lf 909407) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8191210140627843072142) (lf 68723839311917) (lf 136904298930329)) (node (node (lf 43432789811215) (lf 3227927) (lf 43432789811215) (lf 43432789811215)) (lf 57727112241189) (lf 869299194305118368) (lf 123710025195679)) (node (node (lf 117108525670533) (lf 3391803) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715651726) (lf 50033081294923) (lf 62129454227497))) (node (node (node (lf 13221798021) (lf 136905641074869) (lf 13221798021) (lf 13221798021)) (node (lf 15944730714125) (lf 3309943) (lf 15944730714125) (lf 15944730714125)) (lf 35737953443865) (lf 14295802005)) (node (node (lf 10403029131) (lf 8389599329) (lf 10403029131) (lf 10403029131)) (lf 123708011454621) (lf 139101174472885) (lf 16846151899)) (node (node (lf 113811198713999) (lf 3391773) (lf 113811198713999) (lf 113811198713999)) (lf 25841543503883) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 10256777044239291965446) (lf 3260743) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030833297) (lf 12249052438445024641036) (lf 1925323))) (node (node (node (lf 11208417415) (lf 66528440295513) (lf 11208417415) (lf 11208417415)) (node (lf 121508719730843) (lf 1277980) (lf 121508719730843) (lf 121508719730843)) (lf 106115288604825) (lf 14967038151)) (node (node (lf 24740957921293) (lf 3260675) (lf 24740957921293) (lf 24740957921293)) (lf 10773348927599102173188) (lf 35738356146207) (lf 68725718491165)) (node (node (lf 1224988445433233416) (lf 3375401) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11068316684945203691532) (lf 56630151012359) (lf 1925349)) (node (node (lf 31337759301653) (lf 3539277) (lf 31337759301653) (lf 31337759301653)) (lf 12483739828) (lf 131406606491791) (lf 16980418733))) (node (node (node (lf 84122371432583) (lf 138555311341786) (lf 84122371432583) (lf 84122371432583)) (lf 10551960982613777367054) (lf 12819325099) (lf 53332287234073)) (node (node (lf 112710479126669) (lf 3457287) (lf 112710479126669) (lf 112710479126669)) (lf 56628003282983) (lf 105015642808479) (lf 8265136760400524181660)) (node (node (lf 1220629) (lf 3359023) (lf 1220629) (lf 1220629)) (lf 11142112669538808283150) (lf 12101532535098123534404) (lf 7047274535)) (node (node (lf 119309428007049) (lf 3244381) (lf 119309428007049) (lf 119309428007049)) (lf 12148056213) (lf 114912724066449) (lf 62129856700463)))) (node (node (node (node (lf 4630683653) (lf 202317723713640) (lf 4630683653) (lf 4630683653)) (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 16577388711) (lf 6241820741)) (node (node (lf 7379454317793767399558) (lf 14093861976347205419070) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106113677910173) (lf 68723570810909) (lf 1794139)) (node (node (lf 25840603750407) (lf 3375385) (lf 25840603750407) (lf 25840603750407)) (lf 10920940896786378440712) (lf 1613893) (lf 122610245034143)) (node (node (lf 954862087519273109) (lf 3350935) (lf 954862087519273109) (lf 954862087519273109)) (lf 106114751783085) (lf 58829040082955) (lf 66528037642313))) (node (node (node (lf 4764803079) (lf 1135041811574325428) (lf 4764803079) (lf 4764803079)) (node (lf 51131384569877) (lf 3195259) (lf 51131384569877) (lf 51131384569877)) (lf 106115288719529) (lf 6376071255)) (node (node (lf 11476787339) (lf 8389402689) (lf 11476787339) (lf 11476787339)) (lf 123708011454609) (lf 103915996946589) (lf 16846119067)) (node (node (lf 96217938911367) (lf 3440927) (lf 96217938911367) (lf 96217938911367)) (lf 58827026554891) (lf 117111747289221) (lf 123709622460577)) (node (node (lf 100615582834823) (lf 3408201) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 1495245658989821964) (lf 16980517099))) (node (node (node (lf 40133315338247) (lf 136905641107641) (lf 40133315338247) (lf 40133315338247)) (node (lf 8117414157133615939732) (lf 1425454) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084382990303170461848) (lf 14430036119)) (node (node (lf 42334217674757) (lf 3326211) (lf 42334217674757) (lf 42334217674757)) (lf 125905692598437) (lf 4228341807) (lf 139103322218715)) (node (node (lf 97317584773263) (lf 3506473) (lf 97317584773263) (lf 97317584773263)) (lf 11068316684945203691532) (lf 118211393167559) (lf 7047258181)) (node (node (lf 48932092846101) (lf 3490127) (lf 48932092846101) (lf 48932092846101)) (lf 3825639445) (lf 8781650092566125297806) (lf 1080992568731861164))) (node (node (node (lf 110511187370119) (lf 68727329235005) (lf 110511187370119) (lf 110511187370119)) (lf 87421577519247) (lf 16845856939) (lf 123709622509769)) (node (node (lf 7526974222789667537028) (lf 3375377) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 56628540137479) (lf 1441187619047702584) (lf 53332690001951)) (node (node (lf 46730922074117) (lf 3506479) (lf 46730922074117) (lf 46730922074117)) (lf 97318524510351) (lf 12101532535098123517960) (lf 16040911047)) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 123709085524113) (lf 7449927759)))) (node (node (node (node (lf 10000343173) (lf 132507124760752) (lf 10000343173) (lf 10000343173)) (node (lf 120407194820747) (lf 3482023) (lf 120407194820747) (lf 120407194820747)) (lf 35737953558569) (lf 14832836821)) (node (node (lf 2885787659) (lf 1024065) (lf 2885787659) (lf 2885787659)) (lf 123705863954585) (lf 106115557187757) (lf 6376087627)) (node (node (lf 87420906365067) (lf 3522841) (lf 87420906365067) (lf 87420906365067)) (lf 101716168319113) (lf 46734143692805) (lf 1008928926440472734)) (node (node (lf 17044108140551) (lf 3473729) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 113813212455051) (lf 108807751488355205487820840))) (node (node (node (lf 79187223900077411688054791) (lf 7986667575) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 85837127663780156267462668) (lf 3473789) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 136901614297257) (lf 6376054807)) (node (node (lf 1155085) (lf 7584096321) (lf 1155085) (lf 1155085)) (lf 29140078370853) (lf 9298023808194401697948) (lf 68725718605901)) (node (node (lf 6420178585566483398790) (lf 3227941) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218878664843) (lf 1026937276696404100) (lf 1013431976714698912)) (node (node (lf 118209782210711) (lf 3244363) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827363070096) (lf 1695823) (lf 16980467885))) (node (node (node (lf 22541129293829) (lf 136905708208312) (lf 22541129293829) (lf 22541129293829)) (node (lf 1302559) (lf 1687630) (lf 1302559) (lf 1302559)) (lf 4094124075) (lf 53332287348761)) (node (node (lf 95117487743115) (lf 3424517) (lf 95117487743115) (lf 95117487743115)) (lf 125906229436549) (lf 4228309023) (lf 123709890928845)) (node (node (lf 97317584773257) (lf 3309867) (lf 97317584773257) (lf 97317584773257)) (lf 12684992683) (lf 127008023109831) (lf 13134604255219358924836)) (node (node (lf 10330573028832560971784) (lf 3227987) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 93091568025198314593222676) (lf 114912858316945) (lf 1957999))) (node (node (node (lf 110510650499205) (lf 16980598973) (lf 110510650499205) (lf 110510650499205)) (lf 105014031999119) (lf 35738222026797) (lf 136903762043033)) (node (node (lf 7527046286980976582788) (lf 3490065) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 100617059377319) (lf 106115691389105) (lf 6376087631)) (node (node (lf 10182981059645284720644) (lf 3227955) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 131403519221903) (lf 119310502125705) (lf 15503777959)) (node (node (lf 17044376608779) (lf 3195235) (lf 17044376608779) (lf 17044376608779)) (lf 4228309031) (lf 8855378520966094717072) (lf 132507192090831))))))
set_option maxRecDepth 524288 in
private def p652023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ac46e89d1139217242e385b716ff15242a28b7b8b1e164c5564b7189d2144a0f8c2a516e22ae40f887430e7e1a14387860e83e30a940f8844508720f3c25184e5103a14425bcc54305d21e020f8c5e70bea2dc41528b7516f21a14396860f03e206cc1e784af16f507c65ba8b7f03e22e041f58b7a97030f3c274851305160a3c1d18217043e066c004814296ff2dd45bd84af079e13a4289828b051e0e8c10f8b7d8082050a5bdc81d0a292de61528b7515721cf4387860f16f22ddc0fc4b7996ea06cc14183cf095e143a5bbc1f5003e061c0c68093001a01045b94b75894613942874b7384520f3c274828696e30a94304860d0cf61c4c0da873d0e821ba42fa85e716e207e40fa801f0126066c0068041079608a41444b71888a10e41e784a309ca1444145828f074608740a180090082066c0f9408382d205b408f8aea80ef01dc041800e920f23544834b6f8aaa001c4d58a39118d2d560358152930b261430388d913c92b8e4c083c68f8f2d5452e87c715c52db6085854902a615c4582cb5711f529fe53f83c68def1bdc5828180824b047c0924b6b91ce24ea46bc00711b2235a5b4c8c9135513be27783ce96cf0f1c3a5898116cb285c5014b63903e1f243e08aa10ef21dd4191885b10560b9a53fc00714fe26021c7c38f14ad2d8620c81c696bf234c4f98a0496bb1a24414863296b71a24414886096b324e4598ca1f13a9185630a8b4e85370a6c5984b57946626e217fc39507220e3c17f833d079d2d5645f8a628fa31f4452a4b4b94ba2d2c52a4b09961205fa5a9cb2911ed2d461e388d913092d3e582817e969b290c4e848f5800e23d451a88c296971f2c5314b4983ea2b845a3c41910bd2cc6598806f02d90d061a08a56968b174c52f407b80de01ea5a1cb4315c12cce5998a4c824b04940074aeb80e22baa5a1c61f0c1d2cce33f81b503e92cc60b4816d023e01ea58bc41d15e7187c3148860845f02fc1178af3162e293c0b781fd055e09543748a670dc61b64307825316362b5c56ccaab08762b62569c2af09d22b4a58bc0bf02de07f41178a4f15e6296458b8b3104b52c5e1178a59149e2ccc58b87c3913e29623dcc7b90f852d060a98371167f2bb447b4b1794ce12ec52a80d314ba22a458b4b3d94ae2006400881e96771eec3a94b3993e624a259bc10f02a52cd62fa8a5a96672ccc52c4acd87c211a45664b3395e608bc527816f017e07f452582ad04aa2cc63748b2f913e299a594ca4312692bce5308af3114e298a57cc8eb11ed2bce57c8b29045e293c0b780bf03fa2bcc25a825b0dda29740698b0c965b28a44214b11841e2c443034b2b94a60bfc52b4b2995ee2982593c2ed06dd2c9646580069647054c56fcadf09ed2c8647188fd02a52c7e2bb85710eda155258ec007161f083c58788ca8fff1ffc40187529637128425683ce9257236449543f9834209bc1fc81dc963324941074b178f8e298a58aca2b13bd2c4e2078780936b274452189b48f871f0c3a94af995f208bc5278a4b05562bca57ecafd041e2c464ef8b0f945624922fcc5f914b52c363e48a54961725ec1e34b09920a2c1e53f80068997132c0d3826e960b181c4818a3513b5200640288010f8a1d4a581c36506452c0640288010ea52bfe51a8920811b02345294afd8cbe199c303464b90b6192c4304afb943e23f256fcadf11f9268647389a095f305bc05f822f149e07f41298a6115e612d457bc89d14cd255648e8a1f12a92bd642f8a6495e729844558a5895e321645324aef90c22992576ca4312dd2bae03e800e95d3083c1e38ae7924a2b96515897e95c722dc53344b7896e12941e74ae183ea07ec02181c895bf287c4cf4add9466246a56dc8e712b12b66424885e837710e40dd8ad495af22645324a419486290256ac67b03e92b4e36c86e30c1e06fc389828a80ff01fc52d4ad18d4e187c567c6470c1d01ee03d800e959b10241e74087810e294a565c52d0b152b26555885e958f0f2c1e68456958b183c55c86e314ce12445274ac38a22145427284e9088e0f3a560cac10e821cfc36b8aaa95831c3c3898aab15721d0a55fc7410e7e1aac5554abd86d2295255dc2b303f107360e681d10aed2ae637086d70c1d2ade2fb86e9055a29aa55ac5f70d1616223e7c7cf14a912a625c84a9079d2ace0f88a4c9563209c42d4aab8cf22aaa557c17102ea2a02556c51d0a322a060038a810c0d2aae341860e9553049c090800e954f0404097826d0e16297a19ac33502260dc2552ca9b0b0a18842a04aa380a6019c0348a5314b60ea440f87bb0f8a1f2c54d87530eee1de42c283250c4200bc2a04aa18f821edc3a94a9f8c9e183a54ec23b0d961b043034a9b8f56162c2c4876315331ddc3a94a97947a272254ac2c306a52a4e2f587270df6297a548ca670f8e2972547c32b06a92a36502874a95170cb41b84a89946a2892543c6d50c1d2a1653e881e8eb71d6c1ac4a83800e23544694a8193c229fe50b88ce8f7b29743de8a6694fb1eac19483270eca1de43a94a7b886e110c1e74a799002295a53bca3d125d29d6430885f1056211c1e74a73889610fc1e74a718cee1a0430742a38546292a537c7c314b929b6345868f14b6293403681de94d71a2c3a14a698c620fcc41a430394a60c0c52b456f8ba2176405c85a6806f15dc2b780370aa9) (q (ReplayFast.packedGroup 6 0xbb42118406849f127c25583ce840f1ca45268a51054a2994569824f14a614442758a571132299c1038b0c905f296452e8a6307460ecc1d68a5714a629544178a651116081e21a80d300ce197455c86e90c6a19dc5278a5b0f3a055447b88fb11d62384478891b12a626e40ee81df062e15d4201803902e205d417781af121a244446488d1118e27744d780070c0e15541038593020e0cbc055482f94c629641d68a5501a60ecc52980670746295c39986bb14a20a945608aab14ce1a5c36c8a4f0932055447b88f911d623744c4892f12ca08f41208355014a1194108817102e605d449288cd119625fc4ef8007078e181c1768423034a20fc26e8406849729345288a59054a2974531824b0e821cf42fa85e70d76296c52f8069105e22341d183b3075a295c5298a550222034c0a788f711f223ac46e896f1392224c44786ff0e0a0dc41b9832f05da28ea446ca4d14a20a9412587410bea296c03485e714be1cf452e8b7b14ca19cc5698a53049e10d43ce85110a2a130c27484eb08b6295c1e881110ffa2264446870514ce1ba452780d1029e23dc47d88eb11c225bc48d8953137228c41b981df03ba0c642bb885105d60bb40ba875d035e2094544890a96f72b0c5c78b1b16f60f3c25184e508da0a2c1468049038e182430686f096f72b0c2238b96905f29345318a5114b20a9412587410bea296c03485e714be1cf435d8a5d16f6299441784e909ca13ac1e78a57088e04445c68ac3172f0fb44304b8d888e0ecc1d68a5314aa2184069882b029e299c47c8b8d11ba14644e485b6905f298c52e8a5114b20a9412587410e7a2dec5328a4d0bea296c03485e714be1aec4178a6715721ba431a8a4f01a22e5c56184af09462e3c1e74b978746055452b88f711f204443fe88eb11ba27444e485c90b8e15245cac58f0b2628ee55685b6905f294412582a50e821cf452e8b7b14ca29342fa8a5b00d2179c52f86bb10e620bc304860d0de228ec58d8ac307460ecc1d68a5714a629540888b8d01a614640a78ad98b6e2a5c47c4a3b8c1a2b62417ca51054a1d0439e8b7b14ca29342fa8a5b00d2179c52f86bb105e183c36c86ab149e0a2c14680d1009228ec5c781c696f717d452d85e714be2074526867300d20a945698a530f3a093c28884c309d6295c08887fd1132299c55c86e90c6a293c068815511ee23ec47588e112de27444dc83730b8e15dc1768b7a849f213412784e909ca0f3c257888a849f144c1f0845b079a102c145828f0d56093c05a822895a72e4c445c89914cd092e52e8a51054a293437987130e2a1c3c3078a5f049617d452d8069105e299c5698a650ce62dfc4458a531727289c25784a3079e29ec5b84a278a2a14442728a7a911729345328a670f922954069879d086a01a43398b7f0c22055447b88fb172223ac470858f13a2254c4dc8a3106320c5c2ba82c3057e0ba42a38b930b8e1fc4445874b10a2280c41288d1144d2e4e080811114ae13ac40c8390972323dc47d88eb11c227444a989b9063215d42bb82c30a8e15242a28aad0c0e164c08389e10b8e23443f88b8194061d2a5bfc3a307660eb452b8a5314aa04443fe879d01a6053c47b88fb11d623844e889b90b92171c5bf857695a720a4430844708760f3c251881d158520be034861114a222645328b8114a62e345618b8f105e10742238ad3079d2e3e274843b0a252e361d183ad14ae295408887fd01a6053c47b88f911d623744e88965139217242e385490a8a163c2c98aad0c0e16dc4f0887511a20d6446782c1000d2b4e22e806908fa2c6c24f8a4f14aa0344367815511f223744978965139208f41ac85b30d46029c10882c30b22249456988cd0f162e16500874a905f01a4430882f079e139428785131636293c06886cf14752e061d984510a26218427484e5105e0f3a125ca510e1e1c4c30782a50e862ae43148a671132092c5324ad388ba0344528806714762b0c23e849f14aa055447c88fb11ba238449789651392254c11e824106aa16cc18b86a3014e05c41088925124e233446888cb12ba001c176833a94770e8c0aa8a5711ee23e408887fd1701092e43088590876212c3a687510eea207c1d687da83e31c5452f41bb83760a9422783b30a2a144c27484e5079e12bc1f68a6711322994347886083770a9452e81f114ce06ec387824b0e7a1a3c56b424b8e1e1a5c306860b03e2299c35d86d90d56293c12581b315ae1a3c2298a3b10be218441b874d109528ee0f88a6704962b4c22281b114a60a94525874103f617d42f380530126296c52f800b14760a3428983a3028528ee06884c309d6295c08887fd1132053c53288f711f2218447588dd10420fb44b789d1139228ec28a837106e60eb41768a5509320cbc2db8879155a22245c1c5450b912b4e22281e307e6218456b424b854a0a2c27484e5079e111444c8a650d1e07d41f98860837729740f88a6714a60a945258b83170a183c33d81b50e7a1bc45c481bb030a092c56983ce837706ec56a8b8b888a0f3a5c4c4e5042a0a2a5c2ca4b14a607c45338b83054a1a1439e8b85170f114c56b4b8595e62b5a5c1c2a50de61c4c38a860f14be1a1444c8a6508a62bcc3a185f514b601ac430882f0c6207d40d98283079e144c287849f0746128452a8a57149e034c08887fd0d9e053c47b88f91703) (ReplayFast.packedGroup 6 0x12de41984b68ba7174c2ec87b30b4d20ce1d4852f903e1f143ff44b7812e090c05e843d096e061c0c7862f013220cc00744b7812e090c21e83610c6612dc297879087270e4c52b47918c1618243a1873905321c82297c529017a025c305852f0f76169a25bc0970486129621e8ac5013110f63058a710d0a0262121c0ed0f21025e05e83610c1601040078023003a007c3198aab14ca025c14c825d097612c4533821991622962071c8190715025e1b080bd0082003c011801f0c661a143058a71003a038c1568097027e0ea439b880081c7095412e84a5045502f607180bd04320ab42fd82550c4a1d0a10cc0e3017a0864006800b0122023c1d48243055e296421e84b704b5217e137826d033e2c7225bc4bb165d10f62fa860b14e218bc2c187c5153109260d0819f14fd090e2fa860b14e21d0a10cc2a9030e095205ec0e3001a002c05d80b504321e4405e84b7079e064412e82a9011e0ea41698368817b038c05e87cb016a1e4405d800d00160d84305885f087a29c42fa8243160614bc047863307520c7c1248368887b00340058091087a024a42fc7cb01c602d43c880bd0176003400583610c16217c53885f504862c0c04783a90a5e18cc2c182490ab20da416b8b3a8a5f14bc2bd87ff0ba92c0e2fa860b14e22b16154874290bf003400583610122024c34282a9030e07d41d48633082a14f416b83228f2317ec1d78ba88487003400583610f2218cc0c382430e8617d42fd80908f23084c30586090f2220b639087388f23002c2fa83678f8a14f21b0c6230c620d9c1b082a904ba12dc5ce8441168e07d2316c7f10fee1d2a1ccc8d117010d861b386310c4618b41cc882d10521e4425b84a516061d0c156885f0132160c1b08a99903e1eec54c485f875229cc40f8ac510bd2c0e2fa85fb01320ea4539885f082e2c0a5d3cb5304d91e463c88a66958b1eec3ba87528f23097415787c287332934311862d14ca2e9c1d683a9075e0e6452c8a4b14ae10cc04c85f50f22023c419c0470b051e4631683670bea18c4311860b0c12014c004800b0f2211f4419874d0b06159c5d78a5105322b125d7c4cf021a2c8a04cc0990012025a5d3c3670c62182c5d38b9d87da2e725d6c1af1757181c4868a3913b92d7e3a58b5f000d2ea61568168974f096c3c880bb06d20fc45ce4b658dfe1c143034b17821e1c2c5d1479184b6097414c822b07962e7222cc6730f2215da1b3cb17003a038c007804701da188c3168b6508b20074071800f008a0d9c1d4832290670fb425d883288b32c5c00e80e3001e011c07686230c5a11645b2494d91aa15c4469851d000d236646c894c974b0f1c0d7897d147224325d1c14d11ee23ac4e885c90b8e151c5cfc545157d11663188b9f07ce11645398b9c88b329641f383cd08b220a45974ba1867a0e225cfc3a9055e12c42888a7b08e2095a5b2c0990bea160a58bc01d01c6003c020804301da18c431182a9162e2e7c25b84a5049a12c42048441050e29645b28a64973f188c154873d0e86179c318825707ce2e7c3058609042a1c825cfc3cf08822e763e487c510652e6e2e38b99829e2be657c89d0972f0e645314b8d85fa2dee1e38947147225f25b2c6290c62188c305822b0e8617c407b80f904ae12ec4588a66962f07d40fd804301030074007407580ea02040074ad383ea2932562c7150e752afe2c78591119b181c3a58b6513c123161528512905f1fbc40b424b8c1e2b1458b8b22840f1dcc3b785748377294452e8a631496296415281bb149a092c10388cd14ae20bc555868b0d2e1c3c52d873f00d220743998ac3171e139423e8b1b049e0f3c5278a55095e299c36788c4903b20745314495892a0d62544c2eb09ba0dca51dc6c90b6d262650188cf06e20dcc197833105da0bbc003874b0596246e3ca831891c30cb426b8370905f298c5288a59119a295c32e8a4d054a29944178a7114b601a448d83b314a610d44c4871511c126265318a59054a1cfc2f388e194be0ecc529879d075a29540698111029e23ec47089b90aea15145bf86ff1311246e5328a5114b20a94531891b0e7e2b4c2f38a5f11322994529879d149a10d40348a6314ce1f2452a80d302aa23ec47089b90aea15143fe811100d2034c0aa88f711d627444c486ff0b1e171a4c4c8fb11c226e42bb851912a60c5c17688f711d625bc3fe811117222ab4449832f06e1246e526806914ca0a9437987130e2a183c52f8611022222643fe8a671726294c3e484350f3a2954069815511ee2e44475858f13a2171a466c65d149a0a9427583a30a26144420e873314ca20bc5388a5b00d2233437987130e2a183c52f86111132299c25a8b930966293c5298a5501a21e740aa8b9111f2163c360890b91ba27242d948cd94ca0e8c27585110a260f84569845b079a102c145828f016a08a425a888a905f182c306870f0d2a17d439f4733854a144428983e115562e3c33c870f079e11b44664207849629345288a59054a297453186bb0e521ccc417820715562afc3458ac3171e19e434b86d914b611f45278069049e29544628a5709d62336145828d0092071a462c0d102aa23dc47c88eb11ba26244978965139208f4120817102e605d41ac83550b6e1d74197832d0422248449288c5119a24f4465897f13be001c1e38607107e1374167888d834a))) (q (q (ReplayFast.packedGroup 6 0x7ce0f98a4c8e3b27e447f443d887a0f1a040c0ad010117d636f8a868a2317b439f87410daa29c2143c449009e0a1a25fc16d01d604940b54491930a0f1a224c287051a194c0e34445821a13845a044398f922bda1d4c33d09c60e2a1b4c041016e003a18dc32706460084173428b8e3a183438f421986aa0d641968331057e0b0c5b341f588722e2a071c28714a1025e04b861f0c5620042fa85fb0e6a038c05e80990f960864010800f00862b640fa4219812e1b7c37188010bf617d407180bd0516026439a8a4f0c122ae4533821908fa12441b48a590a2a10e4222851108de0f3a145c01d01ed086640085f50bf6038c04c80970dbe29743718a4f1496034439a872b0c122ae453386bb04320a2c5c38a588517079420e8a4b00a6055447c88fd11ba238c497899f047a13dc0fe84c30516134c5284219900217d42fd80e30132025c39a86091572299c10c8a591162092e5798a648433187c31581f50c161824289836508222d0a071c0970c122ae453386290c16038c18d8a650892182c04b86291002038c18d8a6504961cd41d486091572299c28a821886cf0b4c1fa431b88aa1eca125c0e3012e1b8c400873507521b7c3048ab914ce18ac30f824b06360d9c224c44f04310d9e315861f0c1618240fa8b4308220f3428984be86370f242248ae0849717ec533881504be222a071c097100217ec3048ab914ce1b7c40a8ad704be038c4458a6481c7025c3718a4f0c122ae4533880107521cd456b828514b212442fa85fb0dbe1c845258a5d01a2179c52f872b0c521aec30580530f66112c539831b01c6295c088814d049623e426188dd125e08f40fe8b7d0519038e1b3833d01c52b5e04b86e3100217d42fd86df168e1c8452583a90bce297c3048ab914ce18a4305805314a20e440878ad714b222c453287b314e60c6c12584c3099e2e065d08a5695af025c40087350752182455c8a670c52182c5c087b315ad2e0618f8a7b093e1444237836886cb14541b2851296ef242c4da4b7391ce247a400c7cb1002207a42cc43b049d20063e580970c122ae4533861f0c5214bc40087bb10261dd442c8ad696e308040ff8a7e958b068c5624b2f93c2181a573c36915b31f141f182e485130a245284a99833a23ae1458a5091930a943a047cb875a296404b860915722cba046c08d149919960d1866503b90a6e14d8a508f871e440aa472180162b621ffc1710035090e1e38ae70421025e12180f314be1f2c04b428586da0ffa079c5e71065025e0798243075216fc04b8a4b0bf62bac06f87c914ce1c8439f82b70f85025e3058097149e090c1428a5b01e62aac532861114ba03440a4830d102a014c3dd87c90f8a1d4c533876b0d9e0be4445c8b103751c8630586090e5e020c39043ff849e289a1b6c43716e10d96274824e81e7025c527888b0be229743e48a670d9e1f143dd87530ed603cc2fd8a4b01a2182c12182850bce297c52d83a9061a184402982f914a22a6452c8a27093e093c1b28a7b060a0c8a079c88b0be2297404b8a4f0bf6292c068860b04860a142f38a5f14b60c3430880530f761f243e2875314ce1dac36782f914a20a9407942f9821e053447b88f911d623744748935139216cc2db85930b22146c28e874b157e27fc50287070a8a232446a8ba3128e234c00381a9007e09bc1ff836d05f12d1e00e8ad901ed1e1e2a387870ae92cee28d85b69117090c39c874310661f244458a6695b30034048488b8c16182439082a50f850a161d4805314e217d4045881f1066292c4008a5f0f961eec3e487c514ae29745338753022203443678251029a145c56c42438c16090c1428a710bea1d0a142c2430c160a1404c85fb0e862aac53287c911152b1630389e1142e067c4678006936b17244da85749217151c2a28715157e242c4e94887840607fc556482d952e26da38ac5c7173e172225bc5930b1e1514540428584861a143a185fb012e179c39e84b714a20a1407944ef910e299a142c0bd0d0a182c1d684ef050a0a0c2728b73088a2dda277c511118a10e412744b78c12182c252c25f0e4110f64c189f313c50e460208140848f151431d85748487091c21e82430c16182454c8a59056a0a9404c85f510590d86068815484a31ddc2c1424d8722295a123c2b701e5090e2f3824302be14ba122c00b001a0252121c5e7012e10f439c871504860ae41d6852e84870ad4079ca9914b102f6005800d0125025e04b8243158a02f42f38833094902f604b8243096e0d843e48a67017a182c0798251048a091c1268633155610f453283a909de08ac2388511043113be1d4824d048a1f245338a27043109463e48a6704a213bc25887c289df025c14c8243158a1f245338257030e02641d48a270f8513b652b836789da13ba128c4b70c1618241b3862504a21c8439e436781e60d843e48a670c1618cc5558a6506ce095c157821886cf12c410c40f3958a12dc079801d06cd2c0e2888a588883110422683ce958b12dc305860914e217d43a1873905321c841b1852e8f23239c48044b7896e17c42fa83610f22293434281870c66008c1b34791896e17d404b8243039602641d48a9914b20abc25885110f2209642388a7a95331f2459747b3955621823c8c2af0962145225bc4b70c161f24533879115562b5a03cc08500f2003a1c6c38d14ad) (ReplayFast.packedGroup 6 0x21cc437481386d616fc409480f86d616fc40a880e8fb321cc2d48349102a1f62114c22d0451089e12f822d044d064e11681cb0325096e12d8a4e84af095c527425384a6293a12ac255149d096612c8a4e868f0d241a34341868229521adc35b14a90dde1bb8a56867f295419f8a5686870d0c52b434586d60d241a24387870e295a1c2c38514ad0e061c08a5686eb0dd452b430194ae0c045294309861a0c221bcc37914ad0c1e1838a5686f70dec52b430b86d60c2a182c30514a513c61b5825f09e1072612f81c8838b072c12f81c4838f072c0e341c18396097c0e04197839608b40cb44c1845a21cc1a484c088af072c279830d08ad116e426830d0396116a253ca67094e295224fca55093e296219eca57067a2952251ca6709462962436c86d14cd086e10d8a4e84430884528427d84fa294227fc4ff14b113ee27d8a5889f313e452c43838706295a1bec37d14ad138e52b84e314b1139e52c84e714ad0a0e1418a5084e709cc528427f84fe2942281c50314b114062808a5889fb13f452c44eb94b229442758a5689d329642748a5089cb29642728a50857308b427981cb0292097c15c45d18ba2297a552ca5b0b522a922ecc5d914bd176e2ed8a5e8a5729742958a5a8a6b14d452e452994ba14a452d45378a6e297229cc5690b5214e2298c53114b514b652e852d14b514ce2998a5a8a7716a42b4853a954f292c5538a5686530ca452941fb83f629320fbc1f7149907e60fc8a4c957329345308abb14952a165298a8514c5142e2858a588a27144c52c485d90ba299242dc85b14c9161e2c38a5a94eb299453a8a668b0b161452d458b8b16296a2c4c58914b52ad65328a5b14962ad453045838b06296a40fc81f14c51f3e3e78a668a2b145452c450f8a1e2962286c50d14b102560e58569061a02522ffc5bf102a15a42d481490bfd17f639181490b5215a42df85fc8af715ec52d408b94b6292c0458a5282b7056c525431f863e294a0f3c1e7149907b60f68a4c8113296c5258089149901fe03f8a4a810b296c0428a52863b0c74529408d811a296a03eca5300fa292a038ca4b00e2294a0afc15f1495058e0b18a4a811f0c340e58149011d026618681cb029215a404c40918292072c2b4809087770dac40a8149061a0d241dd42e5861a0b92171c30d06920b8a536ca6114da29922d2c5bf0b5216922d3c5a90b4d16e62dc8a5c8b47168c52f459f94ba167c52f4093829215a418680928387072c12f81c281fb0d2411685a901f903d61168349029203d207cc3490b52052407c41418b7e052412f8140827f0dac12f8149027d050e1b585bf0292050a0a2c36b04be05242df814482cb0594525428d851a2942148c29114a10a3e1478a5082cf059c525416b82d6292a2ebc5d714bd15062d48540833708b40cd4199839606620cac22d0396065229fc5690a7d19f652d867d14c919e6530867914c906fe0df8a50836b29440da8a4c8fa329743e88a6686bf0d7c52a44b194b229542588a4e8977293c52a84bb14cd12ce5338a5909662952076c0ed149d0e5652b8a55072a294a1d6ca5514b20eb453143ab94b2292c1d58a54872f295452c839714ad03a652580e914a912962df84a4828f0dac2df825f028d0ef61b5881509e605241a483bc87730dac279830d02920d241dc416982d2292a0b6c16d14952aae5328a5115862962078ca5d01e2293a2efca5d1496177c52f45dd94ba29842ee8a5e8b7716ec52e40e194ba038452540eb94ba03ac5254a6f94de298a2f7ca5b149617bc52e45f394ba29842f98a4a95232a4453145f194ba298c2f88a60953b29945558a608ddb1bb452746e194c21b8453346eb94ce1bac52746e9949e299c3748a6091a7299c55c8a608dab297436a8a608dbf297436f8a608dcb297453086e514cd1bbe11685a90e461bba36eca670dba293a36dca5d0db6293a373ca5d149e1b9c530471194be1c4453047298e522982395c72b14c11cb63968a608e631cc4530472f8e5e2982145c5bf0e46097c145471b8e4616fc38d471794a21c5c52f471994a21c6452f427584ea2942140c28114a107c653081f114a11c4e528871314c11c3e528870f14c11d0e3a18a608e771cec53047398e7229823a0c74114c11bc6439822d0b521bc2405ca5114ca299c5608a608747295c52c83a314c50e6e1cd8a588743296452583a114ad0a9652c8a51054a29821d9ca5914c60ecc52943b794c6292c1db8a58856f292c53082b714b1098646989e3000e05c40ed81a304c22a72404c80910161d4a076ca4b01da2952430c82b10c128c65198a308ddb299c3768a5c971717843a14b8782aa0544033810d07352df60a98155021e034c52f85dd14b92d1e0aa815100ce04441cdca530736295a5a1c6850cf6183a57bc06b00ce296c346c68d14992bce034815495b31784345874095af1d043a1871115712a1e1ee817e930b1a2c3478a5b00d22932478c10f02a1239e08888e091cb1abc43848e39732172246ec44708760f3a46acab90e7d030608180c09003019c06784990296200447f831711ca255a468c92f147a2462400c067029623e446e892f047a0904101820102ea05cc30389e113c6234446a88cf1306001c17883c6818303040ff814b015623dc52188f08f970bbc1768b5e8f93239c4bc47b389a61c7e087870b04dd)) (q (ReplayFast.packedGroup 6 0x72c12240bd861a15a40a480bc84bf052412f85bf0721144652e8a610a22296a586ca65149a2d7453342ff94aa295c17f8a5295d7292c5758a5280f7292c03d8a4c8107292c529808314a12b865328a6716b6293214dca4d0536292a56ac1cb16c12b2e532825f16922932564ca6516662942563ca6314ca299c5b18a52824b292c0928a509587293412f8ae08f73298c3dc8a5c958329745658a5a9577293c58d8a58956f298c59e8a54956329945648a608c97192c5324aa3949a2b5453044f3861a072c2798ac694f3298c5518a54900b298c4028a5690d729e4531485590d6299a0c8c191149d063e0c78a4e908b21145324847908e299210aca4f042a294210bca4f042e2942429c85314c9212642a8a64904f29944138a6684ef09dc528427984f229421c4c38914ad20c64248a64837b06f452844b9949e12e4533482b94ca20ac53344ad9062299a116ca59095a293a112c22d04be0892115c25f0455062e0c58a4c830729340c18a4e830f29340c38a4e830b293c0c28a4c831b06345264189831229320d8ca4d036229420d9ca4d036629422e6c5cd14bd172e2e58a5e8abb157452d455994b6156452f455f8abe297a42bc85714c9113e5268a59089e294a21fca65087e294a225ca650896294a226ca65089a293222aca6514a6115452641e583ca2932223ca65088e296221dca65087629620f0c1e1149907a60f48a4c88a72994526845314b112ae52a84ab14b112be53384af14b112a652784a914cd12d65338a4f096a2962250ca4f09422962282c50514b12aa65328a5b14ce293c5258ab714c11a4652d8a650d22293216bca5505ae294a16ec2dd14a50b6e16d8a529543299c5588a6486470c8c5294325864a294a169ca5305a6295216aca5505aa294a193c32714a50b6616c8a528887294c2218a58886f296421b8a5294f7294c53d8a5894e729945398a52810f29340438a4a88a32994529845114b106de0db8a4c837306e452645618ac2297a039ca5b00e6292a037ca4d00de292a10ec21d14a1087e10f8a508427293c1098a5086ff0dfc52b427b84f629422e7c5cf14bd048652b81211495049e52b8127149504a652f81291495048e52f8123149504ee52f813b14ad04d652b813514bd047e525811f14a104c652b813114a104de52b813714a104e652f813914a109c61388a50826729440998a5e8257294452b812b14951b8e53086e3149d20a6532882914cd1a26532868914991a16526868514c112f611684f3069212f22abca5f0aae296a2d0c5a114bd156e52d855b14bd04be52f8a57025e292a401ca5f1006298a403ca5f14c6201c52b413d94be295c09e8a50825b297c525812d14a105660ac8a4a86430c84529415782ae292a1ceca5714a60e7452543af94aa292c1d78a62874f295452c83a714a529c652a8b9714ad0e7e52b8a63073e294a1daca6314a60ed452543a594ae298c1d28a4a8763296452583b114a514262848a588a0f141c52c46d994c21b64527459d94ba167452f470d94be1c3453045bd8b7a2972535ca6114ca29ac52d473d8e7a298239fc73f14c11a3652d868d14c1078e0f18a4c83df07bc526457d8afa296a33fca4d0cfe299233dca610cf6293233bca610cee296a391ca5b14e229822c0c58114b515fe2bf8a5a8d1f2994530868f14991a1e532868714b51a0e530868314c915e62bc8a5a8d0329843408a5a8d17296c530868b14c91a4e39181cb0ad21a4a3e6ca5d0f9a299a54dca9b14b522164428a6691032204533487d90fa299a441c88314cd21fe43f8a6690f721ec53347bf94aa1efc5334a7d94fa294a1aec35d14a91ede53187b714cd1f0653187c114cd206e40d8a629033206453147c594c61f1452a47bb94c61eec52a40ef949e29740778a4a86c70d8c52a40df94aa037c525415d82ba292a073ca4f01ce292a06eca4f01ba292a072ca5d01ca293a36bca670dae2982549ca63161a299a2f2ca5b1496179452f45e194c2297c2f08a5a94d3298c5498a4a8bdb297453085ed14b517de5308a5b0bee292a426ca61166a298a2f1ca6314b6178c52f45e794c629842f38a5e8bf7298c53085fb149517a65308a5f0bd2292a2fcca630bf2292a2f5ca63149617ac52f429794b2294414b8a4e8543294452582a114b10a7652c8a51053a293214fca51149a0a7c530429994a2293c14c8a60852b293c528829514950a4e5278a5105262932157ca4f14b20abc53042a7949e29341538a588557293c52582ab14b10ac65258a4d0562296215aca4d14b20ad453042a394c20a8c52847378e6e29820f5c1eb14990aa65278a4d05522982159ca61149a0acc52542ad94c2293c1568a4a8e6b1cd4530416182c2292a40ac84d14d11a56426856903961a52173c34905cd03fe1a4822d029216a407f40f7845a16a40a480f69023295c5548a4a877f0d241868149102a13cc1df40fb845a0d242d4814901f50aee11687230396097c0a482ba901b16fc40a880c8acb15a42b245678b7e159a1b5c36b0b7e2054408487394c62a8453347dd869221cc40a85a90fb91f4e43988150b521f4a3edc873069216a43ed47d590e60d2440a87d4906f21cc41b42e1861a0d24170453d8b5215a429e4835909a20d22eac5d514bd0e2e1c58a5684bb0974527456f8b5215bc52f47d7869216a440a87d690df) (ReplayFast.packedGroup 6 0x295429c80990e1623e447e8a3d143e25944e48939148e1384058847b07160e3c05a8307028102c60588475068600c400785a5060e1ae43c085630c1d291e08780d90e3e09b40d181fd14ca11ec11a8a8e91ff2bc427788390eea1df44318477103e0e2c2f38b490ffa138438588ff112e27e45234bc190ae2a7436b886d09dd21fe439887f16f3234c4408a45908a2bc243fc8dd0c5e128c2298a9115260364439873d0e8613bc37988190bf6207442685e710922bcc5558b03021e23dc26184e314861ff44b789d10b922de41b9462f894621f42398a448b0321f443f858111ba11cc436862f055e2a74522cb03103a1d0a317c58111ba11e4239847708a610ec228844710fa21fc43d886310e61dac5488a93148a2c0c12c8257076e2074012819901f21894317800d015a023c224858b0cde2e62522c8dd08ba114c228841d0a120aac14b80d300ce1bf40aa88f911fa28f450f8965148a24744fb8bbf0cba19bc57888390eea1df41c5881f09c2178c3fe8896977f077c0ee87270c32068c0d086bd0c0e278c4f98983078e0f6c316c2bf06b1160643e887f10f621cc3b587b715221f04549864b10b62bbc3ba88470ef619745e08bbf054e0a5c37e8b990556207c28680d308e618b443883cf0e4e182c4fd8693134616042f1890115b2043c5e1c06702992e6637e83a307660edc069806709c2043452c88f911fa28f450f8965123a24e44fb83f904da09bc39382190d3a068c36184610c0e277c4f18a2b13e624944ca8983093a2e641ed81de977f143c2398871079e182c35b8bbe978321ec577864b10fe0abc54e85150d5e239640e88d48c5b21ec43f87b708e62374472864b0c5a0abc46a881d0a2918b623988730f6e21ec46e885b108e0f3c1e8877b0eea20e453a865d10e21adc34b860b0c96130c43e887f10c62a443e08a930d862efc1558503054e0a5c069881f0d261bf42c085e315b2043c033815111f223f451e8a1f12ca291448e8939112e0fe4136826f0346181c4f189f3140a260c31683c7058611841ac4bbf8a2a096412b83b3076e207401281850a8203e4349800d011e161252ec25904ae009452e4bbd9466254a3b4c7690a7d2eee50f8974975f0d7419e8bae97731ab42ea4bb78b5615c25d9c4e317652ed62ec85d50d5a169a5d9c4e7079d2ec614b81ba975f29ec1914367803e0d9a5d5c5410b0d020602080808ecf0c6c3b3832297532eac0d641c5838a01421b4c38b06d209325d0c041001d2e7e3ba83270086106a5ceca7b0635024627184e714f60f3c193832305b201e403a804101212e661e983c707fa09bc1358103046a083a5cbc10f0b8d2e4e029806b00ce178c5c74249829623e447e8a3d143e24bc49c8241047a09bc0b9817103fe092221ec26d04de08cc10081a303be181c215843c971f1a442c44b8b8ef20c22430c44710c12e2615e8358970f28f44b24b81865e1f2a5bfc62f03292df635b887096eb1c3c5264b638ca6234a5b0c65d0ce60acc3a14b5d8d1e2bba5adc5170b6d2b1e0fe826c94cf16342ea43f1934624040a84361958e0f241e588a5105629cc5778ad90c96216c029884b0ea21dd43be881f07e2299c1918a9115260af40698b5b09de21c435b88ab0e6e095c1b0848d11fe0d644fc896a96b722ac469485184ba02bc12b4825904a21425a4c5e7168f04440a840b1816203ea5a1cafb02a10116022830a967b1bac599c6dd0c1d2b5e40f880310e52b1e59983cb15ae01f44528ac687e30f841f4832287cf0f9c1f88322958f29cc5634b358f822322599c3e315ae2c6e40f877910e52c0630686470add2bde06e80e7001d2b9e3e4837295b30f2c4158a7310b60f8c3be887295af22ac2fd43e3864a0f8c1934a6787ca0fbc1914a658b6e146452f4a63943e272a530ca3912fa0f1a52fc5b70b66146c55f467d8eea212a18ec2d306060c8a16dc67d0d0e183a042c6910d0e104c0428581032a0fd41b3831d05b62b1c3eb8751109529761f9863103311bb605f80d3019e1bb412c4a57960614542718a7a9013297c4048a5690c329944308a6694b7296c5308b8b14bd29665c38a5894ab2df45304a53968e2962526ca4d16862982528caf714c1293e5308a6514be2b6452d4a4b94be299c56b8a60930b29944c28a6091bb299446e8a5891ab298446a8a6690b3296452a885914c9025e5318a55012e2982513ca5916fe298a464ca631602295a220ca4d08822992399ca6514a22e3c52c41cb94a229840e58a650e6629622d4ca5914a22324530407994b601e452941bb94b2294c5338b9314a105262d48a61029206ea445ca4f14b22e2452847ff94be1ffc5314721829216a44458a608ba7297c2d485d28ad3072c0a485690e4111260e5844914a10a1e0e5828714a113b62768a5086cf294c1b38a548753295c52c83a914a923165c08a54849f29641278a54850b295452c8a51050a294a419ca6314a629544198a5e8a5f298c52a852f14bd03ce5318a5514a6297c0798a608873298c21c8a54861b298c52a830d15cd0d9652a8a5906ca29421b6ca5914a20db4529434994b229445138a5280ef296c03b8a4c86370d2418d8a528beb29645338b7514a116fe52c8a61118a294225fca5114ba12fc52541f5949a07d452c4075949a01d4529425184a2296a1c8ca5d0bea2982122c30d0ad2)))) (q (q (ReplayFast.packedGroup 6 0x8c44f085e30abe176c50b81010dfa223c4498989027917f6333866f0cbe08c42f1457d888a2a4c54880d300ce055447d8a3312a623e451e89c910e61dac2be86670cde197c317457d90e6111440c85810dba1bf440e80b1096a14345498a9101a6019c0aa88fd143e27dc48e88f9147a25943938bbf0d761c9422e84ef0bfa29d4415857d10a62c4c1e74725888a178c36e8a931522034c033815511fa287c48e81dd033e068c0ef88fb146626e44fb88f9147a259435e86c30c0e1bf44ee89db177e28e451a83c31356240c58f851d030111165498a9101a6019c0aa88fd143e27dc47c8a3d139202c443987c105c211143ff881f0abe1bd436386ee8deb16cc393858d0de61742377c8730ed62a445498b990db9157e3bd85590abe216c57a88290d251b7605884b50b020a5c28785f509d20f3c415856389de192c1258b32888b2a4c54880d300ce055447e8a1f123a1f0443980b105c207744fb876b088a216c441882b0df21c9c3638563052e143c2fa864d89d20f3a2b1c0d300ce055447e8a1f13ee1be439386c711ee290c4b7891d11f228f44b28b99177e207c3ef88e711911116069806702aa23dc521896f11fa287c4fb876b0eea207c37c83a30e4e04443fe86bd0d861b1c4718a891732190401d8bac85c319743378aef15ea20a43bd81a58b06158c2c440b195221f04549841d08a22374229845d01620b8428481a505560a5c069806702aa1bf447c88fd11ee28f450f8a4312ca247449c89f713a22efc326881f0fbe23243ff8445172e0c1c197858f15f9193622980b115262a4420e845111ba11741708873034a0aac069829700ce1bf40aa88f9147a259447e8a1f123a27dc5df865f0cde199c47d8a3312a627243b5862f8bc61c94118456f86762a52118c5b30c5e16da0d2c2e10a1202c446e845d08a6114420e81a50462019c5498a910d8e0364439876b02aa23e447e88fb147a287c51989c913ee254c2d985b70a2e15bc40f85e30df21c9c333865f0c5f2afc16185a58eae0c622b7c8730f821ffc40c82510df219743934231883a114422988dd08ba02c41708509034a2a443638a9301b221cc3e082a10bf2207c46484e1046220a442b85a4834b2a443638a9301b221cc3b587c100da06940aa82a10dfa0d0c40f87df11921ffc08e855c868719bc53485eb13ea27ec51e89a31392247c53281a303b9069633786c711f223f451e8a1f139224744fb85b30b6e07740ef87270a32146c31f81730dea181c4f189f3140a260c3a583c70b2e069455642e18162114c46e8451083a1edc4398a910f822a4c17086bb11020d0c337806d0ade036430f8af10eea1dec31783b7103a055447c88fd147a287c4e489f70b661c9c2c686f30df21742317c8730f6e0b844408a9108a602c41a18a930f82107422888dd0ade187c578877501b21aec251845d15562c0c40f86fd0986138c31785eb0c9304743fe855c8c3f187c349860d0ddd15be036866f0d76128c3b586dd0dd6183c31a884515e2191c324864d11161bf45cc8727160627d44fd8471147a268c4e4891f1202077c0b78253017e29940aa87ff0bd615ba1a1c87305c222041a186dd0dd60b6c522860e86870b8444086bb0162237422e845308a210744398a910f822a4c1a184c309fe138c27282318dfa03643b5862f0bf2207c3ef87ff0eea1ddc08e8af10cba1c9c4fa89fb147a268c4b289c912f224ec48f85b7151209b428b82190462161402981de8c5f1bf406c806702aa043412488f911fa124c51e8a1f12ca247449c89f7177e0c1c13786670cbe080c0d08490868702c42298a9115260364170888110fa1aec46e84a308a210743db887316060e8c1db881d00ce055447c88fd147a287c4e4891d13ee16dc28b83430d560b6c317434380ce11ec1a183450cba002c006808f0b150b8605888dd0946114c228841d10e62a4454982e109de1604239847901b21b1c58183b7103a019c0aa88f911fa28f450f89c9123a27dc2db851706861974337862f95e214e63bd858286871c9c0ee86f30dfa2a62170c8dd094602c422e84530876114420e88730ed61edc54887c1152621ec414885710920b8406c86c7068614e45558b030dfa130c27185a5103218bc337806d0e4e27d44fd8a3d1346272448f89010b6e077457985190346297c2f5462f8dfa17e42f18067021a092447887fd11f6238c2228a330a860d2c4a9878105d20c4a2d2c6fd10e62a443e0881f0fbe1ffc08e855d153609442b1c0230a81157654888730ed619bc39389f513ee28f450f89c913aa2e0c532453988ba10741d183b7103a13fc033847b02aa0d1447c88fd0016003405b8a3d143e1504047844912ca24744fb858b0dfa19bc5df43438ed607f42388b030746206c1db881d00ce055447c88fd147a287c4e489390b6616dc2c68517060e08843078635068629942af87190ba10d0e2ae8582860f1bf4270810d04d90b8652e81fd042a11c437e8b0307460edc27080d3021a09b45a98a5881632374251845310e62f045bc80b110fe18bc3a184ef103a2c0c2388a5c8163114422982b700ce2a4c54882af01b21404152850911ba128c5e087c1088e0b843db887311fe21ec4148849032e02c439c881f0de61f7c46487ff022213844788b4111fa0cac50f847b12722b1a058c0670ed6206442685e70e62) (q (ReplayFast.packedGroup 6 0x29d443d8775108a1df42718471103e183c3b3810d0d2e054447c88fd11ee28f450f8a43139224e44fb896f0b6616dc183826f0e4e16340ff863b0c261ae4303828b13be178c5158aad137e2c9c198859a826721cc3db80b104c202145708a910f822a4c1d1881b07660edc40e80d3027e070c035844515de2bd453a81f710f621143bd86c70c1e055447c88fd147a287c4e489390b661634099819d05c208dc28785f50986043437e826e85c311bc23a8345016e143c35c85d505160a72099cae10386111403580d302660d14170444580d6034c32e868f0d8e055447c88fd11ee28f450f8a43139227dc4b785b30b6e1c9c2c6851d0a361bcc37c888f1126175c0808b4108370dcc1988b8085c32b841308aef10c229d443d81f702aa23f450f8939046e09d656982738446066a11bc503053a11ec0fe8306844707e400f8ad283ef0ad43a141c38d22070c0d2413395c2002c2a081330d2209d20e1c77b15e904ce005806b017a070c32e868f01a61b1c0aa88f911fa28f450f89c913ee16cc2c687270de61bf437c81330bad070e430819b03ed04fe5488a93076e034c40e83b310360e8c43980b104c20214570876b0f82160436e82a7021a138408c86fd02a223e447e88f711f628f450f8a431466259449c89f712de26e4183826f03fa067412c8257004a03e4006809b015a02cc09f865d0d2219fc393806b0c1e1af436186b9051617542a185710a3a070c3038aad13be069c5938a2b0432117c58c41c3835606a410c800708c22c3a09fcaf503f21dec04981a482331a3c3a1408590e602c4130808502321ba42c082af0ac6145452e881d0e7e1d0c3588a9c823321cc3b58a911526036408c83a307660edc03382730d821b2c09f8a5302221ff447c88fd11ee28f450f8a4312ca24744b788e1151208642498237078e260c4f989e30c0e2d9447186410c72076a09fc2730d76046440e83b710360e8c04288730f6e02c41308a93088a2a7433c870d11aa0a94281813f10b613bc3bd86b30ba104fe43d882b10a6070c3c085d90ba202e4025813e83871dfc2b081c308360f3c11185a30d6a0d1423d42238bae1ae4111813e84e7046440e83b710360e8c5488a9301b2021405888730f8209cc1708af311f228f44e485b30b1a111454e86790dae1c3446a85d10bae0a943bd8561027e216c05a887b0d7111165778af516f21ce4414884506871c3430742e18d1615645778829034909ce08c83b70766019c40e83a315222a4c06c8085016221cc52988f9147a27242db851704e61a2c13ac53915e909ce54885b7022221cc3b58a650a32146c38282518ffa2e8a08cca91152603640428873016209843b587c10a2a143415282b70986046408788f111f223f451e8a1f139224e413985b70a2e09445328707034609ba128c68b109a094440f42738f82021408c80b110e6098428a82b715222a4c06c82a50ed6143413988f111fa287c49c891d11f228f44b28067021e130c36086cb0e161c7c13681a1046a10f410c865d09c629d2139c10f09860364139806902c2053436086cb11fa287c49c871f0346181c4ee8a3914922302139c68b109a2bbc4308b1b0ecd05860878069029a0be447c8601147a272453241198ffe179c40f408590e602c41308a91152604641d985150a1a130c042857d0c5e1bf406c86c7088a17e42f58161064e19241814085823221cc3db80b104c20ecc2868515152209cc15d84e509d229d41e7882b15b2192c42d80850d26187c305887109dd09ce5488a9301a6046443980b104c20ecc28684c30b021b7437e856310561d9c174830506061df41e7810d15ea11740a8865d11fa23dc50f8a43127227dc4b7830704de1c9c1b781a30d7a1b0c1978b10823321cc0588a910f822a4c08c881b076e2074069806702aa0b8447c88fd147a287c4e489f70dde1b1c39386f90abe1bd208cc343084610ac43980b104c22a4454985150a1a0464069806704e6055442d88f911fa20ac51e8a1f12ca24e413a82bb0c9b1394326427595262a4406988730ed61b7413a83cf09ce0c1c10c8461093a17f61e38ae5132909d622e84e3078e09d410c42738232019c5498a9101a602c443982610a2a14341a1842308561dac3ba88470ef6055447c88fd147a287c4b289c913ee09cc41583cf08ba138c27283c704320aec13ac97b093a28d44c9427395222a4c069887301620984577865d04e6160436e86fd09de1aec39342738d8e0aec2d9872704ea09cc2c686f90bb5046643980b104c21434261857d023218ba130c883094612bc42d8847079d046654886c715260364439876b088a17e42f5866f00da1bec53489f513f628f44d1892f139224ec48f85b30b6e29942c985910a36068c3a5826f140a04644f98260888b21cc54887c105c2207c3ef88c90ffe1dd457a811d0bf90d0e0588445076e15f41a1862f896a0aac28a434390e61dac54887c115260364363834305c2207c3ef88c90ffe1dd457a811d09c217f637d828b10b61c9c2ae887b110227d44fd82db147a268c4e4893b0b6609b42c681fd0d710d0e2fc806d068515f615085150e6617d425783ce888b02c4439876b15222a4c069806702aa23e447e88f711f628f450f8a431466272448e89f712de254c22288190afa1b1c2d9858d0bfa07740ef872702ea1bcc34f863f0c0e) (ReplayFast.packedGroup 6 0x51c2de800b0a7d052615786e70e7e1d0c3458683153a1ab435885bd04aa00b429f40458162052402280d301b224020a4c0b1010a114c15a814903960584555851309ca13041f68b5c82c31a3c0b041cb856a114c0e586da829302c415a868f08a602140a481cb1242145423484f1045a1044209869283971a3c40e81190e82230457a414981620ad43478453010a05240b0c81d02321d04353824b0de1052622985150a2611a426083c909e10116058808510ae099402282b7054a058437e868b026611441d98aef103e1d843ff41338dfa043424c86cf00ce052c47c88fd11ee28f450f8a43125e25944e4898d11d208f4120848506b20d5437d81ff040605c40ba82c3066204cc3e585270b6a166c4df8a2b1402232c4ef874b000e181c0cf8551007d01160588045039605241db41cb84ca0114058809595561ccc042881f0f561f6c3a68761012a13e40e5874115e21c4c42540958e660982022c26510ae02c40428249076e02542e789f513c221fc3d587db0e9a1d9402249f582da05ac05680fd0012051a4f0c245088a05a448bc041028d173e042868b10fe1d0c3a087ab0d4e1f6c378874d0ec6182436e4095810a02c442b8249076e0994367893f122e21fc40187ff0eca0114122844502d204a42e780110129245e0588265010a215c12483b70d9e05b40b580ad01fa004401385ce860f0c1c1ac45cf820202c449f83b7010a126443f87df10061ffc2e7804509c21d543b0874100da197433c89e1083a253c48b8a4312de106e20d8370922f24b448b823d04c607724a7c975129e290c4b149e18a26216c209884a92eb24d44b7826d06e20dcc0ff83310f95253e036835506620cbc3e5837312de25d45218a1f129e245c49c831707f21e2c10c493f8d16293c43f85cb0ffe1d8c2c1424989321b3c08681610dfa1a2c52d8a4f0de61c34388860f09c2092c31388dd1082117412446fd821a1264367806915e623e447b88fb147a290c519892f12ca27244748953047a0904242835906aa16dc2d981ff040605cc0b883310eba166c4df8a2b1402232c4bf893f078e0b3c21186fc82c3126436788f111f223f451e8a1f125e25944e4891d1272263411e8241090a0d641aa85b703fe080c0b9817102ea0cc428b875d0266210429381610ff62c5a0b0c10d02c10996042885709321b3c05885fb103a21342f38af300d2044447c88fd11ee28f450f8a43125e25944e4891d127225bc11e824106b20d542db817102ea0af4198832f0a360524132816194ca0584331870707f20862132c1110ed61fec0228ba30f9609941b942f79402232c4bf874b000e0f1c17b854713ab067c01f49cd92d62a7436c89bb8e1e1cfa4b5c7430e821b8c36c89598e26183a43ac7fd12d61bcc4b789d106e20dcc544887505de273c10c89a30696256418c496b8de6258c4b58a4313f227444e6887490af02c442b8901876e17ec48049a592862a744c4c6d912f31c3439f49438e861d0437186d90e22183a47fc4470a2921d635d86a70b6e183c28c851b0e26047423048578162215c47f80b1055e021440e884d0bce2d2447c8a3d12ca2724490894310ea1b6a4a1c8dd09ca21d638588749243144c581843b1575242e2c78593162121d608887fd11c62e6c2a385450a92163c2c98a650d922afc30389e1142e233c00382cb10ea0d6247fc0b110ae0abc04289010766242c3a1874111fe1a9c371861f0c1e0f2c1e4822d088e1c4c278850e92172a7434b86d902aa1cfc47c88fd11ee1bcc387870d147a287c521810d09c21ff44b2893912de2e6c544826d11c21bec2c98ae8920302c41578085103e1eac3ed874d0ec223fc54e86d90e7e204c38648ff8e861d0457888c18d4e1b8c328860e911b1a2c2c54857810a014c42b87630fb61eac43f806900ce213422883b3150921fe1db85fb103d215e02982af010a21041db85fb02da05ac40f8af70f56012c02687db0b0a1d9403683249083014c4c28069109a162a3b6c61b002e0602242c4850e4b0cb41aa46fd86620cbc3a580070f96067c18b876d007d1bee15f84948ddf260c1e346dd8b06162c02385668db714543998aba8d27217456981870c3d199e10b88ea8cbf1a9c35882568c930614569461f8ec220da2d1c41315e916065788af50afb1d842b1c447106d158606981548437111c46e84a10435157e41b83f307960f2411682570a1e13c410b421b8c1e1b6c10d853984b2095c01281988a07086c12c446192161722022c45106460ca402283cd0792103c260850c888b007407e434593ea27dc51e8a1f139226ec2ba85470a8a2992183c31912ca28f44a842e188460c5a145ca351615098642d864b109507b616d8582827f166c3038b15137d04ce4d289a7146a27cc4fe88c312f6276c49089430e96001c1e3860704220b3c26d8841111902c644e808595262a4443980b104c2021409986bb10fa220442d8aef0ac62d743ba877d0d22036409f83a307660edc40e8444827f197428a82b1053a07b437e83270e4e01ac3e189fa8267021443980b104c22a4454981330a2a143415a82a705620a7436380d90dfa04fc32e869103da1c9c4fd89a3120208dc27184e7079e2b640358154846f04340a8413f90e602c413080850266145415a829d0dfa2a4454982a701b21b1c158850d09862b845778af510c2))) (q (q (ReplayFast.packedGroup 6 0x102422d83cb09e110f60d081dc86cb0a741b281f5093e139458143578a2e160a17cc2f903ea127c1ab430d875a12c415385151606113c0fa84e308e211bc0868151017e094c0c1830c88730a5c58143ff91322a4a128ca93016322640154085915e00aa022c06702a900ae02283ad005602143e287bb0ea6114c1ff8439056900ae02283ad04a200ac15084f88057094421e80450f761f143a9876b16960eb404280b110fe17ec15b87df10061dd408e870b09c20ffc20e844708a2237442c802b16061b3c237851f017e037c074800f006615342af865d0aa2273c4e389c91346290c51e893b123e27444db826f04da29b40d1888702ea07343ca84608abf1d0c5788629106d15462d985b70b22164c28d851d16bd153634580731535147e0b68abd00420c321ffc3ff0a2900ae42c88dd08a20eb415580ed124211c42378253157a00ac1864251808a0eb412880b1054a13e61b28859155512ae3ae85a487ff093c255884715ea216c311883684a310f402287bb0f8a1d4c3b58b4b075a021408684f908a22374033845d0162094429784e10e161ff459b8b4111f223f447b8a3d143e290c46d893912de274438f826d15122e5c2e4819f0346029c35185910672256c4af8a2b13e62804465897f135a24a43a58007078e154c107851b058e03241ff4251821a21342f3815311f223f447b8a3d143e290c4e4893913a2147c36780d104a1147e08682af1242130c385871f0ffa09b40cf81a3172e029c351890b10be2ab436480cd0b6d13e621e80450f761f143a9876b16960eb404280b109821b3c0688251103e1dd457a885b0d06187c1e583c9095613c42864251821a21342f38069029a23e451e89c90b6e299428d85190e0e0942260c4b1055e145221ec045075a02141c2843d113a0ad221ec045075a0e14042843d113a0ada21ec045075a0e1421e8439054910f602283ad070a1eec55b87c50ea61dac5a5808501620514178884d0e6e1b3c068810f00d2053447c88fd147a287c4e4891d13d629940d187070cc615140ee8645083a20e457a438585f2237442c835789c62c0a17cc5150a26139c12742f794ee23e2130c31106b10716401881e81e319bc28e85190e4e077c34f86f681cb139c55d4099900a207a04ac2ab01e1011605880450746021404c87b9028a025406c80e4812b021402283a301321ee415284eb155616fc22888dd08a611ac13088190129039602283a3028a021407284530d1e0ad4289851509c6139c26083eb07da05865698ac30293196442e40e5808a0e8c0a280850292114407282b710fe144c46483850eca0c8a072c0e500a601a44268a8481cb126404c87b90d9e0bc40878161047a07fc100824102ea05c40b9814d11f223dc51e8a4312ca272447485b30b6e16440e2881f109a146c17c82f70a8e28ac4ad80e506ae0af41678323127a0ba451a88c313aa001a0e2c8f9147a27242db851711ee290c4e888c90eaa1c2c0e24161925e24cc51e8a1f11f2272c0a685b70a2e21020a4c045074605240808161021e0bc62f38807103d058602283a3028a021404c87b9056e17ec0b4816b003a03f412285cf127d052602283a3028a021404c87b90d9e0524496892f1266290c51e8a1f13a223e44e58bc3056e17ec0b088c9100e1d543b1870b0b9e071410dc5190b6d05860a4892f147a23e45e1887e829301141d18145010a12640a4816110d6086a132c9a312d90986289838b071e10ec025830882c3052402283a3028a021424c80990f721b3c12081750ea61d543b1821b100e1c2c0b081c51346276210dc87f103e019c2f38b3703970d545c388f8838b1f7c40388190b9211842a1868b0b05058604280450746051424c814912da0d520a4c04507460514042849901321ee4367823d040607fc100824102ea05c40b9832b029228ac4ad80e50e8e1e943d385b3139e272c4d18a1f127628fc43c8823144a28d4461897b13b6001c1e38607033e137c384826e82930e8c465897f13be001c1e386070066067c02c82f107ee108c18481490716201c26f87090a9a09bc01f8939143e23ba0a4c4c30e1220fc1378407126e28cc4c54145855e03c649084e309ce237455d851481cb1b3c11e820103fe0cea04cc7510e9a20143ed85f1103d011604280b1008a17c43dc8a6f0ed6058404c82b5056e0abc152810d093203c4033814b11f223f447b8a3d143e290c4b28939131a25bc07240f188a20992072c2190342136c21182eb080e09bc44a83728133058402287b90ed629bc05885f1010a072c32e868b0d061a3c54e86790d2e1b5439f86f30e1e1c34270811d0ffa086c13282610292157c07280f101de216c0a2800f01321df4423877b038909961d9881f0eea1de442d83e70635098624c806d04c20b0c12483590846258c4b28969148628f450f8935123224cc13781cf04821b3421e426184c20b044a789750846290c4b1821884c301b41ac896312ca259c4b48a43147a28cc50f893512ea246446f893307f205c400d82410a3e10f210dc41d08a2086c03684990492253c0b882c103be0d645c3891884930b0c3ca830683971ee42f880850e860e4436f88450b01058602287b914de02c42f88085017e052406782b7076e21fc0b6816910061dd402081610e862bc457a86df0af905863458683153a1b5439f870f0d5a) (ReplayFast.packedGroup 6 0x9e2f883e904a201bc0588873004e18a42c041c583ee1cfc043c70d1499009e05888730ed617c4128806f01b2009c1f4802b00a6021c03d80890f3a026c0e2870b0db607bc09785190a36160408e87fd16ed07be385805301b21aec36386c103ee07bc28a851308fa12bc2518835079e04743fe83f7136a08642a4854512ca2ab451e89b70aed1b6e3ce866d16c2198436d86bb110a1b8453285151606271c20e84c3106a290c08e88748db71974336874080df009c1f4802b00de1f0431784b5094307d4581847108e6128445186e8894313bc40a825680df009c250825107d217c42be806f02d605b457b88950251026635d86c50d1a07da037c06f00f62bdc41b8168804f0fa404c85f104a2009c05888730db618a64fa81c4804f00ac013809907d205ac0b685f104a22bdc09388c302510c2e32e86710e85009e04c83e902d605b405685f104a218a407e802706162c6c192430b87d202640b682510be205ac056862901fa009c004857d06150e1e11e826d165224b2185c81f150a0c9421b830b070d18a604c83e902d605b41288af701ce012c19283e30eca0b9a2aec1710481147e20e8a7b08ba232a1a2c5490ae904be2db882d0aed026602985f107d2094401588110ce602c4439876b013203642ae879d048a11140b481010082003c008812f13c21c2c37583450e4e191c44288d3160618d42618a65139e27244d18a3d127626dc553826f0aee067c443412f8f3a10d406c8673025e147c23e84af0946092418383cf057e0fdc10c896312ca290c51e8a13123225444db866503ba0c5c0cf86290aaa15d22aec0990be2094406c80b110e61dac01588110ce6014c1f48aeb103e026c3ef8803100a1c2c08e86eb0aba191c44288d30a2a18d420e8a7b14ca11744e78b7311951bae35d86c70c8d0266058887307d200ac31784b516061bac43c80988dd712d4575807d14f6110c06e847104b2094c3758198919707740ef81a1033e05cc0b88a7e91932e542d948c18a3215da41bc8950245204602985f107d20944015808b00e601fc21a800f0136204405f8af7016221cc3b5881f0fbe200c402870b023a138428f847d095e128c41b436986d20f1a408c3e900fe01cc007809b0056022c21a80530be209440b481011022048c27087fd0e16147c23e88c901b2230443984af09461dac41bc3cf07ee08644b1896512ce290c51e8a33126a25bc4e8891911be09bc1b983710cca067c19888370b91232601583e9011601fc4088073001e048c12885f1118721e4460c57d112b207c43fc7ab1025147e28f851490f318bc25a851f8a3e2c0a435c07b02d5191e39f87430c8e1a54420c60b09490fa601583e91082215e45182b490831b6c2708251021a02c4439876b0f8217c406983e90056207c58d87df10061ddc38588a3046e0abc47c88fd11ee23ec51e8a1f148628cc4e488db127225bc4e889b90e3e09b41b983710b9206840cf81a3066220fc029806900ce1614192802f154920fe0ff80d3106e221c2a884590d962e8a41bc6fd0aa626ac4d88a3913e6231c4a5800705f605c429282c10035160604c887286d326044c18a1713e6233c4f1858085b30c0c191832706360b641b444a181ca07d427184a1160520d627384e303ea0f3c257851487d300ac1f48823913221ca36ec14f11c62e6c47c85470a8a15242c9858f147a2ab455f89c914751b3634687410dba1a7e327858287d31a7c38585f104a2034c08786cd00561d342be8b1b103e0fa43ef877711461f6c035879d029e238c5cd88f911f615142a485930b1e28f45198aad139226e42db85770d7619743a147db8d1a07dc37081a48f0f28ac48743e9889e0c8c18d83e90a2911ae23583468ebb250c4c48a4c8def126436788f911fa28f450f892f12ca24e411e82410df60d6413781ff04060b045a781a916111b3640f87df0c3e09442f880d300561b3403486730dee043c385814d11f223dc47d8a3d148628cc4e489d113722e5c2e487870b26163c2a2854914ca2ab435d84590e7e1d0c58b86470c221a5237bc0690fbe034c3ff82f10eaa1f043b2810d09c208dc5a088f911fa23dc47d8331065a28f450f8a431466259448e896f13720dcc103874b13fe280c51c8a17128e260437b86fb15120f1a37bc2e9064610740ee81a1033e0bea366c81f0f561f7c12885f101a600ac34f810f0e161bdc0338435008a238c5cd88fd11f6164450f8a33123a24e44a986650d9a23243a984e116821dac38f85cf033e0d2c37e879306311bf63a5855316d227fa37bc69f103e1eac30f85f104a200ac37b805314fa2a6c53d84430d0219dc39186fd10261d342be8835094621b446984ee8dfb232440287630eca161419283010acd1bde34f870b021e17c440f87ab0fbe0944069814d11fa23dc50f8a43127225bc4e885c90db61384409871f06e61dac0d0819f0346154c17d86f1936227cc4a546db903e00ac46486cd91321f0234fc81f0ffe02c43e0469385de0bac5b3466f80120502072c51501ca144a314c9ab136228e44f989ff118e25f44a5874b000e0f1c17e833110ca1fcc2cb87a88c3f228c01545f181622a422e7cbc311f223dc51e8a4312ca25bc2d2ca890431160600385950c0d15f63a8874d0fb50e36181824d071a138c1a3455f8e1e2562074c0e9001d15364f186068a3f)) (q (ReplayFast.packedGroup 6 0x1a9a1e3ca2b078d1ca65158b248d8728e4361469f94721a7a003ca39000d1c9e51c8a368e4b28e449146bf946a1afa37bc9f913ad101e519840687bf28cc1ef403f946600fa1beca3306f91b7651e86dc8db728f436d4467947a119a055ca3d0155006e51e801a8c8b290c32246659486199236eca150f511b6e504875e8d9b282c3af46c9940e1d2a361c9ff0e951afe4fe874a8c8b27a4322461d93ce1872303c9e50c0d1a9e4ef86068d3f27743034467931e119a337c99108cd101e4c5840687bf261c1ef43c792fe0f1a055c8f3015500fe476803e8ccb23a401f401b91b6006a1bec8df0035001e463800683871d340e142d98e9a0b62048c37d012118a602b8b6c86b70d6c5d74305860a2e7a2dac7fd11cd167e32e8a6c8ad320d4375431d872a0c721f3c3e70ecd0cd626a8334864b0a7419241338bba04ca1f4c5e107d103961cd80e485f30e5c17c4385872e0e1204ac3a10129159614c89cc8a3f0a644b544db8bc614ba142c3a705090ea61cb83a889570a5c44544a194e22ada00ac015150d0fe60168b7e871b196456a436989d60e3a192cb030a2a13940fa4213826e003a060c25d04b2060c109800e8133167c2ea4027804e0ecc1db881d0182187c15a809900a601ac52885890b1607dc3a0864f0c4e0c2e353860e8133030430f82b5004e0edc12885f101a60e8c086881d005602643e088730ed607140a788f9147a2724185865d0d1a19ec46a86f3144d0c2e0e282b503ee1d0435d88d30c6a193c53287da838b0ad4078818194961b5c52640998182187c01383b704a217c406983a3021a20741d9881b005615f40c0814f11f228f44e481c501321c2c5134099856a02645ad86cc838b053c47c8a3d13920ad432e81f70e821aec37985b70a2e184c36686610a36297c3fd86dc83030ad407881810d1a293433d87290d52175c2e8804d0ac90606069810d0e82250c37987110e1a1384307814b0c221bda099c2b501e20e4433d87110e8103c615a81c48183009c1db83a3021a20741d9881b04a200ac033843501e204cc548887301a62f0c47c88fd147a287c4b289c9123a24e4332818105ce0c2c0ee81df119606840cf817302ea05c4197836901810c2e21a8067021a034c5e188fd143e247433288fb1466254c49c88f9147a27244b2876b0cba19cc335830b046215642c185890a2e008c04785b50082299a185c2e70d761b0439c86070de6278c4f989830616136c10c8493078d0c2e136826f046a068410c4181821a0abc25a86e906161cfc0ef86f302de0602099c0f1004e0edc01583b3086a019c1d1810d103a094419280d3178623e447e88fb147a287c519892f12ca272448e8953090a1bec332838d09321b3c099835506b2090419782c102ea08c43c48800871b1994157830b03ba077c0d083c712f6260c51a89f31206278c3b6838d0b6d0fa64a189890e450e3635f86c90c0d0c2e32e867306161d0435d86e30db216dc30785170d3d0c960788027076e00ac1d9843500ce0e8c086881d04a21ee43b58325178623e447e88fb147a287c5198965123a26344a9838d093208640d084db05d6077418b884f080d0e360868bc311fa287c49c891d11f228f44b2843500ce0abc373830b0e7e07740ef86f3034205bc10c847d0303095c0fe8180864b043406782af0dce0c2c39f8b210de6247449c81df045e0606270826c81e3009c1db802b076610d403383a3021a207440d82510ce20214548887301a61dac5e188f911fa23ec51e8a1f146625944e4891d13ee254c33281dd03be06840cf821907b603c436382e702ea05c41b485b281e3077c3b581dd034208641ed81810b6e16cc255861b01e22afc2ac86f483030f6c35e86c30c0e277c4ed8a2b146a2654481849d03020cb4160835285cf120c39242bb849a02dc1a34237857e0c62058c1a904dd009e015823710ae009c01586db046e02c4439876b0f6e2a443e080271032094401580d307d20aec42685e70ce601a4087870b029a23e447e88f711f628f450f8a431466272446d891d127225bc4e889b907f20c9417384e10ffa2d0438f826d06e61724198819f034620fa192c0d300d2043c0a688fd143e247447c8a3d13921c2c339843503be19940ba8a650d8218a2173c06906060e3419383e3064a140428f82e7049a026c337438d8ad2097c1c643e9846e00ac45182ae846f009c01586db01620fa401386eb106a130c439876b15221f04128802b01a61284086823711f223f447b8a3d143e290c4e4893912de2744451884d0bce1c2c3fe871f04da17241b9803b0806080c2a285510d962ea2375cb030a26128c0fa44a1896a128428a43e9804e00ac1f486db914617ea2d5c2e7064910de204825904ba11c41f283ce87d302c4439876b15221f0401382510056034c1f488a3109a179c3398069021e1c2c0a688f911fa28f450f89c913d610dc532883b03461514322443791f628cc4dc88f71486274403480d30ed61b043658629086e1ff45cd87150b561162314c0690ce610d43ce8b90886f295c18184af09462e721f4c0b1152209440698027005612d428a8b03083a130c1f488fd143e247449c88a3109a179c374867300d2043c38581df04da05bc0fe825687d3011411b80e483df113c28a40e581ca295c21b8aba804f0fa4013861f056d01be25784a3079d) (ReplayFast.packedGroup 6 0x23e447d86bb0dca18d432b876b0ea229dc54b8bbd047616cc2db883d062e05d43ab8abf0bb5105e20b89e309de20a4453855e8ddb0a5c28789ad11b9105e453871286ef105c3be8651109508c627582310e3509c652e84ee846327a44bf839b04621e6c1d084eb0522276c1bb821508ea033c57989e704e10dde4bf839b0f360e84275829113b611ec3768377008a1c7451088170fd6229c4f6c2a503e20a324f4c23109d611dc23c89e713d127ae0f8873c93d3229c4f446ed819e0a5c37649e989d60a444bf83a10736276c15286ed0f3609c402249e78fbe1fac09e839293cb1f8440b46f9880600e45d242db83ba081c201803917190a46229829d0a1d09c638e8a21102d08c6275871b04e225fc27583cd046221b423b847905b60e4c33e829115ea1424146865301c50a4632882908cfb183c33e89e0846309c4275823113ba143c42484ef0df2278e45388d28df3194432c828e8a231a1c1bfc82915dd08c64ee89e104e213ac1188717051a088423a82db07262bc441388088463278413887eb114e25fc1d0839b09d6143c2298067083a276c4058bc10abe17b4146873d01a607f410a86bb11a6294c31a88f911f61c7453b8a97177a288411d881702ea1e14118427192fe0e841cd89db09d6040409e89e306fe07f413b827104f6085411084790a1e033c16d841d08a61fac0338a5311f223dc47d871d14ee2a5c5a68bbd1442144442488290c1e196c2a185c90df2220439e45118fd613bc35d881704761e1445381750a22234c31a823093c713ac38dc8dd13ba143a1bfc97f074204f41bb837f026e04041cd89db09d60f3423d885510da1fac16d89dd0a1e1bb4229806713ca23ac37988e30a86278c328884b0e361d3440587d70bd927961c681c70cae278e5788781104e1d4a4bfc4eb114e25fa4f0c68710522bc2224c435089119c63e688088acf159c2c3444980ce19c40aa81dd15ba23ea1a3c00d089102ee05d834693bf03443e84957886a019c4ab831693b70e5c27589db13bb229c15249db89662c0a4bfc2a51605255e4ab871d02a920f635485a68e331e740358576842704c41094425815a25fc00480f880bf017c1608719029d101e21282eb107a101a489c2a31225275e49f831293131ce44c485d691fb1cfc47e874293ab19e43a08651156127461f9885c8abb03242ae408785661cfc04387428dbb1fc436e49cd85f6083c59c894a92b30aa44ac49cb8532147c4e4c73f138f1a042af49c38092003a477c713053e23ba148c659052127060138965854a25924ddc31706320bbc1618a8c937305c458349b789920bac1b949b1836601ba0d8c29d036223aa4d7c089171d046e08d82ed06e50a9e23f86ee845b0a9c0c2822d04b926b610a847a934f0b0c18c487580e621d24d1c4410526088a04cc1350131265e26e82eb1185264618c831705da24fa4c7c5450cc615d24c6c20109aa09b24c5c8290abd26262ce8a9c930f22c41db4983804e0a92463c65d0e7112f61e484bc8cff09bc0cf88c684e72b84325867f036a2b2441582729303150c2e8497f815a050a4bec01d011d25ee030801a92d725ac37749758ff22a324b7c33106a925b6161835892d70cbc54142f9856a0be213ec27d160525a64dd8a4c92cf0db455d834892cb07c439f4963820204340f885d68be32a4444f85f092c305bc018495d8e52132c1e34915922a0bea1a1c71106852566346874292a70a9428887130e1e0e44391874292a3041c583494f871e012c1c5494980160034047494585120a3c238822891a323440ef47cb86320c5c16187ca92830e645468b2f041a2a0a49fc2c1057e29fa49dcbbb127124de228850c85ff13b417f49358a8e152454682c306320c541fd82fc8b5710ac2d5492f94e6216a207c40f08260f9c42d48f5918a0f3a06dc8f501b5242e48581ac9253245417e471986322ef447d40c18526030238bc7170e32183a13ec27d04ad248e14e86eb064a247e274806e923b066c004814290271d3c3a68812923306bc0ed4301860204dc12641cb842a0f3a082c10501860cbc0e58150922b001c4a348cd8a8a2332489c913072219e4389874092271d0c39f870f1539243e0d782fd12171d7c4884295852a05a21a3c475068d242608a890183fe09b247ec70d153923ce0b8806303bd031e19780c706a910b621685ab82e6077a0a3c0090016051a1f1c77f07c616aa090c16d02d2048457548ef8cf61d02252c6090c161884252873a91db20544af48e991ba1432356c7430e7e1ab454e4879808221e2473c389071e1de440648df965601bc28640f58012003407a48db81d6038400748cf84ca288a465c54d145e210a463c26d04de07fc10081a114fd230e1b98317177a25ca44ac6190a99140e228864a83731e343c18398836f0a9c0dc81b70c1e2aec28183ce91170f9c5774769953a1d0c3b4874090f3008c007412382d205b4094812310eb01fc007486b8d161ce242cca9d0e811da63888390805f00bc3b44857856221aa1c1c51310b22c0a048c38301211c864568720909f265c484483f932e251241bc99712c120d64cb89148a9b27cc2a6482d93e627b240ac9f3138520464f989b0900327cc4d347fb93e6244a3edca17141d1ee650b89c08f53285c4d7476d942e25023b3ca1712b91d7e50b89488e9728ac5c246a79456))))) (q (q (q (ReplayFast.packedGroup 6 0x241c57184650582279c11c861902fd12f61e684bc8a67151c4664531801a156c5da42f78b1218842c2429595ee0a5216fc2f704790b7638686d90e750a9e0f885a0832f206c0cb80290bc617c43dd87c50ab209543918589012e069212ac60b0e1a28cc2a085d101722e842c24197935a0eb20a5c489054d01e61d98bb080ef0edc150816a8063031c1738210805300b40188a13005100c645788b7005500b601485590bc600b440387ff0eaa14cc01884e1032e01dc03c8823111901e62f880d1021a1f7c008800b00a601e40a588f715da106c3dd4077805a201c0188197021a178c00587ff0a6601dc270875500521f7c2ac80110be2095403c87bb01a6106c59f8bc284ab00b42f187ff0a6622341f488a5055d065e01687ff0a66178c03f888d005217340cb88a5056d00c62f1802d00521734018807f0546065e40d816a8063178c005802d0ffe14cc03b803105320fa203bc0770d1a162a018c0290ab21eec01485570ab200b43ff80310d161d845788aef02af103442540318bc600a42ab8559005a1ffc2e5815710e6126400585f101f6065c03386cf0c1e034429985cd086a22942d482a512ca15fc3558031051a0b7c32640318b1600c432e816f11a209020cbc02d0ffe14cc0148559001617c403c82dd0f7603ec018881b032e0f941944157805a00a42e585570bc61a042d4889f11a61ce2016c0290ab2155c00585e310e600b40ab85790c1e14c42c58079012e169c0f885a90be2207c1dc813d04aa175a2d3c89f004d15e601685e30e1a15e401385a88b430a7c3a0457d8db2085c49045798052156444f887284b71c342f18a4f0e720ae436c4157805a178c01485590aae01fc2c585330a621d4c30785a10e1a175c40f81570e8100b62f180290ab221cc345881f130e178c40f80290ab21eec391870d0af215fc43985f101a6096c4e083b313060e8c36c86a914a2258c24c814b11f229dc5c38b890059096e458868a805b034c005873f07d21aec07d8961048100a601685e300461a2c0148822805b00b43ff889d0f8100b62f18023005a01fc50f85850bb228cc2988ace84ab1ebc2d3402d8bc600a4011865d005a174412a858500a617c443987af0d8a1d4c37a87c484ab178c01685d1005214cc3d78752805b178c0118a170e2e228c34340298bc6008c00585f10ea2200c2be85850a2e14c4016802913ee2c043078a271466095451585d084ab04042f888030ea2163441e86b50d8e095412d881f1156141a363c5f10d8e03442d783f1139d28ce5dc85d8944f178c2be85850a6227dc5138a2b942e1c5a513c5e3100627dc2ec8a1f942e04b24fbc5e310061d44011800b13ee17c22bec8030ea2178c011865d001617c4029807f003e00742be89f78d161c8c38685d1107a22944e04921853209522bec5f1142e15f445586c70d76248414b825c8afb200c2f8857d0dea2a4a2bec5f10afa22dc12846f58ac2034c47c8afb152e27dc37a40238b12008c2c14a179156009a50ac5e30b12284e2ac8872868b06840d18a611659016e02d83448f771eec3e28752941f1bbc49f8a8301ae0d62505c06713fd11be5818515081211ba21ec42308790c4e18b83130eb20afc5b34a09922206b24fec0a508ca2c42481c17f120e27f448285db04de09b40ff8201161206a448149fd89be27f22edc1090bb518b6249862c920705fc5a78903120a080c14584df04d609b40d385da940f180428c8b1e88df11bc2784a058a3a15da4bdc20303fe03444438b2f12f62c1a38dc0a90e35280e2aa851b0ae5213e42788d703fe08f411d849302fd279e1008a02938707ec0fc80ad004a270a039c16b02d201cc57b412382462bdc039812902d5248636286c70969104615589208293114c28a8ad303f6010c4f3841103920fb40a44a03890608f2500c2b108a6144a1ebc23d07ae09024ffc10d02a527f626c86ee93f71a3c57a49b18a1e26c414743d787ae2dc24fcc8870b6d27ce0fc89e991421a3a185c1f706161d024f3c5150a2611a420883ce8ca7226c469430b8ca60c2a467c0d9105e233c1ac49e38a2a143c41dc4f10741198639e86af09dd19163308545107619124eec68f02322d8c3a040e98bf61d0a06fc0df01d1276e44f8a92935b22dc549496b865a25aa344c1870d1207ea4bfc465014a29fa267c4cf023a09b249ac6990c2e181a38dc7a70b3623b419d46ed914a1a3a35bc5e711a9176e0818b0688172dd4144436d89d60e841508512809f229c1b6855f009e2284341404f9142013c1b6855f094623741bf436d93b6013c03782a506da12d427586b7033a102c0df81b30b7e234c1d0873d019e019c32e804511f61c7456e8bbd16ae28840ed81dd02ea10d43458a9d0f3615d434b89e50a861bb409e828d0d6a205c3ef85da8ddb263c2a6894b12691ade027806f054a0db425a84a309d60a3c475813104521b5c35b873c86db0e6c1b646b7827a1fac02784b513b604ac067810114a2053c38e8a2111421a2c20bc79b102d0dee0da81e906f3234c39e43758d6e13ba027c8a1009d08c627787ad10e1071e30c81de809f25fc275823106f2013c4ee82910a1e237421d8479050d013e4bf823106f60dd41bc82e907360e84275829100ce276c37680cf082e229c152850f051a0a3c20e88dd08762f040fe821d009e011439e81c70612) (q (ReplayFast.packedGroup 6 0x2b7447c8a970e3e09bc37985410ab61e9c1ab85b10b6601a42b6823303b5156e3a58a8d137e15342cd86cb0b6515063c687570d16178434385b687c71fb408684e102a223dc57683730ede0dc45a68b2911f22a5c00088a70a820f8c38487030ab615ec1338465041e2494493874b0f721d5c2cd85b08af71dbc0cf81a1150624542b3c78f1519156e3d385b10b66185c35389ef0da50f8e3b7826d04de11940cf81a110be0f8c46b89150c061a74351874713521e6c29385ae8a830004270810d0e161e8c13687a708ca0f8a25dc89b0fa207b43f6810d09c2229c44d8025077a054447b8aed06e61dbc1b888fb15ba2ca40618001066212ec02e85410cfe09bc1e08493033e173c48a45418dca1dbc37987090e16055c2ee80690f1a06e439c8a8d165e197454181750072076a25dc4e1021a1fb4453889b004a0ef40a888f715da0dc419888e10dca0dcc59480c303da00041f184bb11520aba1f1c76f04da09bc42f819f0346068430189150f1e25021dec0c3114e226c0f680250fda138408680bf0d521ba41de88f716522bb41b983e301a622a425a82af04b207f413684bb8de61c2c2ee873e87c71dbc45386a90dd202fc00084e1021a12ec45482af04b207f4133826d033e068438589150f360fa21dec8a711361aa406180250002282c4ff805300d2261402a83bd01a612ec45482af08a20e9c28a43bd8dd2036c2f687bd0e861624560858b055e14ac1de83e30ea5030e44d87ed09c204342a0837112ee1c740a880c501861f422a0c025021a0294270889b013e2d0c49c826703420cbc3e8809f066e02a400281ed1136229c3f684e1021a1fa40a886f30e1623e447b8a9715da0dcc3b783570f1a1e6c36186c486af1a2c2f0886b0d76234c2d7855706ad148e0ba8173092107b63f6881682af1b942f6868b0e721c4438683430a5207b428889e10ab2055a046c5290a5a14ac2dc808d06861f542c48a9b0f5a156c2ab85d7001e183c05a86b8811b14a429585b90af60d0c3ea87ab0ba1009644d88a7021a0094354815111ee22a422982b516521a3c570886115ea09d432c808c831b18c4577411987920634561408d914e1384086819d04de1bcc329873c804b226c45382a90d1e1ba439e80251152114c0bc4025914e0aa4374868f0e7a0f4c01288a90a45009645382a90dd21a3c39e83d30d6222a425a808d0cbe009412c408d85521ba4347873d0d62183408c8453096a14543308259104e16ec1b180f90bfe15043eb83bb001a1d4404685668a47114c34786210c1d0f4e304884082f31c343888ae10c1d04fe450889b0d1e1ba439e40cb8e06083a064c2af07d10176101870304d9004e1fd840303b1000645387ed09c2043400988f911ee23ec38e8a77152e2ca45768add16ae28841b8837302f21bcc38487030e16032c1338403102e22a4450889b0a4603243b78003000204fc37285dd026621ac39c805d155e1e6c32e823903be0bec22f83d316f504fe001864308621e9c09f45238ede000437482af149e23f439e879b00c2177432e82fb0a3a1bc458f443182f61b2c11d40cb82f2098c270810d0fda004c47b8aed06e2119438587030e121bcc47d8add11f22a5c00188a71152228444d872501960cc421886430b3626fc4e286a71256148c10786cb0b6d10c600180010dca04cc2ee805d0e7223f432e8431055d1c96001830f0fa20334321c5b10b66147435d85e110d50c3e3d3833911da166a0bcc7ed00261c74510881709c2004c47b810d165209b444d88a1115207f41378b4d11f22a5c45381790d2e080c351869d153a1ba425a82af0f46250c12c85dd017e16ca0bcc7ed11ee2bb41b9876f06e2119420188fb15ba290400180010e4e1e9444b86431196210c5148a2f145a1c9453087fb0ebe083c0bc81ad05f6032403385ab061e184c1be47278fda23dc57683730ede0dc42328a4111f22e1c00087ff0f1a1e3c34582fb08a2251c57a8727107221a444b47ff88ca000c00087ed07321b0c3a5892715c6251c4ad820f05f60ce406484930b49004e0868151002627fa3f4c09f014a2e9c0a847e38dee17223e2c5490a8e24a23d7c42715c51e8e3f5870b172d1cee0cf826e8e2f1c1c2a289b48deb0dc41b9833912b61d2c17a87288d5303442f880cf0d511b1e0cf89148d8b251c17d46b5915a17c2355c5f10d53226c3e841ef856a07ba343c6bb0e711a0644d85f08c43194457a461b8d1617b415a845303ee0e4436a89d48c330e5c19e8abc8b9b0dbc1b987a30671125e24384970ddd100645985f0862b09b4200826885a30c5c18a83d505a1172e4138af08b4f033c4ef45a18e3a288441745858ee600f45b74431955e076a130c7eb0e16172200bc61b002e2d3a0d4c431085e1a3a0bfc10f091a033c0bf842f15be2f0a0bfc0cf091a043c0d4815111f22bec38e8b87133e28844b684f702fe09842c241a9819e123408785f102a223e447b8a77170e2a5c59485a704da09bc10181ff04022d442d081a9141d16862f8815111f22a5c53b85a08b4f17c438087070af208045a885a18c0e1b2c2db861b048115e611e826704721b2c5d48001169d05fe067848d021e054447c88f70e3a29dc5c38b29144205fc2bc8785102d16163f188168af32a341cc8ae30402279c13682390e021c1c44a417f8fd22a341cc835506b2) (ReplayFast.packedGroup 6 0x17c4270810d018a034c078893916522bec5988bbb13320c342e4837309ee151c1fd891481e3027c02b8061160e249c48887fd0e1601a401285f109c2043438f826d01e2083c302858f035a2e5c2018ae713b103c61e28465035a0dc42a287e312ed005604f801700ae01a4030802509c2043435480cb02a223e447b8a77152e2ca45768b4d029a09b413781ff1506252c0e880f1002907463fe85c906e6151c20182fa802b00942f8809f0196005c03485e7002a1b3c1de81c506862294414845516b9005601280cb0bce027c00b805700c20434354815111ee2ca4270806911f229dc54b8afb133e053413681ff160e24141378b870482074430081ab120600541eb84f701e612540e241d18d5200942f8809f021a054447c88f7165213841368a9700ae27e20a6c5f10de61c2438583bd01e227e411e40f188fa074424680f2802f00942f8809f09c204340a686a90196054c47c88f711f629dc5948aed16ae017400b83c5078608044c682670e121c2c078857908fa12040e8c3b303dd03c610085f1033e069c01f8b2f0f5203c458f81d10472120401340f18a362ab419a80db8fe625d201fc6cb02ea08ea00bc10d09c2053401285f1013e054c47b8b2900ba23ec5ab8aed11f22a5c06586a906ae036c00b80f10e1200fc133819f03421bbc0d3c81104a900fe38486f30bce2b742f884e104c6086c37781a70466146c44382f3007e0dcc2a587f3151908ce2db85f0834f1aec11988c703b503c613781a10346086c3774017804a053406580db0bce0d5c08684e10be2027c0a988f71652017457d899f11f62d5c57688f9152e29dc35482f7002e09b413781ff07fa06ac0d38aad0b6e1aec11a84f701e1005e2f884e100ba1bcc38483bd07aa098c11d80170b6d0f562f88b5705ee138402e826703fe16cc2db8519110e2cbc17987b906e61fcc2cd43bd8bce17c435d86cf038a1bb439c42f789c201743778b5115c620543fd875f05ee1c2410dc54d0d96086a17bc4e100ba09b413781ff05ee0dcc3f987f90b361b241b7c51b0b610bde01c82fb035a18ec10340db821a13840a68025013e054c47b8b2900ba2bb438587fd0e3e09b41b980db08060bda1abc10d09c20534012809f02a623dc594805d07820d5c38587fd0e3e0bdc06d826c86af009406580f3004a053408686a909c2124c0a988f9170e009c1ac83d516450bde04f810d02a623dc5a68aed1652138438587fd0e3e17241b9803b0a8e0bec2a2890a83a70af4191414d804a17c404f84e1021a054c47c88f711f62bec54b8b2915da2b745ab899f029a032c2f380271066074c06982cd05ee1bcc384870306ae023437784210342077444f865d0dd21ce2046cb391022153428c86690ae22c7c002803b01190d5e44788e085ef1384136826f033e06840d1825b12961bbc19688e106de1fe417d42cd8852122427b425b9022083412ac54d0cd2281a106c20d0d3a1a8c541851d0b5d07b62f381d385521d720e1c26708ca02320cbc76f0ee615ca0a6c0250be2027c086815311ee2d345768b2909c21c2c3fe871f172e17241368b4106e6164c2c785490a8e119420189cc81b717c4354814d11ee2d342e485450a9207fc5568547172e164447d8b5715ba23e40d08aaf01b6065c2bb8669174625ec562854d059a1bba0cbca970d5217c40ab875912f61b2c2a841578d8628343cf40db8ce611642168b6681871d342ac82550e46162204fc10d09c2030c354815111ee2ca457d899f169a2bb406580250be2055c136826f131a07fc0cb809f0ffa2e5c2e4837106e6164401d864101b5065e061810d0d52054447b8b2909c2009406588f915da2bec4cf815704da07fc4c6826f169a2e1c2f881970ffa2e5c2e483730b2200ec320877308061bf42a989ab000e2984165849306b1065e012802701861aa4086815115f6267c01280cb109a17c427088a5113e123434584f71496107415c8511038621ca0abc84d0be21384379870b013e009c452889f091a1a2c27b8739083a1b844698aef0aae209c0d240db8ee60ce42a9881112bd032e0128a168187009450b80250be21384086884d01861c2c3fe802701961a2c44f86e912b21ce41e980db02a623dc5948aed169a09bc1b98b970b9200ec32087730b22150c37e87550349036e2f8805314f21624069854302a22be42e440cb804a229401340c38192227c06488a50dd20fa4154802501922134345825b0e721c441a1851113c22a4c206884b0cfa156440f82f707720c8204fc19709b5023613380cb04dd01564bb871d02a10096450800180021fb4270810d004a030c51187910f9226841b8837305d201540cf81a1011a054450589ff018a034c48a805303a61d143a486f508ba117c53984f7074e0c9a046c02500aa06840cf87ed021a13840618a230f920dcc1b88a19169a1e4400088a702a21aa404f80db0dce282c4ff891500a601a44c287730bda09842c5808d02ad01563f6810d09c2030c51187c906e22dac3c880250002099c1378465014a1c0c086815113fe1aa402a8b1c8187009400087ed09c2043444d81ed01860ef40a888f911ee2a5c5948aed06e20dcc25d83e300ba1504133826f0e120d5a2a0cac50af61b2c3d385b286af138408687ed114e226c01283bd02a223dc576837106e607b406184bb07c62ca402e876f11f6))) (q (q (ReplayFast.packedGroup 6 0x27a086c33b106e1b2207bcaa1063503c6004800d01ed036e1cd886111162ecc46f4015802a0ad4066c8a7004d027e18e8752802b005404f40cb8d1e18ac56540c38fbe0e2a04fc0270736226c2b4403b8456094a01ac6d90dc6183a016c027115600d401d8007100e00b423f803514ee179c26980d300d605544528afb113e267c27b841d085e06a40f6808d93ce1aec0bc8738806b23e401a806b0ac100ee5c3808c806b23e404f4003804e285c385810f01a6134c0a8889f11f223dc47d8a9716522ef43d9800300d6032c0618795134d000e08780d302a223dc59487b311f22e1c50b889f09a61c2c003884d00061d1c1618a9506b21fa4244848d06761ba44ad895903420f1a001c10f01a6054447c8a97170e285c385810f01a6134c0a888f711f62ca45a68bbd0e3e09b444f80cb10e61dac00180cd006a00e4265803b0b921fc41cc87af06250336087870b09a6034c0a888f7165209b438f8b4d000e036c2e186410199036e2c78591151a1d2c59c8a8312b6083c160833b091a0d42066c70b021e2e5c2e187f10df9000e385810f000600142c98b970b8616cc2d887f10c82185c4a040cb821e1c2c26980d302a223dc594826d0e3e2bec4cf88fb15ba01ac06184f708fa122424686e9019606840cf81a3078e1bbc5a88925041a083c30385930a3219a40e385ae819701ac087870b09a6034c0a888f7165209b40fe8b4d11f60aa412b825902de060c07c809b018a2574492820f0c0a180c2c78ba30b861fdc3f8854912810316160851d06f9030e0ce810f01a6054447b8b2904da2d3420e8427083e10bc0d4817f078e1bbc15489250ff6088c0fc8093006606b41068545041e164c2e1408d804e22ac0038807011a009c016c8a5113e178c345802d10e6030c52587b70f8215640d285830a2207ac4a4808f10f214c2061c5e3005a030c439409f8ac2229444f8a1317250236069806b142e02343e189bc811b009c26980d300d6001c013815515f6267c47d8bbd15ba02340818109013e12340e284f7083e283a04fc5e7004e07b416688a5085e13dc23e848f0dd21edc04f865d0e721c341a1882915de13bc2798870813f0b6c21e89d6811b034c03585e7004e055447d8add11ee2ca454b809f16461224246848f03da1ba406286f30e121c0c39c808d0cba10f437740c584da09bc0d0819f0346096c377409f952e109c20f842f0dde02c40f640558a3a146420d854d01b5001e0128027004a17c408684e1013e005403580cb000e034c0a988fb177a23dc5a68aed11f22e1c1dc889f00c21c2c3fe811b172e17242da8055151224fc2c785910a8a151c55680570f2a264427a85a480c3179c56b400780c2027c00a806b004a17c4086815315f6267c47d8b5711ee2bb459488f9152e29dc06584e1018a07b4354805d0162257c0668007000a2c9c17680f10b9a0f0c22f84650af103360f685e709c21c24137898d03561bbc0d381c5075a14ba003c4e10be207b4058895f00ba179c06680f1000e080437781a7004e071621384f6834f122c24b81c4800f099c0d68ba9121a10c400340f1878a0bac2e640cd89c202c402e800303fe09b413386f3019a03c434f8ba913562a2458f87f30ff2146c54640f18a321b2c50385770b5e26ac3c587950b2e1b0a066c65d0e821ce415a86bb047a08ec245861481630174058821b0e1209b413781ff0c7619044a640b180ba086c38480b0818b018404f801500d600942f8810d02a623ec5ab8add11ee2bb459484e1018a1c2438181cd019a2ce40d3854d164e067c33481c302ea076a066c1cd018a1c0c38486f3004a027c00a806b019601842f385f1021a054c47d8b57177a23dc5768b2911f22a5c27080f116820dcc17682ef155a07443d385ad0b621aec06687390b0a19742b841d192be2a3419c814d0f2a0b2423285770632075413341cd818a1c0c3848061013e005403580250be204340a988fb16ae2ef447b8aed09c200140d380f116820dcc19a833705de2a343ca817d15121bba0bec42b058e0c62078c88f018b018404f801500d600942f8810d02a623ec5ab8bbd11ee2ca447c8a9709c209b413781a1033e068c07887f30ff205f40a680c50416096c3778a8d08560b1c48d417d8346067c5ab806b019a147412d8a8d0f2a0b240e6837c829b2a0c46b8a8d13661e5450140f189c2043404f801500d600942f8815311ee2ca413781a3033e0684136806111f62b745208aed11f22a5c5a0805506e60bbc078814d0d3a1a9444b85b300d603341178a8312fe28bc21588430ce6077a0a6c26d01e2119413781a3033e2ab42d886a9019a217a078c4650d460c3a030c09f002a01ac01285f1021a054c47b8b4d15da2ca447d84e10e161ff438f811b172e17241368b4100aa2a242c785910a8a1194556833912b61e1c35383c70e5206b40bb82c5019a0df202bc41b0e2a1b241be817d16a100560128a170029005e439877d07cd005600a809f002e01a401280570e1607b202bc025013e005c034814d002a07b404f805700c200942f884e1021a1ff402a8a8301e2257c49c8afb16622eec0a88b9706e2034c2c8845f0671015608687e9018a01541b8414d802a027c00b8069004a138408681ed0e161ff40a6815111ee2ca4576826d01e202941b8414d8ffa1c2c00a809f002e015c0348061004a) (ReplayFast.packedGroup 6 0x8c20edc06f0a1e107458187ed10160a4446e845117821e6c3c2878f073a17842fb811100ce0eec0ed82330e7a0a3c47586e1016a050c004804d00820ef2119caab10161bcc395855f0c2220a4277847906c609640688a5311c62e6c47d8abf15ba190411941db80de143c228829100ce044446e8bc1083a2aac405819d03b61bcc395855f04f218441b1825901a2294c4718b9b11f62afc56e82338c7207720edc73d06f219640e8c88115e106fe40583cd07ee10ec399825f0a1e06fc23e84b304c21cf4119865d0d161a3c0ce879b0762033c0e88af311f223ec5c38add06b20d540ed83dd058d09862af872d06fd08ce21d850f096611f41e6825f037e1ccc1fb880b0e7a0a3c475868b0d1e05640fe879b019e08cc47c8a77170e08e41aa8173058d08ce1e682330876097c399828f07620404067815084bf12d414b850e846712cc1d388e8837f13a415286d70dc2234c2af81bf044b23ac14780b5045107064f3823d0482080c2914193856a15a200fc01f15de0ad415b8069055e0a94354841d0a12114428288dd0a0213bc23b802b0382001c57988fb0e3a2ef45108317102e030e17480c2803f08cc15b82b500ce00ac15281c1055e1aa40aa871d1442205c3f585e1044e18cc430888d003e064a0e0c2b7004e12940e08af115de12ec28484510a0a237421d85010f3613bc23b886d0cfa001c425877d0715070601382b7044a1e6c0e0422591062184003839b176624da0e0c027094a20a4113887b11061d8443081c10c1e097c42482b7055e009c21b88f7169a043c15a800704c21e8c5d985430b1a14342c18587072e17b439889490fae1ae43a88225079a212a12fc2af056e1aa415a802715ea142422888dd0a021e6c0338155000e23dc5a682270f4611842c685430b06161c39889490d72097c23a88e70f560e3a113c3430bc21ce20e0c027094a0abc15b86a9056a12ec1138af508a210ec3cd806702aa23dc5a681c10a8611842ab41c18b06161c398865b00860702113c87b11061d843068861004e211441886551092001c0658753079e036c5d987b10f3611ec2c38949044d12ee15a8af115de140c32886550a12141446e85010f36001c39c858709de11dc2f0894910aa097c47344a59102234c39a8af10a0619543cd8582893f0cb42628370892f209c577449585de1e2418b43db8b2216ca153c5e7054d04c62768a7105fe0c043dd81310606003c1c582d5067a0f6a245c2990e7a0a3410b8a9c89130cf41ae83db94e60c8a07fc23b02ea08f41ed849081f703ec00580fe86d70dac3a8880e89031f743a787d880ab146c02a43c9879a0f2213ec5dd1311031614b827c80cb0194062430b856a0c2a234c6d70cc1103e204840e86af189c25242938d960d5a12dc79704b506a614981a888c3043c13041198c12046209fc8a7027d11663828644880f1374203440b853e102a21bc6a911e110c615285f4885b127c30c40818102270a091c5e50245109e2f98912810f17a4043439d8bda254a17ec5dd05f904861ce812087fb2b3421b43ed915e1c821f3c47916f90f8e28d87950aed0f5e379873c87ab16442d843c9918a2e2c1c742e5957a1d9417243c38f3617dc44643bd8f9e2eaa1dcc3af0bd614ba1bec18915650dee15b851486af146433481750c39032e3e780ca86a317a415b833991fa292c36b8a9c866f216c325841310961d443a687d6866b13bc3d687d6864f2cf425484ee834f2d445718607034e16544dc430f8cd205d40ef430d915217c2158c451064d07262ef85f101fa072444d88a90e1a0adc15842fd8ed21c3436a873e85631b9439f41c98be203f445485df0be20adc4508768836f0bf446c86c882c31d8c29f4149927e0d6207ec8a70be1032e3df8752811305241db88a7011205241d0845305621a3c065816302ba17a40fc80fd0cb21064469806f03921cf428784f107a60f2c18781b681fb114c4fd40cb8d1e114c4ee81f70e821ba437088d30ca209d4415885c81130584065830d08a61a44158808903f22bd432c841903920124006800902920eac19a85f70c3603f40b340cb82920edc45981610292114c158868f01960cd457a86590ca207e40b18740866b1a3c0a48453056200d43a1816302ba2ae43448af5036e10640e440cb8d1e05840a4845305620cd40658af504ea1064187c2b104ea0c3c0cd80090391032e158845302c21a3c19a8149075612641db83b10f360e8430880cb0e7a1d0c37985e90be604743f7882f119e03643678a1905862d3423043358c122bd432c8274861f0ac40fd8ad31586058c304830a82c305241db845305620f24187850f07da0fac459868f02c10c3e1e483cb10760522186c14911660eda0a4c0270562114c187830d140214541f5814911661a3a187c027061e229c347430f94022ecc22982b10a2a11a42d184f0861b0f241e58453056201bc4f142f78b221fd42e342f3899213dc1fd83728593107c26484f6858f0b9c19881b915c50aee0348561160a15d2131c2bb0715096e3cd892e84ab0afc21585ab12aa0c62119c45115dd08be14f844f0c9a086e1d9851283df226434741d1930a1cf20e6c29f036a19ec0fc41cb914a11520d6c03504ad06ae14f837a835313b4147828d0366072a0d3c69b0d4608ea0c1c7ab0fa505fe58385990731027e5d987cf0f7e)) (q (ReplayFast.packedGroup 6 0x2a5c53b82b5021e042409988170fce2284229868f015e1aec0bc873c815f16dc59d85190a3a213c36440779136009c006405f8f3620ba006c077001901063d48554801b17c4020800d07da00aa020c05f03ea0a740208077076e144a03bc89b00190106006889d053a017c0fa864d0082003444d807680f725a43a14041823e01ec02040778c9a017c0fa83b706f60fac2fd829b053a01dc42b80af02b2102c56941598506079c3a0403195fe00c20a8c60d128903e608081fd05be0542071c06f017b220c3de87cd10b6211c3a9400d801a0216453861e803b007407c40818222053a03acad115a618ac13a404184fe0df4092400d8082003402f81f5053a1bac48f837a8083017c0fa800d06da0a74020855f010a17a42fd87ef0be617dc1d883ab02b205740b1879b0102073441784c30c9a13ec469860f1436288c50c8a1d07a208b439e8697170e2a5c3e480d90d1e0b9c08d8075033a116420388c90dde1b2c2a6407595660a241f983748083003402f81f5053a182c34286e10e86086c03784e903661bac0b18ab8801b017c0fa829d0082157c38781f116ea1b843a18347043601bc25984e903661bac0fc822301c608a4006807508f2066a03ac05f03ea0a74020855f0e1e1b8410d806f09d21bac1d988a115c1010614e804103760ecc4f48041053a017c0fa80750a1e19340dd83b311422182042c8ef11a901d614e804103760ecc03784fb0366020447580b500ea0982020c29d0616017c0fa80bd008201bc25a84af096613a40d982250dd623ac306821f08f21adc1d1891d0319010605e805f03ea0a7428783250c9a13ac04283dd031a062447281cd11de01040cdc093109906365518ad315661adc23d868c817b017c0fa829d010219342578325010a0a241ee88e50c1a073455188ef109a02f41148184810b19342578325053a017c0fa81b511a61cfc1ee881c8103017c0fa829d1361017e14e84e5010a017c040818d0862128c22781db03560a3a0c6c08100be0214272829d1132114c347829108da27b4146855f031a07ec071824b03ed062e19e83c881030204272818b113228020c5c08111360eda040c4a3094a0c9445083b680bf021402f822108da09ec5268081053a0c940ac87408103021402f846d09ca0a74287844f0102062c0f183f083170214040829d00be0884526827b0e7a0d94372408189ca0a7402f846d0a1e113c1488081064a22b423c408180be09ec0428221149a0a7439e846d064a09dc10e808107960a9c1d18437028607cc004862b0335017e0c5805f079a01bc04281ee8317021414e81b10316157c14081e8831706c402f808509ca0a740c5874102b2144a0c5c3cd031506c61e6805f00de093c23e810101020214272845d07960a7406781e10abe06c447581b50c1e1a5c39e87410d760e441bf82a703ca08bc426806b029e23e453b8b87152e0d542d9823f03c607ea1bfc37f00bd08fe3d380a902de066c11f800b0422249c3b387b90676050c2cd437f879a0dfa0f1c3ed08a507861e6805f00de02140f0889b054d078604284e5053a07840f1862b15a607ec14080e30e81078e04284e5053a1cf43a1828101c607e20f0c3cd00be062e229889900dd017e04284e5053a078c2af81f116ea0a040f4850f0522113c02f81f3031622840f2418b8082020404280cf01a20be41ce80bd0285017e04281e3053a157c5ba828103d21394287844f03b60a4420e832503e2184438786f3020202040c5862b0e8607840078033026e1ff445085f1109a0eb4068879d00d6017c5cd84b711c507a608f812500f6062c0f941e3810a139414e88eb03c607a223dc0bd086d07a628781e90e79078e272829d11d606d404288d30722078c1f6829083c70214272829d1606056428781e90e81078605b847a8103021427283cd053a2aec10a84c909560a340da8035035a09640f081e3010113262af8713030e06b2252c4e5094912b6459804e894b128c148447b895a11ea042c4e5010a132425184a4899322cc0424485827a201c1b4408589ca021425184848977163c2c98a80895b1eb443744a591720a42242c8a3052111e61dd804e886f01040a1436586ca109644d83ac87e312cc1b283ad07560f74450845287bb076c4f482b50e7a234c37488a104e50c2e34286e10e79076e15a855f0e1e2dd4370874303b607d410dc23107ba143a0f2c0e300a60ad42f883f1036607940f3830b0436144c28785a9012e0e8c23e806f0de604443fe814f11c62e6c47c88f70b262e1c57684850df62a242d2854f141d0fc607188ef056a23ac2af8b750e86234c3158ad31132114a071c2b507e2213421288eb01c62dd421b844f043510de02080bd0126050c11183a308a62264491442587e20ad40f2881d0a250fc615a83f111d6157c5ba88a108a6063456943f1856a06cc0f2850f06ff226c0374261889e0ad44f942338016050a0edc1f109460a942728b03079a157c370870f04c2207402781110776076c3e88363105e08cc51180d107e1098625182a509ca098458143478abe1b840f8870f096a08cc1bf83cd09ca08545818257030e063c31287430b7620741b1815d009e10941a380f886ff12d42af86e10e1e08c41bf83dd895a19321bfc55f0dc21c3c25a82310c461d0c12f8b0311ba0986450881c8467096412e82150c62) (ReplayFast.packedGroup 6 0x1aa40aa88fb0e3a2d5c51080fd02b2177417e80990cba2a7439785750b3a150c33885d081330bf42ee86e50e720d0c414801f0a2e14d429b85731012150c04c85b9001e04ec2ea41db8d0217c4027800d00da1e6c07e82af05fa043c0a9871d144205620e3c1110b42054a0d6c16f0359070e17582e083571a0437240f991d603e4147419b8fc21f9c1cc4193917e12b202cc2ed00b20c5a0c4c5ab087a2d420bec487040208f2063c68b0dce17b4157874280b7220c3f6868b115201bc251843b00b6205c3cd825b082602f401282a5037d02f615b83b10a25016e44188a900de10ec02d841310b5016e23e88a900de12d4259843b07ee016c06c80bc80b7286c5c380c7143a2d5c51187910d161a3c32e835915e60b9c1a882b70a260ec43cd805b127d01ee47788d300f505e6306829f0d1e1c3c1bc40a588ca02941214157913600aa055c5f101a6055447d8b5715ba23dc5a68aed11f22a5c088849f174605e428e817d02ae163c35085c50a92151c36488d7065e02aa0abcb4d15da17c429985c50b2606244c786630c7e07742198429085e10845718157160e1dbc3324189957e12ec26882f506e505f6088833109a22d020bcc17d07aa05e20bec58f0d3216ba0bcc5330ae217142b98663157e1dbc268837282b70a940ad41638b822e6c2a48950805b17c454980d310e600ac402802d0aca04f40f8848d0bb213dc1aa877f09860cac1c941618cd2071a06bc68f01d1019606b806482b72aac399806e82470a5c4b3406380c6281200bc39f002e2a4a077c5f9074a1602073c42908422d4206ec7ef06e103363e788088173160c27787c10c4e069205bc1c90be2000440440b58f0a159a04dc39710c212cc0bc408983660c64073831680ff147c4e58677006901f61748ae680e70aac09183b7114e0fa202fc37710b901360d1826a80971e143c786c880770334013800d00be00ec1d58089009600ec1d5805f009a1fbc029811d001a076c5118adb0f92058c0e1403b80be012c155800d007621d42fb807f00e6037405a807d04b2094c371819907ca0dea03ec4b5115a2aec208868b0876168a02fc04b05560ec4038807d15d6022c57b809b07620aac0c9404d80960aac026805f00e201f457b81930096017c045804d00e22bdc575807d0556026e0d581690172066c37385bd06ae058202fc04d00960aac01d88750bee01cc06e80b500be1b9c5358259115a12d202fc2ab009a012c01d807f10ea03742fb8073016a02dc02f809b00a6062450d8a23170e2b6c3e4817c80bf12c4172825307de2af201dc04b05560034122805f02b603bc25881e109822c0c1fe84090db2116c1e583e50075078625884c108de111c55e802105c9017e025800d048a245c155816901de03b2026c3b1009a288c02f81db8762062641781638f32226c554404d8096058c1d583b10fde014c08e82ab04ca2b6c3e480ef10ea026c026817d823a1fbc0e6800d09c22a2408d818906e60dc449f82ef0d921e3c0be882f051625ac5078a1b1326035c292849d152e1b6c43b85b6809b073400686e709c22a240c4837305de1b243c78991086a29aa025c11d001a012c2fd85f30bee1fbc02683b1075601b43cd882f1446286450e8adb0f922d345ab80150362070c30386691181070e0e681b30386108c5a841cd89aa2a2a0e1c319062e0b0c16082eb083613545a841b3885608da0d8c58f0e02171a026c04b0bf617dc006804d035602263cd8088835717ec2f9819b91421144240862e809b012c2fd82ab096203b40b2804d1142059a0c9c4b1001a13045818a7b08860ff423886e30332094a0b3c45106f501360a380ed09620aac02684c108de111c172404d81da12c4155800d09822c0c1fe84090db2116c1e583e504a602d4115404b8556012c1d580ed02d9012e155804d031a012a073c2c30d250136073814702cd012e02582ab009a0edc077868b0e861d0401a864f156903be3cd800d011320bc270879b00da1fbc08e8a23143a2dac56d87c916ae2384544811b06e60dc40c4832f132210ac349896b0dde148459c857703aa070a026c027009a226c317404d804e0aac0b5816d15ee013455a803301de02fc27087fd0822012c08e800d083a23742238acd08e2022435d80350dc614ec31a83c300da232446189cf05de0bac1328adb0f92086418c834b06e1012e15583b102d605b457b804b05620636450802681131cfc1e98538802b1c1c5c1400d801a009c0068015114202220c4c3310fca0dc20bccbb30a1904fe0b782408267080411c411f8212040c5414119896a143a00ac015019a003203bc24d016e0e2a00ac00d00ee0052057c8ad004d01de0068077004e1a3415a80af001a001c450889b08a621845708af5176609d4287841900dd02be0068077000e009c15a868d1142226c2298861096a2ecc2874077801a009c03b800d000e0ad4057810f1136228409f84b508a61a3c1a1850f02322eca057cb550e3a28843cd8077056a205c44d88a1027e114c3f5817880ef0034003806b0d5201dc0c982f9074605543cd871d144202bc08f813302b31fac40b411f8f361aa403581550e3a28844f288fb16ae23dc59488f9152e2e1c0038817111e22443f3826d016208040ff895f0ade2a32057c00d000e01dc0c982f907461e6c354806b02aa1c7451089e511f2)))) (q (q (ReplayFast.packedGroup 6 0x2dc254843f024e1a3c4c2847d005e044409c8b228277085410b8a73153a049a09cc02f113e2294549805115f6267c16688fb16ae23dc5768069083a108409381338cba04c600081110ffa16d41b8837314c22b8c1988947040e0e6417d851b0c51049e37482990e7a262c577407b853e01ea090c2990dd21cfa07ec68f054d00be01780f5032606b407ac02b01ca0e6c0dd861f054903961f6800081c70a1c1c440e1951a1afc3fd8a25035e0f042028824805f00bc454839e805f22a401740c786b201de59581d2805f01dc44f802f1156072c1b084ed053e031c40c807a80ef22a403b40cb800202dc37482990aca085c2ff8a9d13d5031e16c887280ef227c59a8001113e0d84276802f00a223e45c380d3115621cc3db8303071601dc131832b08ea11ac1aa848d016f1ba414c825880a300040348560805f00bc05b80cb060601440278395018e0382028c39505a60b5402884ed042623d2070cabd0646129c45d8a72818f02dc0658303005e013c1ca88bb0911014659584ed072a0b5c16a821305fe0e24404833f0682014440640b7805e02dc0008395018e060c16b842d14f60c8c595838101c1031e27583950602031c1b4838b04262cac16a80e1849e2af2063c001072a0cfc1a0833d06be0d6c1ae800f0fa629ec595876106520d9c1e740b7916a00ba028c00f0eee06f4182831f00a100be54984a100021eec40c802f063a0fb4225402f913204c2000c02f000102465ac85c6811709e40f940718fde04442e4401f8276001c09c400180e203f41c8801f061a0adc00085ef0daa2164328864f0dbe1b94345858315ea2bc429585628107022c55a40718002007c2f780fd061a0adc535401f803e17c4003830d114e01c200fc0fd00020c34063808301c21aa4006868b0bda17c434086e510d61bcc3e8809100ce007c1a1810f0fd6238c2a180b701ea25f42c440b7861a003407086810fa20244033808301fa000406385f10bda1b94435801f06862cdc38e8a2111ee2ca447c8b870d521bcc3f5810f11c6150c5cd858d0d1616f428b852d0c5a205c3c2878f0b12023c01980e30cfe136405b40e3858205c400d40b782fe02dc33f401f800203f42f686e514d60c3434585291052007a070c30d000203f42f682b7035629aa05bc4df15c5024607e830d00021a2c2f68451073606ac57a888b06ee21aa041c199061a01c61ce8001800203f40388681061a0034041800701c2072202dc40f00dd000607e85f100e21a0418680830002001c1d8816700b60c3434080fd0dca17cc15b874280e30c34000839b012203f403840918be222840418091021e000418680fd0d02037400685f10d522bcc47b8a41169a2ca4372839b08a21fac38584610a8e02dc0718936816f003426184e7176609bc136806f07a220ac10084ef068a218c44b40918be2228407e8001061a1a0435580830dca0e6c22882fd01b61cbc3de87cd016e1d4c13e82d9026a024206ec2af01c901c62f982b70242236c038812702d5033e306860b0d2a0b72054cb2f15c605d40994083819e000405483b1054206ec067800101520ec42008082819f02a406e40838be60a8c25f808300e2236a054c5f111421a040e685f1061a03f415282fd0fde0444006819500020a140678af311f62b7447b8aed11f22e1c53b8069015216d40a9878d0f060d541ac833103721b240ed883f07821374167837302e2004a0a9c30d01fa0a9417e81cd001a06542f88001050a033c0a941db93e2249c4888195061a003403480fd01522b8c0b9823904821a7436882110c0219a40028918839b0c3407e80010be206b602788ad073613ac22885be8333064c2f841958be2228418680fd0dce1a0400084b5052e11444058431023216ec32682591056085c11841858e7a122c54e86830afa199c0cc8049046504de54e873c8153000423e80a9026e0ec41508348826f02a406ec5f10f8e22ec21340a98be20c3400680a901fa03743cb8137009e1b942d3818502a7168457941378d6a037618680fd054a0034054806908fa00042f8845105fa04dc142850f02221fbc24c8493019e130c272864d02a61b9406e8b41105623e447b88fb144608c45c38aed15ba20bc23482c706e619741fd840303b902a62f888a1015106162ee896481530c3414b847d000217c422888a70dce1594287864d1136218454e85bb0151037608887910f92053c1a680dc826f13ac1cd850a81ab0a7c347873c8183085c0d640a9842e0962051c29904ba03040c38185026e157c0d44001861a0002050ca83127e03541ac409d8142171c051809d06a9028605080a906a9038637285f3056e191a04aca1d105d01f627184e700de08c2017c8a10be100062f888a10d02003403685f10f3600bc000807d012902664c6893b039901f60e4811d0be21fbc1b584e10e16229c37285f3056e1cfc3a1865d153a26d4357854300b617c43f784ef0f7a1f34429882f0ea61e0403e8a22812b000407e8426800317c401786810d560eec07e800102b500be340800d0be2013c04c81c90742025407e86e50be60adc39f86ad07a6038401783f902b22c0c075c51309462372070c7d1012a0e840e4800d0be216f43de87cd11b603ac0708127032a0b8c0ac8b0308d6239a0acc4e309ce2ecc46e806f10560fd204cc6810be20034036879b03b6) (q (ReplayFast.packedGroup 6 0x1aec37088d30e5618d4005850f098619345a083d1014a08f422f80fe801718d4006807f11ba13fc22e80ff03fa0a3447580490cae050c0058949043d001600487ed00fe226c45388a9000e092c05c8111001a019c0a788f715da2a2438e8a21169a05e40ad847909660a94345873d0de6157c387821b105208c422e85f5083a205c02580b5106a24ac5a8882d0009002645488a700fe002406986a902890026454800d00fe226c453868b01b6019c027815511f223dc47d871d14ee2e1c54b8b29169a2b74510800900461fac385810f0f46205c0bc8199035a1e143c7804b10c224ac5d98019055e046446e845d041e0434134831506a6067c49f4019809620dc3c78785073200640e58b2f03460622011c0091152226c03f88a70d16036c006806702aa23e454b8b870bc2292c011847d110a13f4283850506aa089c39c8497065620a4404805f0715008e345802311a6089c41489e10a2208942068172804717843048557044e160c35d8238801322a444d804f00fe229c34580db001a019c0aa88f7169a2ca447c8a77028a008c3f5870b021e1e8c0d881ad0012130c5d9871f04da0f440d0819f034608041e381a7155e26540e5849b0481002644d88a71152008c1cb807f028a12cc34580db009e14344748447067a02b417287bf0012002c0a088e6815b03c40c580ad0281008e03f83850d16178401141ff8dd2001c14c80b70e7a085c10a855f105208c20a2c39702890626134826f046a118c0ff833b06a9006611489e7030604e405a804b031206b43098801021a006429341f78ea207da0b9c74d1096172a00bc01715e901c6110864c807f1ba41a3873c800b0444033814f11f62b7447b8b4d11f229dc03f81730b56076403881af0cea0014108803e84970a9434584510a2221842188af50abe0f3c4188378844320ac110402380fe036c04d843b11ba1404066833d072e0ea41c7894f001e0c242ac802281b7114406d809a848721342b2423f891e0d6209ac07f0055039642684a0815f0e7c178407f80fe007e45880af01c9003e09a801f001d006600c835280e318dc31c807084670a9414241df821e1c2c2698b29169a1ecc13685c3034206fc0d68ae8820f01241c6407f914a01fa064c10702162c1a045c55f0992061c045407f83be08cc06488a300fd071e3c989a680ff2134003807e819322e411f879903be00340338233038e032211fc2331142009c09141df8466077c45c84b5004e0e8c275843883bf228411f417582ea19ac0ef42398a2e04e2119c8a3114a090c0038233001a02e415288a1109a2a4c12586bb0471092e3548b4711ee2bb42da8067086a23ec5de849502221ff454488f9152e29dc114824b06260224120879302e61a4a125c067086a1aa45a388fb177a125408887fd11ee2bb454488f9152e08a42da8493062602243c986928487228c45088a5047f213401383a309d60a945818885047327243a14233914a228401383b3046508de1cf884d0b0108ce0dd88a3054902e615285e103e225943a086d70e45000605c800080cb019400041b183620002117c9f50001018e0318000845b0f8c000401d803a0002115c4bb0001069e0d3800084530f6c00040f181e20002112c335000103ee07d800084430cdc000421f877a0002106c20d000100fe01f800080af015c000421d86de000202ac055000105360a6800084370bdc00040b1816200020fdc2bb0001000e001800083ef14c400041f5967600020f7c445000107a62b08000834b069400041e78aa20002097c12f0001079629e800083c7221c00041e18ba600020edcabf0001074e38a8000839b2e8c00040d381a600020e5c6cb0001072628c8000837f163c00041bd8d8200020dcc6bd000106b62c980008357146c00041998b2200020cac51d0001036606c8000832716c400041858d9e00020c1c5b3000105fe556800082f300042c786ff1735054e37f85c681a300040a788f711f62d345ab8bb70b8500c62a2870511c500be01788a701e600ac451802f800203cc006802f054a0a1406980d115e61c7451088a108a200c4000815b054a1fb440b81530a1e1934415833682a70a9403784fb037d00c600080f3054a0a14069800d005e054c57988f9152e2e1c53b86cf093200c20a9c0d111420344079889b02a5034607980d10245054e25a80ca81a3000406880f3054a0034034802f076606ec14286cf0932158447c8a77170e2a5c018c55d048208f41ac8b3b0b6605cc16786a3006224f2091c3b3024504e62db800081e722ac07941058222000447b8b4d11f22a5c364859105ee16c42d985c50c7a24d2079c8a9005e227c452813903e2179c07e856509a203cc0288afb133e23e454b8b87091a0b3427b841d0842054c54e86970002034c439876b020a0d54173833116a22b8c1cc89c50b360dba0a9c5e715de220439c4139805e1344000802f027203445a38afb133e229444f89db091a13dc20e8153053e05e457082730c1d054e00080d1168e2bec4cf848d09ee107447d8b5711ee2bb403482cd084204cc4108293015700045a38afb133e0b3403488fb16ae23dc57688f9152e1ff42da81310156054c377413382662bba0a9c66306de163c2a64139914a227c01782990dd2159409d80b7097212a421f81270d1e1cb409c84c3030904e6452889f0276) (ReplayFast.packedGroup 6 0x34c01c801b00460e7c1b080af09a61c2c08784f704da107401e845d08ca0f3c03b834e807b007c2698001006e014447b8b29021e1c2c13687b303aa068c0cf81a115f6267c16688fb16ae23e454b806901a6006407381df078e1bbc5088547124a08341078607035a072410e879f0aed006e01c8001006e007c0288afb133e23ec5ab88f7165223e453b806901a6006401180af09a61ecc385810f09ee0b340d0819f034607540e7826d0cfe01740e080a903c60344031801b05961f6c2a3879e8073007c27a8001006e007c02888fb15ba23dc59488f9152e01a40698023015e134c3d9870b021e06840cf81a304da052c106854d0392058409c403780462a4c017c89f003d00a6455801e804b068436340239152007e00c802b114e006401580190046007c000802502b611e4228802f01f601c412f4025803e0004006806903d21c7451088fb16ae23dc59488f9152e034c012802901ba1e6c4f288170fd61f9c4478891007200dc302869d0d3609ac1368193033e040c0ca814c806f000400f871d144203743cd88170fd6279447d8b5711f22a5c5c380d3006e25b454a821d08be1c6a01bc7e70fd6008c006800103362a344f888110da618040e48669006d00e600f8001001a01a40f488f7165223e454b80d303ea04e40c18a8d032a072408f826d04de029c3518ac480530004012801f001a01a40f4871d144223ec56e88f7165223e454b8b8701a600e43cd862d13ca205c3f5888f112200f40de81cb005225b454a821d09061c6a014c7e7033600a45978201009900f600f8001001a01a40f4871d144200e43cd881711221f9c4f288fb16ae23dc59488f9152e034c0fa8139151a065408f80b080730004012801f001a01a40f488f9170e008c06980190736114401c893708fa031c037403984422eca014ca8d0d9215345a886630879007e12888a7007200a40008019054a13e41d6801f09620d8c0654039803200a4152842509f1007e354801f003200a41528385001a0004579871d14421fb420b4029800e0064015800d003e00a42158423083a00640a286a9070a0e5c00080690f362bcc47c88f711f61c7453b8a9716522ef45ab8a21007212cc28684c3176620ac01e86bb00fa13bc35786b3102e2bbc3ef87eb0cba1cdc4c08574807b1aa4000800d00d200f408481030082080411d81d7039e15d42bb826b0c7a1c0c0bf4041801a2b8c14585db1326126c2ae403d80021aa40068069007a080405886ee807b08ec0e78266807300043cd86a9030a07d40be81830272205c5718b51032a1e843b686c90ee20b42014c019005600640a286a9070a0e5c00f8001001a01a43cd8af311f62b745de831706320ba415e889b096600a4286815902de167c04d4029872e006428088dd085a0ea405680cc803f007c0038232803f007c011c89b003200aa00fc019074e1144259809f126d006600f88bd003e00043368019004600fc0698155115e23ec5188b57177a23e454b800f001a00a43ce8435092a08b438c8449038607ec02c81c90c822eb40d780e10372244411480408053007c000803f115e003c450802f01f601e200cc01f000201a400c4023803e22f4000801f0cda003c450800d00d200a406980f5008a1e7447d81fb0892255c5ab86410072081c201890e803f2294006803d004610d400782a51142012401f80d300021e74035801f068e04842f381110ffa053c47b88fb15da2ef454485b50366071c24a8b51020900f60118435000219cc024803f01a61e74035800f03d223ec57d825503f6255c56e803d05d605d447981dd12d619045d686f910ce135c24182090cdd01264528048803b0a6400e873c8093228400f8023007e034c000879d00d6003c00682a5074613ac0248673086a2c0c25a806f03d20fdc47c88fb04aa07ec4ab8add177a2d5c2a385490a8a05d447981c705b606dc0ed87c510ca0ccc36e401d8abe061c14c808b0146214400e4049900e179c0f8813d0bae0e8c275848513da1ed405d403f91420ffa014c8a104a1008e452800f000200bc45082a5024603ec1424019917a0032007c8a503190026100826c800b0a3408388ea800301fc0028001115600aa000c07f000a1a2c4268019113e000412186e912b2001c11b80090052201c50a800f10e607dc04740098032227c00086e9000a21344ac807f0486001c11b842f00ce0394269810f000611fc591400180120064000889f110900260118019000212f444f8005109a01fc34587390e861f0401f865110961dd43bd881f034a162428881eb00120c8201fc019113e01fc345888315e1000600c889f000a01fc000887d109a1a2c39c87430d5e002c328860f1052144411888730eea1dec40f858903d613cc190400b8b96278454f81a48003006444f8005109a01fc345803f0dc2234c00586550002209c0d2400b8032227c03f800a807f008c00c889f000a213403f868b0e721d0c3e084ef10e620a40d2855f06861dec00382b915ea08dc220845d0005008e00289db0033001409a400b8d160742004c3e108ad001603f889b114e22a43458009000e092c0ad84790966001405f86a903fd001645388a90012001c152807f0d16226c01f80090fda01fc44d88a71152001c12580b902220034033814f11ee2bb454488f914ee05e40ad847909660a94405868b000a))) (q (q (ReplayFast.packedGroup 6 0x14e421f84a8807300dc01c8ad68123044c4804083837a072c2a64081822e1cea023c1ad008d01e602e880a80e706b448481150121018e0188b028097003401d8081048a245c0f78034808f04542e34009804e012c03481f100c60164022800d00e6007c067800900f2091402381e080d3016402289a4809707c402e8063008a003400f85a9006a004c0f780b3048a15fc5a240098012004c034804a80030004041408f800203ba046c00102cd01ce00080728117000405e40878002035a01dc00100750206000822e80ff000406f407d80020dea03cc001052901de00089ae80e30004074406f8002021a035c0010c5d01a6000812880cf00041594063800204b202fc0010249017600082a280b300041564051800203b2027c00107610136000815e8097000457b4045800217a2020c0010bed00f600085fa807300042f5403780020ed201ac00102d100ce00083aa8063000415b402f80022aa2016c001055500a600083a4804700041d7401f80020eda00ec0010741006e000812a803300040ae401780020592009c00102d50026000816c800f07243348576800b00041dc40038cc61c5a000c0290026000c0028019004603f4000800900d6007c01b80d3000e134404081110ffa23e447b88fb006205e45c38aed169a2d5c02a85b5136e046c1b88373032e0cc4197893f047e1ba406a86f30abe2e6c02b8611030e2c34115875500220792003c0190006004c002868f006e001c06a801d005e157c25488290071001e00c800300261594002868f053e1cac01a81b5000e0102009c01f006e0004004806b03d22bec4cf88f715da23ec2468003000a006401180fd01a6004c26881110b6a1ff417981c5006205e45a0811b12d62d44032817b0c0d004e00280030012006401b801f091a00bc03d800100d607a447c8a77053e034c00986bb0e56234c12081b502de03e4551844d09d9004e0028003003200bc06a855f15c200240028003003200dc00f848d01aa000403581e915f6267c20e844109ee117426688910006157c30886f3003e00dc000800900d607a447b8b4d11f22e1c24680050032008c07e80d306b20274124893f02160732004c037003e000400180f301f6006400284550d1e00bc0934005803e002421780050006006c14c8001006e014457d899f11ee2bb447d806901a60064268802f00460b3427b880b0bce04443fe803102f22d044db811b029625ac2a6817700c90026002800300360a640008037003e014457d899f11f62d5c47b8aed00d2034c00c84d1059a00bc40580230bce002423e802d015619a409840098006007c01b800100a22bec4cf800509a20b3447b8aed00360a6400c802f1016008c2f385b501a61ff4034811100620dcc37c813b0dd223ec5ab8add14ba095c0b7801303b210740994005803e0014217800300360a64000803700a22bec4cf8019113e1ba4405800909ee130c019873d0abe1c3c4148017095200e6577840d15e1005e00f8019002d0026001801b0532006400f803700020144002889f0dd223ec56e847d00121cf42af870f1052005e11884f315dd0016001801b053200dc00f8019004615941cf802f0dd20d8409d84ed002e1a0c54e872d006614e43338005083a12a420a80f6802f000c011839f003e00bc1b084ed0036006409d86e905321cf400b855f0e2610fc5398829064e12a423b825701c6063c10940338036000401b805111f62b74034872d008900b621084cd09ed006e0008037003e014457d899f11f62ef447c8b8700d2034c00180fb091a03cc21784f700360b24262896f04321e2c044401b803e000401b805111f62b74034800301f603cc217830f091a2bec4cf84f7177a23dc5a6889f099a131c4498891005a006c01c8663006606ca016c037003e1234000805115f6267c00180fb01e610bc27b84c300d223e45c388fb177a1c74510803d0059011600182990032197454e81dd033a199a020c4ed035223ac1098215134500e6354801f00022bcc47d8bbd00d610bc47b8b4d15ba0c3c00d866300660c5c0018ae316a21be430381d9037e05c40b1403380021e2c3ca856b03b6170200dc01f085e000403586a915e623ec56e830f16ae08b447985ab039a0324571400980060a6400f842f00322a7433c80c10b3d001e2268648800700a40038019005e006c34780390046010400486e9055207b41eb810f006e034c000806b02aa2bec4cf88fb16ae23dc59488f9170e007c26980030f6613dc13683c50416067420e846503f2088c1a7809305820c440198b07048e2822004c0390046002402240498f160e62004c10f006e034c000806b02aa23dc594801f09a6000c3858008808b008c2f38041006e00e4069800100d6055457d899f11f229dc00c801b0d1e00bc00f84d309ee1074046801f006e034c000806b02aa2bec4cf84d309ee107c0e288fb16ae23dc59488f9152e2e1c37780b10212040c0504041804600e400d8037003e123423f800303d900e600c801b0d1e00bc22a8023002f005c577401b803e00dc000805115f6267c00d842f0072134c27b403d803e034c000879b077e0d5418b88170656030a01cc01b006e007c23f80230006008c0178037003e006c217800100a22bec4cf88f9170e00b600c85e70059006e0008037003e014457d899f11ee2ca447c8b87005e) (ReplayFast.packedGroup 5 0xe004800f000200140088031001a00cc259802d09f20e0c03e846f0e16138408e841d088e2374039845d08e62f0401a806d0f36000c4cb88c305da0bbc0098025003a02fc55e82e50042051c00b40258d7606f40e584ef155e181c41088d716a2205c16283df14390076039838704062abc120892d126224cc5a68add14c6171c18781f503b5004e3cd800d00da027c1ec8319177a0252008c00902ad003e0ab801c80030024002800f1152227c01e8037103e01e404483611026134c385811d152621cc3b587770ef2000418d841d08aa024c039848d01b213dc4cd8999170e2a5c5948aed169a25bc1ac8043010209bc1b985c903ce00940e582cb0a65003e004804f08a20234045802b1136016c2594009800a22844528899003e00f40188009001e00fc009804b002212d43748121160603142af81910c990046452800d00da1e7400288a1003e00fc025843501420364080805f0022009c01488890e0a020c19688e1090625c44b98b8708ce2ef44b782050f9500a63ce88a5001a01b421a802711860bbc06c8673000a26d42a2808311c2120c4b8897312ee1f245c38b570dee028c00381d2804f2294006806d0ce61e74002889309ae26d42a28082802722844528899004e01aa007c009114a228400f8899011e003c00984eb096a018a004c8a50062228400f8899004e06ea002c07b0072002400d88a9113e01a40378029000a026c24680d9085e134427b899b133226745c38b2915ba2ef44b7804d00da0c3c028805d0e121c0c2a68b2f13761e54024405d80da0244040805d0f9501460b88064809b01843458051009a2852004c03900f622844528009007d00e603d8039003622a444f803700c1006e03d802b1136006a01cc8a1113200e203dc8ab010901763ca878b16bd011606c82e70922010e0de81bf030500d60208a6b0f9e1d0437088d30c9e069200ec031003a00d45d984af11fd00d601880eb00c500a60148060803700c40228338802700f403d805d003600a400980350142025c122807f0abe010c0a888d480df019c01e818100dd028e161875b03561b32044c0290b01020e21a879d00da1ff44cb867301b2020c37782bf09260c1a041c0d901061ff40368089014615340e4812e814706fc0a9408993a6276454b8adb04520222050c035002609140f7406b807a00c403586770e2616a2035c03d11a623544e3874280a3010452587230dae25e2016c051005a12cc01980630dd20ff4035409f8bfa126a03cc03d00f10276374805d105229742af8217026d026e02e80451015024e01c8037007a0164374881f00e21cfc43f88130d062a7435887790636)) (q (ReplayFast.packedGroup 4 0x1e440f8089004600dc3fe8069009a0034037400380f60004001801b0ffa003a001c07b00021f7c450801f007a207a000c0050012000400188a9113e00f403c84d30e16001c005801100ce1a3c04389dd0e821aec37488d3091a036400a841d09ee004c4cd805314ee04fc0f940158ca21a3c0338aa313a201d2009c003113e00244548079000a0004269870b000e002c0088067010e1ba435d80d9007a022408e848d070e080c4698635013201cc27b899b133226745c38aed169a2ef44b78a8902360dcc02a8991127e0bbc3ca8056802300f40448079023a10bc00680590dd201c439f8a9d0d2e1ac4357827108fa13dc4cc899d16522bb45a68add099e127c1b88047002a167c4fe817710bd0036217848d01b213dc4cd8999133a2e1c5948bbd00a225bc02e400b800622a401e889f00121a2c0058067010e01dc3a0864f11a5002e0038003113e00244548079000a00f4044811d000200bc385809901b21234269842f09ee266c4cc8b8716522bb4048808115120522003c0031152276a001c00900560044004800f0062003400080050006002c036879b102e286c5118a1d170e2a5c56d8b570366070c4c78007008a12d4374803b013a056c405822509de00643a783e7016d002e004801100621a2c0208a6b0e821b5c46986510015) (ReplayFast.packedGroup 0 0x7b00021f7c447889100062294454889f007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok652023 : (runProg 6 (evenMask 217) (s652023,get4 s652023 0) p652023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  intro h16 h24 h40 h63 h64 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s652023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z621,Z3769,Z621,Z621⟩,(R u25 Z1353 25),(R u41 Z2085 41)⟩,⟨⟨Z181,(R u118 Z3201 118),Z181,Z181⟩,Z768,Z1503,Z2260⟩,⟨⟨Z300,Z3399,Z300,Z300⟩,Z968,Z1638,Z2397⟩,⟨⟨(R Z484 u9 9),Z3559,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1187,Z1862,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2946,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z660,Z3831,Z660,Z660⟩,Z1400,(R u105 Z2145 105)⟩,⟨⟨(R u1 Z201 1),(R u64 (R u63 Z3269 63) 64),(R u1 Z201 1),(R u1 Z201 1)⟩,Z811,Z1529,(R u41 Z2289 41)⟩,⟨⟨Z329,Z3441,Z329,Z329⟩,Z1032,Z1728,(R Z2434 u127 127)⟩,⟨⟨Z518,Z3619,Z518,Z518⟩,Z1235,Z1911,(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3019,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z697 u16 16),Z3880,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1430,(R u41 Z2185 41)⟩,⟨⟨Z249,(R u64 Z3290 64),Z249,Z249⟩,Z895,Z1551,Z2338⟩,⟨⟨Z348,Z3493,Z348,Z348⟩,Z1072,(R Z1763 u97 97),(R Z2486 u128 128)⟩,⟨⟨(R Z559 u73 73),Z3666,(R Z559 u73 73),(R Z559 u73 73)⟩,(R u25 Z1256 25),(R Z1998 u40 40),(R u118 Z2771 118)⟩⟩,⟨⟨⟨Z154,(R (R Z3104 u116 116) u128 128),Z154,Z154⟩,⟨Z735,Z3910,Z735,Z735⟩,(R u25 Z1453 25),Z2231⟩,⟨⟨Z277,Z3333,Z277,Z277⟩,(R Z931 u81 81),(R u63 Z1573 63),Z2367⟩,⟨⟨Z397,Z3525,Z397,Z397⟩,(R u118 Z1136 118),Z1810,(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨Z594,Z3703,Z594,Z594⟩,(R u89 Z1315 89),Z2061,(R u63 Z2789 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z628,Z3776,Z628,Z628⟩,(R u89 Z1368 89),(R u105 Z2101 105)⟩,⟨⟨Z185,(R u64 (R u63 Z3214 63) 64),Z185,Z185⟩,Z772,Z1511,Z2265⟩,⟨⟨Z305,Z3420,Z305,Z305⟩,(R Z986 u81 81),Z1649,(R u63 Z2401 63)⟩,⟨⟨Z499,Z3572,Z499,Z499⟩,Z1195,(R Z1869 u116 116),Z2637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z669 u73 73),Z3852,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1406,(R u105 Z2149 105)⟩,⟨⟨(R u1 Z213 1),(R u64 (R u63 Z3273 63) 64),(R u1 Z213 1),(R u1 Z213 1)⟩,Z816,Z1536,(R u105 Z2307 105)⟩,⟨⟨Z333,Z3447,Z333,Z333⟩,(R Z1041 u116 116),Z1749,Z2462⟩,⟨⟨Z530,Z3641,Z530,Z530⟩,Z1240,Z1924,(R Z2705 u54 54)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3035,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z703,Z3888,Z703,Z703⟩,Z1434,(R u105 Z2198 105)⟩,⟨⟨Z258,Z3320,Z258,Z258⟩,Z899,Z1558,Z2346⟩,⟨⟨Z353,Z3503,Z353,Z353⟩,Z1095,Z1772,(R u49 Z2495 49)⟩,⟨⟨(R Z564 u73 73),Z3672,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1272 89),(R Z2002 u40 40),(R u118 Z2775 118)⟩⟩,⟨⟨⟨Z159,(R Z3130 u57 57),Z159,Z159⟩,(R Z746 u16 16),(R u89 Z1474 89),Z2238⟩,⟨⟨Z285,Z3340,Z285,Z285⟩,Z936,Z1585,Z2371⟩,⟨⟨Z403,Z3531,Z403,Z403⟩,Z1142,Z1818,(R u113 Z2558 113)⟩,⟨⟨Z601,Z3716,Z601,Z601⟩,(R u89 Z1319 89),Z2065,Z2793⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2838 u127 127),Z35,Z35⟩,⟨(R Z644 u9 9),Z3800,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1379 89),Z2117⟩,⟨⟨Z189,(R u64 (R u63 Z3220 63) 64),Z189,Z189⟩,Z776,Z1516,Z2269⟩,⟨⟨Z310,Z3427,Z310,Z310⟩,Z1004,(R Z1656 u128 128),Z2413⟩,⟨⟨Z504,Z3594,Z504,Z504⟩,Z1199,Z1874,Z2642⟩⟩,⟨⟨⟨Z87,Z2991,Z87,Z87⟩,⟨Z677,Z3860,Z677,Z677⟩,Z1412,(R u105 Z2153 105)⟩,⟨⟨(R u65 Z226 65),(R u64 Z3277 64),(R u65 Z226 65),(R u65 Z226 65)⟩,Z820,Z1540,(R u105 Z2315 105)⟩,⟨⟨Z340,Z3454,Z340,Z340⟩,Z1046,Z1753,Z2470⟩,⟨⟨Z543,Z3649,Z543,Z543⟩,Z1244,(R (R Z1947 u40 40) u54 54),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨⟨Z139,Z3076,Z139,Z139⟩,⟨Z708,Z3898,Z708,Z708⟩,Z1438,(R u105 Z2208 105)⟩,⟨⟨Z262,Z3324,Z262,Z262⟩,(R Z908 u17 17),(R u63 Z1562 63),Z2350⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3509,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R (R Z1117 u24 24) u54 54),Z1785,(R u113 Z2511 113)⟩,⟨⟨Z569,Z3680,Z569,Z569⟩,Z1288,Z2024,(R u118 Z2780 118)⟩⟩,⟨⟨⟨Z173,(R (R Z3157 u121 121) u127 127),Z173,Z173⟩,Z752,(R u89 Z1485 89),Z2242⟩,⟨⟨Z291,Z3361,Z291,Z291⟩,Z944,(R Z1605 u127 127),Z2380⟩,⟨⟨Z470,Z3538,Z470,Z470⟩,(R Z1172 u24 24),(R Z1840 u40 40),(R u49 Z2588 49)⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,(R u89 Z1323 89),Z2070,(R u63 Z2801 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u118 Z2869 118),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z652,Z3826,Z652,Z652⟩,(R u89 Z1383 89),(R u41 Z2124 41)⟩,⟨⟨Z193,(R u64 (R u63 Z3265 63) 64),Z193,Z193⟩,Z807,Z1520,(R u41 Z2277 41)⟩,⟨⟨Z318,Z3433,Z318,Z318⟩,(R Z1015 u24 24),Z1723,Z2426⟩,⟨⟨(R Z509 u73 73),Z3614,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1231,Z1887,Z2646⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2999,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z692 u16 16),Z3868,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1426,(R u41 Z2172 41)⟩,⟨⟨(R u65 Z233 65),(R u64 Z3281 64),(R u65 Z233 65),(R u65 Z233 65)⟩,Z824,Z1545,Z2326⟩,⟨⟨Z344,Z3464,Z344,Z344⟩,(R Z1067 u17 17),(R Z1759 u97 97),(R Z2482 u128 128)⟩,⟨⟨Z547,Z3654,Z547,Z547⟩,Z1248,(R u118 Z1956 118),(R u118 Z2763 118)⟩⟩,⟨⟨⟨Z149,(R (R Z3099 u116 116) u128 128),Z149,Z149⟩,⟨Z721,Z3904,Z721,Z721⟩,Z1443,(R u105 Z2212 105)⟩,⟨⟨Z267,Z3328,Z267,Z267⟩,Z923,(R u63 Z1569 63),Z2359⟩,⟨⟨Z389,Z3515,Z389,Z389⟩,(R (R Z1121 u24 24) u54 54),Z1797,(R u49 Z2526 49)⟩,⟨⟨(R Z586 u16 16),Z3688,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1293 25),Z2028,(R u118 Z2784 118)⟩⟩,⟨⟨⟨Z177,(R Z3183 u54 54),Z177,Z177⟩,Z763,(R u89 Z1492 89),Z2255⟩,⟨⟨Z296,Z3393,Z296,Z296⟩,(R Z958 u17 17),Z1633,(R u63 Z2390 63)⟩,⟨⟨Z476,Z3543,Z476,Z476⟩,Z1180,Z1846,(R u113 Z2614 113)⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,(R u25 Z1342 25),Z2075,(R u63 Z2805 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2819,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z622,Z3771,Z622,Z622⟩,(R u25 Z1355 25),(R u41 Z2086 41)⟩,⟨⟨Z182,(R u118 Z3202 118),Z182,Z182⟩,Z769,Z1508,Z2261⟩,⟨⟨Z302,Z3412,Z302,Z302⟩,Z969,Z1640,(R u63 Z2398 63)⟩,⟨⟨Z496,Z3560,Z496,Z496⟩,Z1191,(R Z1865 u116 116),Z2634⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2970 u57 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z664,Z3832,Z664,Z664⟩,Z1402,(R u105 Z2146 105)⟩,⟨⟨(R u1 Z206 1),(R u64 (R u63 Z3270 63) 64),(R u1 Z206 1),(R u1 Z206 1)⟩,Z812,Z1530,(R u41 Z2294 41)⟩,⟨⟨Z330,Z3443,Z330,Z330⟩,(R Z1037 u116 116),Z1730,Z2435⟩,⟨⟨Z519,Z3620,Z519,Z519⟩,Z1236,Z1912,(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3023 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z698,Z3881,Z698,Z698⟩,Z1431,(R u41 Z2186 41)⟩,⟨⟨Z250,Z3317,Z250,Z250⟩,Z896,Z1553,Z2340⟩,⟨⟨Z349,Z3495,Z349,Z349⟩,Z1082,Z1765,(R Z2487 u128 128)⟩,⟨⟨(R Z560 u73 73),Z3668,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u25 Z1257 25),(R Z1999 u40 40),(R u118 Z2772 118)⟩⟩,⟨⟨⟨Z156,Z3105,Z156,Z156⟩,⟨Z737,Z3911,Z737,Z737⟩,(R u25 Z1459 25),Z2232⟩,⟨⟨Z281,Z3335,Z281,Z281⟩,(R Z932 u81 81),Z1581,Z2368⟩,⟨⟨Z398,Z3527,Z398,Z398⟩,(R u118 Z1137 118),Z1811,(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨Z595,Z3704,Z595,Z595⟩,(R u89 Z1316 89),Z2062,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z632,Z3783,Z632,Z632⟩,(R u89 Z1370 89),(R u105 Z2102 105)⟩,⟨⟨Z186,(R u64 (R u63 Z3216 63) 64),Z186,Z186⟩,Z773,Z1512,Z2266⟩,⟨⟨Z307,Z3422,Z307,Z307⟩,(R Z988 u81 81),Z1653,(R u63 Z2402 63)⟩,⟨⟨Z500,Z3575,Z500,Z500⟩,Z1196,(R Z1870 u116 116),Z2638⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2985,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z670 u73 73),Z3854,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1408,(R u105 Z2150 105)⟩,⟨⟨Z218,(R u64 (R u63 Z3274 63) 64),Z218,Z218⟩,Z817,Z1537,(R u105 Z2309 105)⟩,⟨⟨Z334,Z3449,Z334,Z334⟩,Z1042,Z1750,Z2463⟩,⟨⟨Z531,Z3644,Z531,Z531⟩,Z1241,Z1929,(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3051 u121 121) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z704,Z3893,Z704,Z704⟩,Z1435,(R u105 Z2199 105)⟩,⟨⟨Z259,Z3321,Z259,Z259⟩,Z902,Z1559,Z2347⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3505,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1100,Z1775,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z565,Z3675,Z565,Z565⟩,(R u89 Z1273 89),Z2020,(R u118 Z2776 118)⟩⟩,⟨⟨⟨Z160,Z3140,Z160,Z160⟩,(R Z747 u16 16),(R u89 Z1478 89),Z2239⟩,⟨⟨Z286,Z3341,Z286,Z286⟩,Z941,Z1587,Z2374⟩,⟨⟨Z404,Z3533,Z404,Z404⟩,Z1148,Z1826,Z2575⟩,⟨⟨Z608,Z3721,Z608,Z608⟩,(R u89 Z1320 89),Z2066,(R u63 Z2795 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2839 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z646,Z3801,Z646,Z646⟩,(R u89 Z1380 89),(R u41 Z2119 41)⟩,⟨⟨Z190,(R u64 (R u63 Z3221 63) 64),Z190,Z190⟩,Z804,Z1517,Z2271⟩,⟨⟨Z314,Z3428,Z314,Z314⟩,(R Z1010 u24 24),(R Z1657 u128 128),Z2415⟩,⟨⟨(R Z506 u73 73),Z3598,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1200,Z1875,Z2643⟩⟩,⟨⟨⟨Z88,(R Z2994 u121 121),Z88,Z88⟩,⟨Z678,Z3861,Z678,Z678⟩,Z1413,Z2169⟩,⟨⟨(R u65 Z227 65),(R u64 Z3278 64),(R u65 Z227 65),(R u65 Z227 65)⟩,Z821,Z1541,(R u105 Z2319 105)⟩,⟨⟨Z341,Z3455,Z341,Z341⟩,Z1050,Z1754,Z2472⟩,⟨⟨Z544,Z3651,Z544,Z544⟩,Z1245,(R (R Z1948 u40 40) u54 54),(R u113 Z2719 113)⟩⟩,⟨⟨⟨Z141,Z3081,Z141,Z141⟩,⟨Z718,Z3901,Z718,Z718⟩,Z1439,(R u105 Z2209 105)⟩,⟨⟨Z263,Z3325,Z263,Z263⟩,Z920,(R u63 Z1563 63),Z2352⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3510,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R Z1118 u24 24) u54 54),(R Z1789 u33 33),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z573,Z3682,Z573,Z573⟩,(R u25 Z1289 25),Z2025,(R u118 Z2781 118)⟩⟩,⟨⟨⟨Z174,Z3158,Z174,Z174⟩,Z758,(R u89 Z1486 89),Z2243⟩,⟨⟨Z293,Z3363,Z293,Z293⟩,Z953,Z1606,Z2382⟩,⟨⟨Z471,Z3539,Z471,Z471⟩,(R Z1173 u24 24),(R Z1841 u40 40),(R u49 Z2591 49)⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,(R u89 Z1324 89),Z2071,(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨⟨Z61,(R u118 Z2870 118),Z61,Z61⟩,⟨Z654,Z3827,Z654,Z654⟩,Z1392,(R u41 Z2126 41)⟩,⟨⟨Z194,(R u64 (R u63 Z3266 63) 64),Z194,Z194⟩,Z808,Z1522,(R u41 Z2281 41)⟩,⟨⟨Z319,Z3434,Z319,Z319⟩,Z1023,Z1724,(R Z2429 u127 127)⟩,⟨⟨(R Z510 u73 73),Z3615,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1232,(R Z1897 u33 33),Z2647⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3005 63),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z693 u16 16),Z3874,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1427,(R u41 Z2174 41)⟩,⟨⟨(R u65 Z237 65),(R u64 Z3282 64),(R u65 Z237 65),(R u65 Z237 65)⟩,Z825,Z1546,Z2329⟩,⟨⟨Z345,Z3467,Z345,Z345⟩,(R Z1068 u17 17),(R Z1760 u97 97),Z2483⟩,⟨⟨Z548,Z3656,Z548,Z548⟩,Z1250,(R u118 Z1966 118),(R u118 Z2764 118)⟩⟩,⟨⟨⟨Z151,(R (R Z3100 u116 116) u128 128),Z151,Z151⟩,⟨Z722,Z3907,Z722,Z722⟩,Z1444,Z2221⟩,⟨⟨Z272,Z3330,Z272,Z272⟩,Z924,Z1570,Z2364⟩,⟨⟨Z392,Z3521,Z392,Z392⟩,(R u118 Z1125 118),Z1798,(R u49 Z2531 49)⟩,⟨⟨(R Z587 u16 16),Z3697,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1294 25),Z2029,(R u118 Z2785 118)⟩⟩,⟨⟨⟨Z178,(R u118 Z3189 118),Z178,Z178⟩,Z765,Z1497,Z2256⟩,⟨⟨Z297,Z3394,Z297,Z297⟩,(R Z960 u17 17),Z1634,Z2391⟩,⟨⟨Z477,Z3553,Z477,Z477⟩,Z1181,Z1848,(R u113 Z2615 113)⟩,⟨⟨Z617,Z3764,Z617,Z617⟩,(R u25 Z1343 25),Z2076,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2820,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z626,Z3773,Z626,Z626⟩,(R u25 Z1357 25),(R u41 Z2090 41)⟩,⟨⟨Z183,(R u118 Z3204 118),Z183,Z183⟩,Z770,Z1509,Z2262⟩,⟨⟨Z303,Z3417,Z303,Z303⟩,Z971,Z1644,(R u63 Z2399 63)⟩,⟨⟨Z497,Z3561,Z497,Z497⟩,Z1192,(R Z1867 u116 116),Z2635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2971 u57 57),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z665 u73 73),Z3842,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1403,(R u105 Z2147 105)⟩,⟨⟨(R u1 Z211 1),(R u64 (R u63 Z3271 63) 64),(R u1 Z211 1),(R u1 Z211 1)⟩,Z813,Z1534,(R u41 Z2295 41)⟩,⟨⟨Z331,Z3445,Z331,Z331⟩,(R Z1038 u116 116),Z1731,(R u64 Z2447 64)⟩,⟨⟨Z520,Z3632,Z520,Z520⟩,Z1237,(R Z1920 u97 97),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3033,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z699,Z3884,Z699,Z699⟩,Z1432,Z2195⟩,⟨⟨Z251,Z3318,Z251,Z251⟩,Z897,Z1555,Z2343⟩,⟨⟨Z350,Z3496,Z350,Z350⟩,(R Z1091 u81 81),Z1770,(R u49 Z2490 49)⟩,⟨⟨(R Z561 u73 73),Z3670,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u25 Z1261 25),(R Z2000 u40 40),(R u118 Z2773 118)⟩⟩,⟨⟨⟨Z157,(R u63 Z3120 63),Z157,Z157⟩,⟨Z740,Z3914,Z740,Z740⟩,(R u25 Z1464 25),Z2233⟩,⟨⟨Z282,Z3337,Z282,Z282⟩,(R Z933 u81 81),Z1582,Z2369⟩,⟨⟨Z400,Z3528,Z400,Z400⟩,(R u118 Z1139 118),(R Z1815 u97 97),(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z599,Z3706,Z599,Z599⟩,(R u89 Z1317 89),Z2063,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2834 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z633,Z3794,Z633,Z633⟩,(R u89 Z1371 89),(R u105 Z2106 105)⟩,⟨⟨Z187,(R u64 (R u63 Z3217 63) 64),Z187,Z187⟩,Z774,Z1514,Z2267⟩,⟨⟨Z308,Z3424,Z308,Z308⟩,Z989,(R Z1654 u128 128),Z2410⟩,⟨⟨Z501,Z3577,Z501,Z501⟩,Z1197,Z1871,Z2640⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2986,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z671,Z3855,Z671,Z671⟩,Z1410,(R u105 Z2151 105)⟩,⟨⟨(R u65 Z221 65),(R u64 Z3275 64),(R u65 Z221 65),(R u65 Z221 65)⟩,Z818,Z1538,(R u105 Z2313 105)⟩,⟨⟨Z335,Z3451,Z335,Z335⟩,Z1044,Z1751,Z2466⟩,⟨⟨(R Z536 u9 9),Z3645,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1242,(R (R Z1945 u40 40) u54 54),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3052,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z705,Z3896,Z705,Z705⟩,Z1436,(R u105 Z2200 105)⟩,⟨⟨Z260,Z3322,Z260,Z260⟩,Z903,(R u63 Z1560 63),Z2348⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3506,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1103,Z1783,(R u113 Z2506 113)⟩,⟨⟨Z567,Z3677,Z567,Z567⟩,(R u89 Z1277 89),Z2022,(R u118 Z2777 118)⟩⟩,⟨⟨⟨Z161,Z3141,Z161,Z161⟩,(R Z748 u16 16),(R u89 Z1479 89),Z2240⟩,⟨⟨Z287,Z3343,Z287,Z287⟩,Z942,Z1593,Z2375⟩,⟨⟨Z405,Z3534,Z405,Z405⟩,Z1166,Z1832,(R u49 Z2578 49)⟩,⟨⟨Z609,Z3730,Z609,Z609⟩,(R u89 Z1321 89),Z2067,(R u63 Z2796 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z647,Z3803,Z647,Z647⟩,(R u89 Z1381 89),(R u41 Z2121 41)⟩,⟨⟨Z191,(R u63 Z3228 63),Z191,Z191⟩,Z805,Z1518,Z2273⟩,⟨⟨Z315,Z3430,Z315,Z315⟩,(R Z1012 u24 24),(R Z1658 u128 128),Z2417⟩,⟨⟨(R Z507 u73 73),Z3601,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1228,Z1880,Z2644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2996 u121 121),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z681,Z3866,Z681,Z681⟩,Z1414,Z2170⟩,⟨⟨(R u65 Z231 65),(R u64 Z3279 64),(R u65 Z231 65),(R u65 Z231 65)⟩,Z822,Z1542,(R u105 Z2320 105)⟩,⟨⟨Z342,Z3460,Z342,Z342⟩,Z1056,Z1755,Z2476⟩,⟨⟨Z545,Z3652,Z545,Z545⟩,Z1246,(R Z1949 u54 54),(R u113 Z2726 113)⟩⟩,⟨⟨⟨Z146,Z3082,Z146,Z146⟩,⟨Z719,Z3902,Z719,Z719⟩,Z1440,(R u105 Z2210 105)⟩,⟨⟨Z264,Z3326,Z264,Z264⟩,Z921,Z1567,Z2357⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3512,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R Z1119 u24 24) u54 54),(R Z1791 u33 33),Z2522⟩,⟨⟨Z575,Z3684,Z575,Z575⟩,(R u25 Z1290 25),Z2026,(R u118 Z2782 118)⟩⟩,⟨⟨⟨Z175,(R u64 Z3174 64),Z175,Z175⟩,Z760,(R u89 Z1490 89),Z2244⟩,⟨⟨Z294,Z3372,Z294,Z294⟩,Z955,(R u64 Z1619 64),(R u63 Z2385 63)⟩,⟨⟨Z472,Z3540,Z472,Z472⟩,Z1175,(R Z1843 u40 40),(R u113 Z2612 113)⟩,⟨⟨Z614,Z3759,Z614,Z614⟩,Z1340,Z2073,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u118 Z2882 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z658,Z3828,Z658,Z658⟩,Z1394,Z2143⟩,⟨⟨(R u1 Z195 1),(R u64 (R u63 Z3267 63) 64),(R u1 Z195 1),(R u1 Z195 1)⟩,Z809,Z1523,(R u41 Z2283 41)⟩,⟨⟨Z320,Z3436,Z320,Z320⟩,Z1027,Z1725,(R Z2432 u127 127)⟩,⟨⟨Z512,Z3616,Z512,Z512⟩,Z1233,Z1899,Z2648⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3006 63),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z695 u16 16),Z3875,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1428,(R u41 Z2181 41)⟩,⟨⟨(R u65 Z238 65),(R u64 Z3283 64),(R u65 Z238 65),(R u65 Z238 65)⟩,Z883,Z1547,Z2331⟩,⟨⟨Z346,Z3488,Z346,Z346⟩,Z1070,(R Z1761 u97 97),(R Z2484 u128 128)⟩,⟨⟨Z555,Z3660,Z555,Z555⟩,Z1251,Z1972,(R u118 Z2768 118)⟩⟩,⟨⟨⟨Z152,(R Z3102 u116 116),Z152,Z152⟩,⟨Z723,Z3908,Z723,Z723⟩,Z1447,Z2223⟩,⟨⟨Z275,Z3331,Z275,Z275⟩,Z925,(R u63 Z1571 63),Z2365⟩,⟨⟨Z395,Z3522,Z395,Z395⟩,(R u118 Z1128 118),Z1799,(R u49 Z2532 49)⟩,⟨⟨(R Z590 u16 16),Z3699,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1296 25),Z2058,(R u118 Z2786 118)⟩⟩,⟨⟨⟨Z179,(R u118 Z3192 118),Z179,Z179⟩,Z766,Z1500,Z2257⟩,⟨⟨Z298,Z3395,Z298,Z298⟩,(R Z962 u17 17),Z1635,(R u63 Z2392 63)⟩,⟨⟨Z479,Z3555,Z479,Z479⟩,Z1182,Z1849,(R u113 Z2616 113)⟩,⟨⟨Z618,Z3765,Z618,Z618⟩,(R u25 Z1344 25),Z2078,(R u63 Z2807 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2823,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z627,Z3774,Z627,Z627⟩,Z1366,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z184,(R Z3207 u128 128),Z184,Z184⟩,Z771,Z1510,Z2263⟩,⟨⟨Z304,Z3418,Z304,Z304⟩,Z981,Z1646,Z2400⟩,⟨⟨Z498,Z3566,Z498,Z498⟩,Z1193,(R Z1868 u116 116),Z2636⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2983,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z666 u73 73),Z3847,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1405,(R u105 Z2148 105)⟩,⟨⟨(R u1 Z212 1),(R u64 (R u63 Z3272 63) 64),(R u1 Z212 1),(R u1 Z212 1)⟩,Z815,Z1535,(R u105 Z2303 105)⟩,⟨⟨Z332,Z3446,Z332,Z332⟩,(R Z1040 u116 116),(R Z1736 u33 33),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z529,Z3639,Z529,Z529⟩,Z1238,(R Z1922 u97 97),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3034,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z702,Z3885,Z702,Z702⟩,Z1433,(R u105 Z2197 105)⟩,⟨⟨Z255,Z3319,Z255,Z255⟩,Z898,(R u63 Z1557 63),Z2344⟩,⟨⟨Z352,Z3500,Z352,Z352⟩,(R Z1093 u81 81),Z1771,(R u49 Z2491 49)⟩,⟨⟨(R Z562 u73 73),Z3671,(R Z562 u73 73),(R Z562 u73 73)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z2001 u40 40),(R u118 Z2774 118)⟩⟩,⟨⟨⟨Z158,(R u63 Z3121 63),Z158,Z158⟩,⟨(R Z745 u16 16),Z3915,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1471,Z2236⟩,⟨⟨Z284,Z3339,Z284,Z284⟩,(R Z934 u81 81),Z1584,Z2370⟩,⟨⟨Z401,Z3530,Z401,Z401⟩,(R u118 Z1140 118),(R Z1817 u97 97),(R u113 Z2557 113)⟩,⟨⟨Z600,Z3712,Z600,Z600⟩,(R u89 Z1318 89),Z2064,(R u63 Z2792 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z2837 u127 127),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z643 u9 9),Z3797,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1378 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z188,(R u64 (R u63 Z3219 63) 64),Z188,Z188⟩,Z775,Z1515,Z2268⟩,⟨⟨Z309,Z3425,Z309,Z309⟩,Z993,(R Z1655 u128 128),Z2412⟩,⟨⟨Z503,Z3591,Z503,Z503⟩,Z1198,Z1873,Z2641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2988,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z676,Z3856,Z676,Z676⟩,Z1411,(R u105 Z2152 105)⟩,⟨⟨(R u65 Z225 65),(R u64 Z3276 64),(R u65 Z225 65),(R u65 Z225 65)⟩,Z819,Z1539,(R u105 Z2314 105)⟩,⟨⟨Z336,Z3452,Z336,Z336⟩,Z1045,Z1752,Z2468⟩,⟨⟨(R Z538 u9 9),Z3647,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1243,(R Z1946 u40 40),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3060,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z707,Z3897,Z707,Z707⟩,Z1437,(R u105 Z2207 105)⟩,⟨⟨Z261,Z3323,Z261,Z261⟩,(R Z907 u17 17),Z1561,Z2349⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3508,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1116 u24 24),Z1784,(R u113 Z2507 113)⟩,⟨⟨Z568,Z3679,Z568,Z568⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2023,(R u118 Z2778 118)⟩⟩,⟨⟨⟨Z172,(R (R Z3152 u121 121) u127 127),Z172,Z172⟩,(R Z749 u16 16),(R u89 Z1484 89),Z2241⟩,⟨⟨Z288,Z3345,Z288,Z288⟩,Z943,Z1596,Z2377⟩,⟨⟨Z459,Z3536,Z459,Z459⟩,(R Z1169 u24 24),(R Z1839 u40 40),(R u49 Z2579 49)⟩,⟨⟨Z611,Z3745,Z611,Z611⟩,(R u89 Z1322 89),Z2069,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z2863 u24 24) u40 40) u54 54),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z648,Z3823,Z648,Z648⟩,(R u89 Z1382 89),(R u41 Z2122 41)⟩,⟨⟨Z192,(R u63 Z3237 63),Z192,Z192⟩,Z806,Z1519,Z2276⟩,⟨⟨Z317,Z3432,Z317,Z317⟩,(R Z1014 u24 24),Z1712,Z2423⟩,⟨⟨(R Z508 u73 73),Z3613,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1229,Z1881,Z2645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2997 u121 121),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z690,Z3867,Z690,Z690⟩,Z1425,(R u41 Z2171 41)⟩,⟨⟨(R u65 Z232 65),(R u64 Z3280 64),(R u65 Z232 65),(R u65 Z232 65)⟩,Z823,Z1543,(R u105 Z2321 105)⟩,⟨⟨Z343,Z3463,Z343,Z343⟩,Z1058,Z1756,Z2479⟩,⟨⟨Z546,Z3653,Z546,Z546⟩,Z1247,(R (R Z1950 u40 40) u54 54),(R u118 Z2762 118)⟩⟩,⟨⟨⟨Z148,Z3094,Z148,Z148⟩,⟨Z720,Z3903,Z720,Z720⟩,Z1441,(R u105 Z2211 105)⟩,⟨⟨Z266,Z3327,Z266,Z266⟩,Z922,(R u63 Z1568 63),Z2358⟩,⟨⟨Z387,Z3514,Z387,Z387⟩,(R Z1120 u54 54),Z1796,(R u49 Z2525 49)⟩,⟨⟨Z581,Z3686,Z581,Z581⟩,(R u25 Z1291 25),Z2027,(R u118 Z2783 118)⟩⟩,⟨⟨⟨Z176,Z3177,Z176,Z176⟩,Z761,(R u89 Z1491 89),Z2254⟩,⟨⟨Z295,Z3392,Z295,Z295⟩,Z956,(R (R Z1627 u16 16) u24 24),Z2389⟩,⟨⟨Z474,Z3542,Z474,Z474⟩,Z1177,(R Z1844 u40 40),(R u113 Z2613 113)⟩,⟨⟨Z615,Z3761,Z615,Z615⟩,Z1341,Z2074,(R u63 Z2804 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z2891 u116 116) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z659,Z3830,Z659,Z659⟩,Z1399,(R u105 Z2144 105)⟩,⟨⟨(R u1 Z200 1),(R u64 (R u63 Z3268 63) 64),(R u1 Z200 1),(R u1 Z200 1)⟩,Z810,Z1528,(R u41 Z2287 41)⟩,⟨⟨Z328,Z3439,Z328,Z328⟩,Z1029,Z1727,(R Z2433 u127 127)⟩,⟨⟨Z517,Z3617,Z517,Z517⟩,Z1234,Z1901,Z2650⟩⟩,⟨⟨⟨Z113,(R u63 Z3018 63),Z113,Z113⟩,⟨Z696,Z3877,Z696,Z696⟩,Z1429,(R u41 Z2183 41)⟩,⟨⟨Z247,(R u64 Z3284 64),Z247,Z247⟩,Z894,Z1549,Z2337⟩,⟨⟨Z347,Z3491,Z347,Z347⟩,Z1071,(R Z1762 u97 97),(R Z2485 u128 128)⟩,⟨⟨Z557,Z3665,Z557,Z557⟩,Z1253,Z1977,(R u118 Z2769 118)⟩⟩,⟨⟨⟨Z153,(R (R Z3103 u116 116) u128 128),Z153,Z153⟩,⟨Z724,Z3909,Z724,Z724⟩,(R u25 Z1452 25),Z2230⟩,⟨⟨Z276,Z3332,Z276,Z276⟩,Z929,(R u63 Z1572 63),Z2366⟩,⟨⟨Z396,Z3524,Z396,Z396⟩,(R u118 Z1130 118),Z1808,(R Z2548 u54 54)⟩,⟨⟨(R Z591 u16 16),Z3701,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1314,Z2060,Z2787⟩⟩,⟨⟨⟨Z180,(R u118 Z3193 118),Z180,Z180⟩,Z767,Z1502,Z2259⟩,⟨⟨Z299,Z3397,Z299,Z299⟩,Z967,Z1637,(R u63 Z2396 63)⟩,⟨⟨(R Z483 u9 9),Z3557,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1184,Z1853,(R u113 Z2617 113)⟩,⟨⟨Z620,Z3767,Z620,Z620⟩,(R u25 Z1352 25),Z2079,Z2816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p652023 ok652023)
