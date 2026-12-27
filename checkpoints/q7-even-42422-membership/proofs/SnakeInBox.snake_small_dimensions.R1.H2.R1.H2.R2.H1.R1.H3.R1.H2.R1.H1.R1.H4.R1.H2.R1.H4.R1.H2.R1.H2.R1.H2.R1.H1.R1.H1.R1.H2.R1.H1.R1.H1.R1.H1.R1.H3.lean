import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547845) (lf 57349) (lf 57349)) (node (lf 87421443301511) (lf 3391749) (lf 87421443301511) (lf 87421443301511)) (node (lf 131404458746027) (lf 1179664) (lf 131404458746027) (lf 131404458746027)) (lf 40136939708425)) (node (node (lf 40133852274697) (lf 68727060930637) (lf 40133852274697) (lf 40133852274697)) (node (lf 51131384569869) (lf 3522847) (lf 51131384569869) (lf 51131384569869)) (lf 3825655831) (lf 52232104534031)) (node (node (lf 42333143932933) (lf 8389566517) (lf 42333143932933) (lf 42333143932933)) (node (lf 125906229469349) (lf 3522881) (lf 125906229469349) (lf 125906229469349)) (lf 16845856939) (lf 14967038151)) (node (node (lf 7600770206283894702214) (lf 14020088513050138345532) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 58827026554891) (lf 3162467) (lf 58827026554891) (lf 58827026554891)) (lf 1441187619047702584) (lf 69825498701915))) (node (node (node (lf 4630814725) (lf 16577781959) (lf 4630814725) (lf 4630814725)) (node (lf 1261021641035644936) (lf 3391755) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 97318524493969) (lf 58829174317131)) (node (node (lf 110512261111941) (lf 62129856897071) (lf 110512261111941) (lf 110512261111941)) (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (lf 16577388711) (lf 131405532717199)) (node (node (lf 112710479126669) (lf 7986667575) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628003266567) (lf 3539273) (lf 56628003266567) (lf 56628003266567)) (lf 68723570810925) (lf 977398781112287384)) (node (node (lf 97316510998665) (lf 69826975227967) (lf 97316510998665) (lf 97316510998665)) (node (lf 1417261) (lf 3260783) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 105785658228184424664186910))) (node (node (node (lf 2617319431) (lf 925737) (lf 2617319431) (lf 2617319431)) (node (lf 972878684850667656) (lf 3178773) (lf 972878684850667656) (lf 972878684850667656)) (lf 8855301943827497320616) (lf 128656686547147)) (node (node (lf 1812062219) (lf 132507192090799) (lf 1812062219) (lf 1812062219)) (node (lf 87421577519247) (lf 3522863) (lf 87421577519247) (lf 87421577519247)) (lf 35737953443865) (lf 1753300)) (node (node (lf 17043571204103) (lf 206716105818168) (lf 17043571204103) (lf 17043571204103)) (node (lf 1384489) (lf 3539279) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 68725718605901)) (node (node (lf 46732801187861) (lf 9445881521099734106302) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292621) (lf 3277175) (lf 97318390292621) (lf 97318390292621)) (lf 117111747289221) (lf 1843297))) (node (node (node (lf 11208417415) (lf 16846282987) (lf 11208417415) (lf 11208417415)) (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (lf 4094074901) (lf 12249124504285601153036)) (node (node (lf 13624500363) (lf 8855513644349823500462) (lf 13624500363) (lf 13624500363)) (node (lf 29140078370853) (lf 3391803) (lf 29140078370853) (lf 29140078370853)) (lf 1531963) (lf 16443416773)) (node (node (lf 96216999387275) (lf 138555311341754) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318121808009) (lf 3359067) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117023) (lf 139103322218709)) (node (node (lf 954862087250813060) (lf 1157564759124345024) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 61026049777679) (lf 3309947) (lf 61026049777679) (lf 61026049777679)) (lf 12027736546106405347334) (lf 876645)))) (node (node (node (node (lf 1106053) (lf 1892455) (lf 1106053) (lf 1106053)) (node (lf 118209782161559) (lf 3457285) (lf 118209782161559) (lf 118209782161559)) (node (lf 131403384938639) (lf 1376296) (lf 131403384938639) (lf 131403384938639)) (lf 119310502125765)) (node (node (lf 79791760605869319544422404) (lf 68726792429613) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10478164998020038606860) (lf 3309861) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 3691307031) (lf 61029271330831)) (node (node (lf 81000834017446539126980612) (lf 139104664461525) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 3260741) (lf 125905692565637) (lf 125905692565637)) (lf 35738222026781) (lf 14430036119)) (node (node (lf 7600842271574514024582) (lf 1153060609606975708) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10994736881380318601226) (lf 3309923) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 175926223011896) (lf 53332690001951))) (node (node (node (lf 11074084997) (lf 7584145481) (lf 11074084997) (lf 11074084997)) (node (lf 84122774184073) (lf 3244301) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849681) (lf 58829040082955)) (node (node (lf 110512261243017) (lf 69826438324303) (lf 110512261243017) (lf 110512261243017)) (node (lf 34636696870927) (lf 3326251) (lf 34636696870927) (lf 34636696870927)) (lf 35737953558569) (lf 131406606491791)) (node (node (lf 112711552835717) (lf 140204310323415) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617059377319) (lf 3342667) (lf 100617059377319) (lf 100617059377319)) (lf 95509714816837451367415836) (lf 6241869851)) (node (node (lf 96766755192972) (lf 14093884496544902529086) (lf 96766755192972) (lf 96766755192972)) (node (lf 59927477723179) (lf 3408241) (lf 59927477723179) (lf 59927477723179)) (lf 55531042021381) (lf 123710025162911))) (node (node (node (lf 4764852231) (lf 1925227) (lf 4764852231) (lf 4764852231)) (node (lf 32437673631771) (lf 3326229) (lf 32437673631771) (lf 32437673631771)) (lf 483381) (lf 51132458688581)) (node (node (lf 5033385995) (lf 140203907735759) (lf 5033385995) (lf 5033385995)) (node (lf 122606218076303) (lf 3277107) (lf 122606218076303) (lf 122606218076303)) (lf 106115288719529) (lf 6241820693)) (node (node (lf 43432789811215) (lf 69827377979451) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541159) (lf 3277139) (lf 3825541159) (lf 3825541159)) (lf 69823216672799) (lf 68725987057749)) (node (node (lf 10182981059645553156100) (lf 9408965512754617893054) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 96768634470564) (lf 3408249) (lf 96768634470564) (lf 96768634470564)) (lf 1026937276696404100) (lf 193520556818524))) (node (node (node (lf 1122313) (lf 16846250155) (lf 1122313) (lf 1122313)) (node (lf 102265051635850) (lf 3326235) (lf 102265051635850) (lf 102265051635850)) (lf 7852171285) (lf 112713566560397)) (node (node (lf 24740152582155) (lf 1974385) (lf 24740152582155) (lf 24740152582155)) (node (lf 29140078338053) (lf 3178813) (lf 29140078338053) (lf 29140078338053)) (lf 8254890043) (lf 1761367)) (node (node (lf 113809185431687) (lf 68727732084829) (lf 113809185431687) (lf 113809185431687)) (node (lf 828759099802173604) (lf 3277149) (lf 828759099802173604) (lf 828759099802173604)) (lf 105015642808479) (lf 139103322218653)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 11142328842320922066958) (lf 3416479) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 127007486189767) (lf 1925349)))) (node (node (node (node (lf 1089541) (lf 843815) (lf 1089541) (lf 1089541)) (node (lf 963857191877664902) (lf 3383707) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8781505959783715651726) (lf 1638472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 118760746303684)) (node (node (lf 92919001325703) (lf 110016382146554406048989228) (lf 92919001325703) (lf 92919001325703)) (node (lf 121506572230805) (lf 3227943) (lf 121506572230805) (lf 121506572230805)) (lf 12819308727) (lf 12322920488879339945998)) (node (node (lf 112709673787531) (lf 138554908639444) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682362613892) (lf 3227975) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 68723570860061) (lf 123709622509721)) (node (node (lf 1224988445433233416) (lf 2089087) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102815948431499) (lf 3359083) (lf 102815948431499) (lf 102815948431499)) (lf 106115624272048) (lf 69825364451407))) (node (node (node (lf 13221601413) (lf 6912811049) (lf 13221601413) (lf 13221601413)) (node (lf 119307280507017) (lf 3293455) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766673) (lf 12175256455500821782538)) (node (node (lf 7379454317793297612932) (lf 69826438291503) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52231030431767) (lf 3457325) (lf 52231030431767) (lf 52231030431767)) (lf 3825655849) (lf 1071978770998050958)) (node (node (lf 7527046280383705464964) (lf 139654554501334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875314855) (lf 3457357) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956091) (lf 8255135819)) (node (node (lf 15944596496389) (lf 141304358985975) (lf 15944596496389) (lf 15944596496389)) (node (lf 59927477723149) (lf 3506545) (lf 59927477723149) (lf 59927477723149)) (lf 11953940565911115702276) (lf 140202699579599))) (node (node (node (lf 79187223900077411688054791) (lf 7315742763) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32437673615371) (lf 3293463) (lf 32437673615371) (lf 32437673615371)) (lf 1532085) (lf 51132458688525)) (node (node (lf 10403029131) (lf 140203773485231) (lf 10403029131) (lf 10403029131)) (node (lf 122608365592727) (lf 3424565) (lf 122608365592727) (lf 122608365592727)) (lf 106115288703129) (lf 12544308438262509764628)) (node (node (lf 43433863536651) (lf 13946306041455445753914) (lf 43433863536651) (lf 43433863536651)) (node (lf 10920724715757726105608) (lf 3424597) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691405487) (lf 68725987057693)) (node (node (lf 117108257235077) (lf 141304358904033) (lf 117108257235077) (lf 117108257235077)) (node (lf 96768634421388) (lf 3506553) (lf 96768634421388) (lf 96768634421388)) (lf 56630151028807) (lf 141302345490649))) (node (node (node (lf 22541666164743) (lf 62129722712141) (lf 22541666164743) (lf 22541666164743)) (node (lf 33537051025429) (lf 3473693) (lf 33537051025429) (lf 33537051025429)) (lf 16443187381) (lf 990904631520952460)) (node (node (lf 42334217674763) (lf 17181843694) (lf 42334217674763) (lf 42334217674763)) (node (lf 10773348927599370633253) (lf 3277119) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 3959775259) (lf 7986667591)) (node (node (lf 96217938911371) (lf 68727731888189) (lf 96217938911371) (lf 96217938911371)) (node (lf 828759099802157192) (lf 3318163) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371810785588751548590) (lf 139103053652125)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524510351) (lf 3539325) (lf 97318524510351) (lf 97318524510351)) (lf 127007083520135) (lf 893029)))) (node (node (node (node (lf 4630585349) (lf 6912794663) (lf 4630585349) (lf 4630585349)) (node (lf 13745439023113) (lf 3178761) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783085) (lf 1966192) (lf 106114751783085) (lf 106114751783085)) (lf 118760746303624)) (node (node (lf 92918464454789) (lf 62129856929871) (lf 92918464454789) (lf 92918464454789)) (node (lf 990878240020267148) (lf 3408169) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819292327) (lf 131405532717255)) (node (node (lf 86321394720901) (lf 2023543) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841275035655) (lf 3375433) (lf 25841275035655) (lf 25841275035655)) (lf 35738221912093) (lf 119311307448473)) (node (node (lf 149534722326536) (lf 69827243663455) (lf 149534722326536) (lf 149534722326536)) (node (lf 129205167055019) (lf 3178861) (lf 129205167055019) (lf 129205167055019)) (lf 1153027620231119024) (lf 52232641437727))) (node (node (node (lf 7231862348606289805445) (lf 827465) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 119309428007061) (lf 3440913) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607913) (lf 129206509478091)) (node (node (lf 1006739467) (lf 110620845065368920025317422) (lf 1006739467) (lf 1006739467)) (node (lf 10551960982613777399830) (lf 3408175) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4362543157) (lf 745557)) (node (node (lf 1171471) (lf 974965) (lf 1171471) (lf 1171471)) (node (lf 819750800968704134) (lf 3408207) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356146207) (lf 1810525)) (node (node (lf 46730922074117) (lf 141304358887647) (lf 46730922074117) (lf 46730922074117)) (node (lf 11068532865973856059404) (lf 3309941) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 125908377215173) (lf 1144037465621446862))) (node (node (node (lf 13355786375) (lf 8255266891) (lf 13355786375) (lf 13355786375)) (node (lf 10404369013426501156891) (lf 3424537) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094107701) (lf 59928551661581)) (node (node (lf 11476787339) (lf 131407143362735) (lf 11476787339) (lf 11476787339)) (node (lf 999903581552459918) (lf 3424567) (lf 999903581552459918) (lf 999903581552459918)) (lf 864792845495992472) (lf 14564368533)) (node (node (lf 43433863667727) (lf 140204713140411) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716705222823) (lf 3359063) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 68725718491165)) (node (node (lf 117110136348821) (lf 141304224686273) (lf 117110136348821) (lf 117110136348821)) (node (lf 34637770743823) (lf 3195259) (lf 34637770743823) (lf 34637770743823)) (lf 56630687948871) (lf 140752589668572))) (node (node (node (lf 40133315338245) (lf 59930564993069) (lf 40133315338245) (lf 40133315338245)) (node (lf 51131384569883) (lf 3408159) (lf 51131384569883) (lf 51131384569883)) (lf 1098979476296204436) (lf 1695823)) (node (node (lf 24740957921293) (lf 17181843632) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517413531813) (lf 3408193) (lf 99517413531813) (lf 99517413531813)) (lf 12819325099) (lf 14967054551)) (node (node (lf 113810124955783) (lf 68726792364093) (lf 113810124955783) (lf 113810124955783)) (node (lf 58827026571307) (lf 3473761) (lf 58827026571307) (lf 58827026571307)) (lf 9371806279240076607646) (lf 1135030266232406172)) (node (node (lf 10256632915856673923078) (lf 3293443) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015105904807) (lf 3441023) (lf 105015105904807) (lf 105015105904807)) (lf 1035945575462789254) (lf 7852630117))))) (node (node (node (node (node (lf 90117) (lf 16443547813) (lf 90117) (lf 90117)) (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (node (lf 131403384971407) (lf 1245208) (lf 131403384971407) (lf 131403384971407)) (lf 4899528713)) (node (node (lf 40134926016521) (lf 68727060930605) (lf 40134926016521) (lf 40134926016521)) (node (lf 10478020865789331144716) (lf 3178789) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4228309031) (lf 61028197556239)) (node (node (lf 42334217674757) (lf 7852564565) (lf 42334217674757) (lf 42334217674757)) (node (lf 125905424130181) (lf 3547567) (lf 125905424130181) (lf 125905424130181)) (lf 16845856923) (lf 16577716439)) (node (node (lf 7600842263877932630150) (lf 14020088509751603462204) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 10994520702001000833034) (lf 3195235) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1441187619047702584) (lf 53332690034719))) (node (node (node (lf 78582687194285503361908741) (lf 15503777959) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1261038683667218452) (lf 3490059) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 132503030849705) (lf 43435877294091)) (node (node (lf 92919001391241) (lf 69826572574799) (lf 92919001391241) (lf 92919001391241)) (node (lf 17044242358287) (lf 3244331) (lf 17044242358287) (lf 17044242358287)) (lf 16577388695) (lf 131406606491847)) (node (node (lf 112711552868493) (lf 69826975162455) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540137479) (lf 3244363) (lf 56628540137479) (lf 56628540137479)) (lf 68723570810909) (lf 6376104027)) (node (node (lf 792713258540826760) (lf 69826975096895) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 24741897609229) (lf 3285391) (lf 24741897609229) (lf 24741897609229)) (lf 42336097181701) (lf 105785658223678075989245982))) (node (node (node (lf 4764803079) (lf 7583899689) (lf 4764803079) (lf 4764803079)) (node (lf 972878684850651272) (lf 3195157) (lf 972878684850651272) (lf 972878684850651272)) (lf 8855234388183685070992) (lf 128656552321162)) (node (node (lf 2885804043) (lf 140203907735783) (lf 2885804043) (lf 2885804043)) (node (lf 105014032031895) (lf 3162419) (lf 105014032031895) (lf 105014032031895)) (lf 4362543145) (lf 1744981)) (node (node (lf 25839664226311) (lf 2056315) (lf 25839664226311) (lf 25839664226311)) (node (lf 31338833174565) (lf 3162451) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705567) (lf 51133398229021)) (node (node (lf 46732801122309) (lf 9445881521099733975230) (lf 46732801122309) (lf 46732801122309)) (node (lf 95119232770189) (lf 3309943) (lf 95119232770189) (lf 95119232770189)) (lf 125907840311429) (lf 193520556818524))) (node (node (node (lf 13355901063) (lf 16040943819) (lf 13355901063) (lf 13355901063)) (node (lf 102814874558603) (lf 3244315) (lf 102814874558603) (lf 102814874558603)) (lf 7852236853) (lf 100344827939107644646129676)) (node (node (lf 7453250302387237781643) (lf 9372026984762365821102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741763391493) (lf 3473723) (lf 24741763391493) (lf 24741763391493)) (lf 4228358203) (lf 14295802005)) (node (node (lf 113809185431691) (lf 139654822969530) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716168319113) (lf 3391835) (lf 101716168319113) (lf 101716168319113)) (lf 105015911243935) (lf 123709890928797)) (node (node (lf 954862087519248516) (lf 1157564759124213952) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 61027123585039) (lf 3342715) (lf 61027123585039) (lf 61027123585039)) (lf 12027736550504451858438) (lf 876647)))) (node (node (node (node (lf 1138821) (lf 909415) (lf 1138821) (lf 1138821)) (node (lf 100615985488007) (lf 3482023) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010555477762724118670) (lf 1409068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 110514274869385)) (node (node (lf 84122371432583) (lf 59930162339885) (lf 84122371432583) (lf 84122371432583)) (node (lf 85837127663780156267462668) (lf 3326245) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7986405415) (lf 12322920488879339946054)) (node (node (lf 81000834017453136196747268) (lf 139104664461493) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 810742502202318980) (lf 3293509) (lf 810742502202318980) (lf 810742502202318980)) (lf 68723839311931) (lf 16577650839)) (node (node (lf 1187857) (lf 140754468946140) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 3342691) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 69825498701903))) (node (node (node (lf 13221568645) (lf 7584145449) (lf 13221568645) (lf 13221568645)) (node (lf 101715094462613) (lf 3326221) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 58829979639883)) (node (node (lf 6198790635083801870468) (lf 69826438324271) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52228882915343) (lf 3375405) (lf 52228882915343) (lf 52228882915343)) (lf 35737953558553) (lf 1071978770998051014)) (node (node (lf 112711552966797) (lf 140204310323383) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218610196615) (lf 3375437) (lf 96218610196615) (lf 96218610196615)) (lf 1564735) (lf 6376087627)) (node (node (lf 96766755192968) (lf 14093884496544902398014) (lf 96766755192968) (lf 96766755192968)) (node (lf 59926403964941) (lf 3441009) (lf 59926403964941) (lf 59926403964941)) (lf 11953940565911115726917) (lf 140202833862863))) (node (node (node (lf 2617434119) (lf 7449976939) (lf 2617434119) (lf 2617434119)) (node (lf 50029859676187) (lf 3211543) (lf 50029859676187) (lf 50029859676187)) (lf 483383) (lf 59928551710789)) (node (node (lf 5033517067) (lf 140203907735727) (lf 5033517067) (lf 5033517067)) (node (lf 122608365592731) (lf 3309875) (lf 122608365592731) (lf 122608365592731)) (lf 106115288719513) (lf 7852433477)) (node (node (lf 43433863553039) (lf 69827243630683) (lf 43433863553039) (lf 43433863553039)) (node (lf 2751782921) (lf 3293523) (lf 2751782921) (lf 2751782921)) (lf 69823216607263) (lf 53332555767837)) (node (node (lf 86321931657349) (lf 141304359002353) (lf 86321931657349) (lf 86321931657349)) (node (lf 792728653582860428) (lf 3424633) (lf 792728653582860428) (lf 792728653582860428)) (lf 1026937276964839556) (lf 23623114846))) (node (node (node (lf 13745036271623) (lf 15772246187) (lf 13745036271623) (lf 13745036271623)) (node (lf 102265185853578) (lf 3375389) (lf 102265185853578) (lf 102265185853578)) (lf 93091568025198314593222676) (lf 121509793849485)) (node (node (lf 42332338626571) (lf 7584211053) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528894341157) (lf 3244349) (lf 55528894341157) (lf 55528894341157)) (lf 4228341803) (lf 6376054855)) (node (node (lf 96217938927759) (lf 68727732084797) (lf 96217938927759) (lf 96217938927759)) (node (lf 792726454291169416) (lf 3211615) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551833775) (lf 139103053717709)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 11142328850567594852366) (lf 3441021) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 113812943986823) (lf 1925351)))) (node (node (node (node (lf 872488965) (lf 7449927751) (lf 872488965) (lf 872488965)) (node (lf 963870386017198214) (lf 3424519) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8781505959783715618958) (lf 1671244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 972888033719779464)) (node (node (lf 110511187370119) (lf 110016824868412175078228012) (lf 110511187370119) (lf 110511187370119)) (node (lf 121506572230797) (lf 3260711) (lf 121506572230797) (lf 121506572230797)) (lf 12416639143) (lf 12322920488879339913230)) (node (node (lf 95118293049483) (lf 138554908639412) (lf 95118293049483) (lf 95118293049483)) (node (lf 1026919682631049348) (lf 3260743) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738221977645) (lf 119311441666201)) (node (node (lf 1224988445433233416) (lf 69827243729007) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129205167038635) (lf 3391851) (lf 129205167038635) (lf 129205167038635)) (lf 1153027620231119024) (lf 52232909873183))) (node (node (node (lf 11074183301) (lf 925797) (lf 11074183301) (lf 11074183301)) (node (lf 119309428007063) (lf 3326223) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607917) (lf 12175328513094859710474)) (node (node (lf 7379454317793767399558) (lf 61029808201775) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 52231030431759) (lf 3506477) (lf 52231030431759) (lf 52231030431759)) (lf 3825655833) (lf 1071978770998018190)) (node (node (lf 7527046286980976582794) (lf 139654554501302) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127004935774343) (lf 3490125) (lf 127004935774343) (lf 127004935774343)) (lf 35738356211759) (lf 6107521051)) (node (node (lf 29139004497941) (lf 141304358985967) (lf 29139004497941) (lf 29139004497941)) (node (lf 11068316684945203691532) (lf 3539313) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 117111747322053) (lf 122609976598687))) (node (node (node (lf 9597689991) (lf 8255299691) (lf 9597689991) (lf 9597689991)) (node (lf 50029859659787) (lf 3326231) (lf 50029859659787) (lf 50029859659787)) (lf 1532087) (lf 59928551710733)) (node (node (lf 11476770955) (lf 131407411798191) (lf 11476770955) (lf 11476770955)) (node (lf 855771350710796430) (lf 3506485) (lf 855771350710796430) (lf 855771350710796430)) (lf 101716973658265) (lf 14832836821)) (node (node (lf 25840603750407) (lf 13946297033705294348346) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318121824421) (lf 3473749) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 117110136316053) (lf 141304358904001) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 3539321) (lf 1433647) (lf 1433647)) (lf 43435608825863) (lf 141302345474265))) (node (node (node (lf 40133852209159) (lf 62129722712109) (lf 40133852209159) (lf 40133852209159)) (node (lf 51129237069845) (lf 3490077) (lf 51129237069845) (lf 51129237069845)) (lf 12148056213) (lf 112713499443340)) (node (node (lf 15944059559941) (lf 16175186096) (lf 15944059559941) (lf 15944059559941)) (node (lf 10773348923201055662084) (lf 3309887) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 8254873643) (lf 5839052823)) (node (node (lf 113810124955787) (lf 68727329366109) (lf 113810124955787) (lf 113810124955787)) (node (lf 1400875) (lf 3375457) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 1135030266232471756)) (node (node (lf 30238650327047) (lf 3252619) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015240155303) (lf 3359103) (lf 105015240155303) (lf 105015240155303)) (lf 127008023109831) (lf 958565)))) (node (node (node (node (lf 4630618117) (lf 16577847527) (lf 4630618117) (lf 4630618117)) (node (lf 31337759301653) (lf 3211529) (lf 31337759301653) (lf 31337759301653)) (node (lf 97318524526737) (lf 2064508) (lf 97318524526737) (lf 97318524526737)) (lf 118760746287240)) (node (node (lf 110510650499205) (lf 62129856929839) (lf 110510650499205) (lf 110510650499205)) (node (lf 120956816408724) (lf 3424553) (lf 120956816408724) (lf 120956816408724)) (lf 12819292311) (lf 113813078204559)) (node (node (lf 95117487743109) (lf 8523800679) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628003282983) (lf 3408201) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 123709622395033)) (node (node (lf 79724190736521) (lf 69827243663423) (lf 79724190736521) (lf 79724190736521)) (node (lf 129204361715851) (lf 3244397) (lf 129204361715851) (lf 129204361715851)) (lf 140750441873584) (lf 69825364418591))) (node (node (node (lf 1105927) (lf 827433) (lf 1105927) (lf 1105927)) (node (lf 828746454143238280) (lf 3457297) (lf 828746454143238280) (lf 828746454143238280)) (lf 132503030800529) (lf 113813212455051)) (node (node (lf 1812045835) (lf 110621361574202983892762670) (lf 1812045835) (lf 1812045835)) (node (lf 10551960982613777399822) (lf 3440943) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 31339638497305) (lf 745559)) (node (node (lf 17043571204107) (lf 7986913337) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981531660455) (lf 3440975) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956079) (lf 53332555817037)) (node (node (lf 46732801155093) (lf 141304358756543) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238057828838834188) (lf 3342709) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 117111478853765) (lf 1008928926440472734))) (node (node (node (lf 10134610055) (lf 8255266859) (lf 10134610055) (lf 10134610055)) (node (lf 10404369013426366930954) (lf 3473689) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 3825639461) (lf 12249124504285601153092)) (node (node (lf 13624270987) (lf 140203773255855) (lf 13624270987) (lf 13624270987)) (node (lf 999903581552427150) (lf 3473719) (lf 999903581552427150) (lf 999903581552427150)) (lf 833265998702641304) (lf 14832804037)) (node (node (lf 81605370723237347941498886) (lf 140204578791611) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318121824393) (lf 3424599) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117047) (lf 105180088500219139439820828)) (node (node (lf 117110136283269) (lf 141304224555201) (lf 117110136283269) (lf 117110136283269)) (node (lf 61027123585067) (lf 3219847) (lf 61027123585067) (lf 61027123585067)) (lf 47834057990151) (lf 140752589668568))) (node (node (node (lf 22541666164741) (lf 68727060930661) (lf 22541666164741) (lf 22541666164741)) (node (lf 33537050976269) (lf 3440927) (lf 33537050976269) (lf 33537050976269)) (lf 1499191) (lf 52232104534087)) (node (node (lf 42333143965709) (lf 2007157) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119098552453) (lf 3440961) (lf 95119098552453) (lf 95119098552453)) (lf 12819325083) (lf 14564384967)) (node (node (lf 113811198697607) (lf 14020088513050675347548) (lf 113811198697607) (lf 113811198697607)) (node (lf 58827831877675) (lf 3490145) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 1135028616360984732)) (node (node (lf 10256777031044749778950) (lf 3318163) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 96218744414351) (lf 3473791) (lf 96218744414351) (lf 96218744414351)) (lf 1035945575865442438) (lf 7852564549))))) (node (node (node (node (node (lf 90119) (lf 15369543845) (lf 90119) (lf 90119)) (node (lf 118208171548823) (lf 3424517) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015105872015) (lf 1277980) (lf 105015105872015) (lf 105015105872015)) (lf 4899512329)) (node (node (lf 40134926082057) (lf 62129722466349) (lf 40134926082057) (lf 40134926082057)) (node (lf 10478164980977407000588) (lf 3227941) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4228309015) (lf 52232104501263)) (node (node (lf 42334217805837) (lf 68727329300565) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413499013) (lf 3178821) (lf 99517413499013) (lf 99517413499013)) (lf 1126004372998013082) (lf 14967038103)) (node (node (lf 7600842271574581174410) (lf 141304224719069) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 10994736874783114616842) (lf 3228003) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 175926223028284) (lf 53332690001999))) (node (node (node (lf 9463472261) (lf 1108016365720617126) (lf 9463472261) (lf 9463472261)) (node (lf 1261038683667218440) (lf 3522827) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 106114751783057) (lf 58829979623499)) (node (node (lf 110511187435657) (lf 69826572574767) (lf 110511187435657) (lf 110511187435657)) (node (lf 34636696870935) (lf 3260715) (lf 34636696870935) (lf 34636696870935)) (lf 9076653869361651826838) (lf 122609439662223)) (node (node (lf 95118293049477) (lf 69826975031351) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192706764806) (lf 3260747) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723570745373) (lf 6241869899)) (node (node (lf 79724123619464) (lf 69826438225983) (lf 79724123619464) (lf 79724123619464)) (node (lf 59926403964965) (lf 3309935) (lf 59926403964965) (lf 59926403964965)) (lf 55531042086981) (lf 123710025162959))) (node (node (node (lf 1543626759) (lf 598057) (lf 1543626759) (lf 1543626759)) (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (lf 8855301943827497320592) (lf 128656686538890)) (node (node (lf 5033287691) (lf 132507192058063) (lf 5033287691) (lf 5033287691)) (node (lf 122606218076311) (lf 3195187) (lf 122606218076311) (lf 122606218076311)) (lf 4362543129) (lf 6241820741)) (node (node (lf 43431850270727) (lf 69827377979499) (lf 43431850270727) (lf 43431850270727)) (node (lf 22542605918217) (lf 3195219) (lf 22542605918217) (lf 22542605918217)) (lf 34638307647519) (lf 68725718605853)) (node (node (lf 10182836931263069331460) (lf 9445881521099197104318) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 97318390243469) (lf 3342711) (lf 97318390243469) (lf 97318390243469)) (lf 954875284611965060) (lf 193520556818524))) (node (node (node (lf 13356032135) (lf 16040943787) (lf 13356032135) (lf 13356032135)) (node (lf 102815008776331) (lf 3277083) (lf 102815008776331) (lf 102815008776331)) (lf 3557072917) (lf 12249124504285601103884)) (node (node (lf 1155085) (lf 9372026984762097385646) (lf 1155085) (lf 1155085)) (node (lf 55528357437477) (lf 3506491) (lf 55528357437477) (lf 55528357437477)) (lf 4094124075) (lf 16443416725)) (node (node (lf 87420906365063) (lf 2072701) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716705222793) (lf 3490139) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866543) (lf 139103322218701)) (node (node (lf 1237015) (lf 1157564758318907584) (lf 1237015) (lf 1237015)) (node (lf 11142112669538808283150) (lf 3375485) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12027736550504854511622) (lf 194620672491620)))) (node (node (node (node (lf 1138823) (lf 974951) (lf 1138823) (lf 1138823)) (node (lf 118208171532423) (lf 3514795) (lf 118208171532423) (lf 118208171532423)) (node (lf 8781505959783715651750) (lf 1425454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705)) (node (node (lf 92918464454791) (lf 68726792233005) (lf 92918464454791) (lf 92918464454791)) (node (lf 10478164998020038557708) (lf 3162407) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 7986405399) (lf 12322848423038629232654)) (node (node (lf 86321394720907) (lf 139104664330421) (lf 86321394720907) (lf 86321394720907)) (node (lf 1026919682631073957) (lf 3342661) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33539064438813) (lf 9076798002144061472918)) (node (node (lf 9346855575561) (lf 139105000128732) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218878664843) (lf 3178857) (lf 96218878664843) (lf 96218878664843)) (lf 141300197744817) (lf 53332689936415))) (node (node (node (lf 10000375941) (lf 843849) (lf 10000375941) (lf 10000375941)) (node (lf 119307280507029) (lf 3211535) (lf 119307280507029) (lf 119307280507029)) (lf 97318390276241) (lf 50033081278475)) (node (node (lf 7379382255801213173892) (lf 61030076637231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34636696838159) (lf 3391789) (lf 34636696838159) (lf 34636696838159)) (lf 4362543159) (lf 999912930287337614)) (node (node (lf 6346382602072256233604) (lf 140204310192311) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005338443943) (lf 3391821) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 8255168603)) (node (node (lf 96766755176584) (lf 14093884496544365527102) (lf 96766755176584) (lf 96766755176584)) (node (lf 33538124849165) (lf 3457393) (lf 33538124849165) (lf 33538124849165)) (lf 11953940561512800755716) (lf 123710025097375))) (node (node (node (lf 4764917767) (lf 8255283307) (lf 4764917767) (lf 4764917767)) (node (lf 50029725442059) (lf 3227927) (lf 50029725442059) (lf 50029725442059)) (lf 168229171806260) (lf 42336231399437)) (node (node (lf 80396297311661228071944203) (lf 132507191861423) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105014031999119) (lf 3326259) (lf 105014031999119) (lf 105014031999119)) (lf 101717107875993) (lf 5704818709)) (node (node (lf 25840603750411) (lf 69827243499579) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825541157) (lf 3342675) (lf 3825541157) (lf 3825541157)) (lf 96111964126363120197550110) (lf 68725987057741)) (node (node (lf 99516339658901) (lf 141304359002337) (lf 99516339658901) (lf 99516339658901)) (node (lf 96768634470540) (lf 3449251) (lf 96768634470540) (lf 96768634470540)) (lf 1630279) (lf 23623114844))) (node (node (node (lf 22541129293831) (lf 1126030764498567338) (lf 22541129293831) (lf 22541129293831)) (node (lf 1286173) (lf 3391773) (lf 1286173) (lf 1286173)) (lf 12416622757) (lf 121509793800333)) (node (node (lf 24740957888523) (lf 202317723713644) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528357404677) (lf 3309885) (lf 55528357404677) (lf 55528357404677)) (lf 4228341787) (lf 7986733143)) (node (node (lf 113810124972175) (lf 68727732019293) (lf 113810124972175) (lf 113810124972175)) (node (lf 828755251310133384) (lf 3244383) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551833759) (lf 121510330736797)) (node (node (lf 30238247673863) (lf 3195139) (lf 30238247673863) (lf 30238247673863)) (node (lf 11142328850567594819598) (lf 3473789) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 127008023060679) (lf 15705358564)))) (node (node (node (node (lf 1409359877) (lf 7449927719) (lf 1409359877) (lf 1409359877)) (node (lf 963870386419851398) (lf 3457287) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8781505959233624260750) (lf 1687630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 110514207752328)) (node (node (lf 110512261111943) (lf 1957999) (lf 110512261111943) (lf 110512261111943)) (node (lf 121506572181645) (lf 3309863) (lf 121506572181645) (lf 121506572181645)) (lf 12416639127) (lf 100949364644899552838074382)) (node (node (lf 112710479093899) (lf 138554908508340) (lf 112710479093899) (lf 112710479093899)) (node (lf 1368103) (lf 3293511) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 123709622493385)) (node (node (lf 149534722342924) (lf 69827243728991) (lf 149534722342924) (lf 149534722342924)) (node (lf 129204227498123) (lf 3457387) (lf 129204227498123) (lf 129204227498123)) (lf 140750441922744) (lf 69825364451359))) (node (node (node (lf 13221666949) (lf 7584129097) (lf 13221666949) (lf 13221666949)) (node (lf 101715094446217) (lf 3375377) (lf 101715094446217) (lf 101715094446217)) (lf 132503030833297) (lf 12175328519691929477130)) (node (node (lf 7379454317793767399556) (lf 69826438094895) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10551816850382935736334) (lf 3522861) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953542185) (lf 8781650092016033906830)) (node (node (lf 7527046286980775231620) (lf 139654554370230) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875364007) (lf 3539277) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 8255135771)) (node (node (lf 46731190542357) (lf 141304358985951) (lf 46731190542357) (lf 46731190542357)) (node (lf 11068532865973856059428) (lf 3178869) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 125907840344261) (lf 140202699579551))) (node (node (node (lf 10134560903) (lf 7449960523) (lf 10134560903) (lf 10134560903)) (node (lf 50031738740763) (lf 3375385) (lf 50031738740763) (lf 50031738740763)) (lf 12483739828) (lf 59929625468997)) (node (node (lf 13624254603) (lf 140203773452495) (lf 13624254603) (lf 13624254603)) (node (lf 999886538786652302) (lf 3522869) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115288604825) (lf 14564368581)) (node (node (lf 43432789794823) (lf 13946306040904549089338) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716168335525) (lf 3490133) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117051) (lf 51132995575837)) (node (node (lf 99516339626117) (lf 141304358772929) (lf 99516339626117) (lf 99516339626117)) (node (lf 34637770743847) (lf 3162491) (lf 34637770743847) (lf 34637770743847)) (lf 47833655336967) (lf 1153045214564942040))) (node (node (node (lf 13745036271621) (lf 68726792478797) (lf 13745036271621) (lf 13745036271621)) (node (lf 33537051025421) (lf 3522845) (lf 33537051025421) (lf 33537051025421)) (lf 16443154597) (lf 120960038027404)) (node (node (lf 24740152582149) (lf 140753663541424) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348927599102173188) (lf 3350935) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254873627) (lf 7986667543)) (node (node (lf 113811198697611) (lf 68727329366077) (lf 113811198697611) (lf 113811198697611)) (node (lf 32438747504683) (lf 3408225) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751483038) (lf 1008927826794610844)) (node (node (lf 47830836371463) (lf 3260675) (lf 47830836371463) (lf 47830836371463)) (node (lf 97318524477583) (lf 3383707) (lf 97318524477583) (lf 97318524477583)) (lf 118211393151111) (lf 827461)))) (node (node (node (node (lf 2483200005) (lf 16040911047) (lf 2483200005) (lf 2483200005)) (node (lf 31337759285257) (lf 3260681) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030849709) (lf 2080894) (lf 132503030849709) (lf 132503030849709)) (lf 1663051)) (node (node (lf 92919001325701) (lf 69826572574823) (lf 92919001325701) (lf 92919001325701)) (node (lf 120956816408716) (lf 3457321) (lf 120956816408716) (lf 120956816408716)) (lf 16577454263) (lf 131406606491851)) (node (node (lf 112709673787525) (lf 8523800663) (lf 112709673787525) (lf 112709673787525)) (node (lf 30239724199943) (lf 3424585) (lf 30239724199943) (lf 30239724199943)) (lf 68723839311901) (lf 1008925627905638600)) (node (node (lf 97316511015053) (lf 69827243532351) (lf 97316511015053) (lf 97316511015053)) (node (lf 1053944578930204810) (lf 3211631) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1613893) (lf 69825364353055))) (node (node (node (lf 1006706695) (lf 6778593321) (lf 1006706695) (lf 1006706695)) (node (lf 972861642219094152) (lf 3490065) (lf 972861642219094152) (lf 972861642219094152)) (lf 132504104607889) (lf 129206375243915)) (node (node (lf 2885787659) (lf 140203907735787) (lf 2885787659) (lf 2885787659)) (node (lf 10551960982613777367054) (lf 3457327) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 3825639465) (lf 185823505596500)) (node (node (lf 25839664226315) (lf 974905) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981128999046) (lf 3457359) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823350956063) (lf 68725987057755)) (node (node (lf 29139004465157) (lf 140203773386943) (lf 29139004465157) (lf 29139004465157)) (node (lf 11068532865973856010252) (lf 3211639) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 125907571875973) (lf 1144037465621446814))) (node (node (node (lf 11208351879) (lf 7181262891) (lf 11208351879) (lf 11208351879)) (node (lf 10404369013426501148682) (lf 3490073) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825639445) (lf 12249052438445024641036)) (node (node (lf 11476885643) (lf 9372026984762366017742) (lf 11476885643) (lf 11476885643)) (node (lf 8191210140077751713934) (lf 3506487) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 864792845495894168) (lf 16443482325)) (node (node (lf 81605370723245044522893318) (lf 139654890217706) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101716168335497) (lf 3490135) (lf 101716168335497) (lf 101716168335497)) (lf 106115691307167) (lf 105181121531399715726983196)) (node (node (lf 954848893111279748) (lf 141303419248833) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 61026049810447) (lf 3244411) (lf 61026049810447) (lf 61026049810447)) (lf 56630151012359) (lf 140752589652184))) (node (node (node (lf 40133852209157) (lf 62129722662989) (lf 40133852209157) (lf 40133852209157)) (node (lf 51129237020685) (lf 3473695) (lf 51129237020685) (lf 51129237020685)) (lf 4228325431) (lf 43435743043599)) (node (node (lf 42334217707533) (lf 8389566565) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905692598437) (lf 3473729) (lf 125905692598437) (lf 125905692598437)) (lf 16845889723) (lf 16577667287)) (node (node (lf 113811198828687) (lf 14020088513050675347516) (lf 113811198828687) (lf 113811198828687)) (node (lf 58826892337163) (lf 3514795) (lf 58826892337163) (lf 58826892337163)) (lf 35738356260921) (lf 1826911)) (node (node (lf 10256777044238889312262) (lf 3326211) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 131403384971431) (lf 3506559) (lf 131403384971431) (lf 131403384971431)) (lf 1646665) (lf 7852564517))))) (node (node (node (node (node (lf 141837671120900) (lf 134155788124324) (lf 141837671120900) (lf 141837671120900)) (node (lf 118207768879239) (lf 3449251) (lf 118207768879239) (lf 118207768879239)) (node (lf 131404458746023) (lf 1294366) (lf 131404458746023) (lf 131404458746023)) (lf 1477220814650114056)) (node (node (lf 79791760605864921497911300) (lf 68726792429645) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10478164998020038606868) (lf 3260709) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7986470967) (lf 61028197523471)) (node (node (lf 80999653353768227677749252) (lf 13724936101521842143284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229502117) (lf 3227973) (lf 125906229502117) (lf 125906229502117)) (lf 35738222026797) (lf 16577650887)) (node (node (lf 7600842271574581174406) (lf 140754468946164) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 10994736881380184383498) (lf 3260771) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028280) (lf 69825498701911))) (node (node (node (lf 10000343173) (lf 925799) (lf 10000343173) (lf 10000343173)) (node (lf 1261038683667202056) (lf 3178765) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 132504104607919) (lf 50032947060747)) (node (node (lf 110512261177481) (lf 62129856700463) (lf 110512261177481) (lf 110512261177481)) (node (lf 52228882915351) (lf 3309867) (lf 52228882915351) (lf 52228882915351)) (lf 1515577) (lf 131405532684431)) (node (node (lf 112710479093893) (lf 13798732086115580952630) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 3293515) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 95509714830349899919622172) (lf 8255152219)) (node (node (lf 792713258540826760) (lf 14093884496544902529118) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538124898317) (lf 3375473) (lf 33538124898317) (lf 33538124898317)) (lf 46734412128261) (lf 140202833862871))) (node (node (node (lf 2617368583) (lf 13282160192310947151912) (lf 2617368583) (lf 2617368583)) (node (lf 17044376608779) (lf 3293461) (lf 17044376608779) (lf 17044376608779)) (lf 450613) (lf 1679437)) (node (node (lf 2885902347) (lf 132507192058031) (lf 2885902347) (lf 2885902347)) (node (lf 105014032031887) (lf 3227955) (lf 105014032031887) (lf 105014032031887)) (lf 3825541145) (lf 7852499029)) (node (node (lf 25840603766799) (lf 69827377979483) (lf 25840603766799) (lf 25840603766799)) (node (lf 2751782949) (lf 3227987) (lf 2751782949) (lf 2751782949)) (lf 69823216672815) (lf 53332555767885)) (node (node (lf 10182981059645284720644) (lf 9445881518900173848766) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 792728653582860428) (lf 3375481) (lf 792728653582860428) (lf 792728653582860428)) (lf 1026932878649892996) (lf 193520556818524))) (node (node (node (lf 7305658333200028598407) (lf 16846250187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 86871888846986) (lf 3293467) (lf 86871888846986) (lf 86871888846986)) (lf 7852171301) (lf 121509793849541)) (node (node (lf 15944059559947) (lf 9372022478413690945710) (lf 15944059559947) (lf 15944059559947)) (node (lf 29139809902597) (lf 3522875) (lf 29139809902597) (lf 29139809902597)) (lf 4094124059) (lf 9003002018649834291348)) (node (node (lf 96216999387271) (lf 68727732084845) (lf 96216999387271) (lf 96216999387271)) (node (lf 6789194545579406164104) (lf 3244381) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 123709890863261)) (node (node (lf 17044108140551) (lf 1157563658807279808) (lf 17044108140551) (lf 17044108140551)) (node (lf 11142328850567594852390) (lf 3391869) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 118211393167559) (lf 1892581)))) (node (node (node (node (lf 9262121092) (lf 843847) (lf 9262121092) (lf 9262121092)) (node (lf 118209782210711) (lf 3547567) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781442908838841073806) (lf 1572928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 119310502109321)) (node (node (lf 110510650499207) (lf 110016824881924623630630988) (lf 110510650499207) (lf 110510650499207)) (node (lf 86322065875085) (lf 3211559) (lf 86322065875085) (lf 86322065875085)) (lf 93696104730989123407757334) (lf 12322920480632667160590)) (node (node (lf 95117487743115) (lf 134705544077493) (lf 95117487743115) (lf 95117487743115)) (node (lf 1026915284316102788) (lf 3211591) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 68723570860077) (lf 123709622509769)) (node (node (lf 1224988445433233416) (lf 140754468896988) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129204361732267) (lf 3309929) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695665) (lf 69825498701855))) (node (node (node (lf 11074117765) (lf 843817) (lf 11074117765) (lf 11074117765)) (node (lf 101715094462601) (lf 3244303) (lf 101715094462601) (lf 101715094462601)) (lf 132503030833321) (lf 58829174300683)) (node (node (lf 7379454313395251101828) (lf 69826438291535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 52228882882575) (lf 3440941) (lf 52228882882575) (lf 52228882882575)) (lf 31339772715033) (lf 1071970524325265550)) (node (node (lf 7526974222789667537028) (lf 135805189939383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100616656707719) (lf 3440973) (lf 100616656707719) (lf 100616656707719)) (lf 35738356244511) (lf 6376087579)) (node (node (lf 1220629) (lf 14093884494345342271550) (lf 1220629) (lf 1220629)) (node (lf 59926403915789) (lf 3482023) (lf 59926403915789) (lf 59926403915789)) (lf 11953940565910847266820) (lf 140202833862815))) (node (node (node (lf 4765048839) (lf 7315742795) (lf 4765048839) (lf 4765048839)) (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (lf 1499317) (lf 59929625469003)) (node (node (lf 9597722763) (lf 140203773485263) (lf 9597722763) (lf 9597722763)) (node (lf 122606218043535) (lf 3391797) (lf 122606218043535) (lf 122606218043535)) (lf 106115288703145) (lf 7852433429)) (node (node (lf 43432789794827) (lf 13946306041455445885018) (lf 43432789794827) (lf 43432789794827)) (node (lf 2751766537) (lf 3391829) (lf 2751766537) (lf 2751766537)) (lf 96114251522628260181950494) (lf 53332555702301)) (node (node (lf 117108525703317) (lf 141304359002305) (lf 117108525703317) (lf 117108525703317)) (node (lf 95119165653132) (lf 3473785) (lf 95119165653132) (lf 95119165653132)) (lf 47834058006599) (lf 141302345490653))) (node (node (node (lf 40133315338247) (lf 68727060930667) (lf 40133315338247) (lf 40133315338247)) (node (lf 15944730714125) (lf 3440925) (lf 15944730714125) (lf 15944730714125)) (lf 12416622741) (lf 120960038027460)) (node (node (lf 42333143932939) (lf 141303419363505) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528894275589) (lf 3211583) (lf 55528894275589) (lf 55528894275589)) (lf 8254906427) (lf 6376054807)) (node (node (lf 113811198713999) (lf 68727732019261) (lf 113811198713999) (lf 113811198713999)) (node (lf 828759099802173576) (lf 3293535) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551768223) (lf 139103053717661)) (node (node (lf 47830433718279) (lf 3219847) (lf 47830433718279) (lf 47830433718279)) (node (lf 91277957943849737030778894) (lf 3506557) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 118210990497927) (lf 1876069)))) (node (node (node (node (lf 2483101701) (lf 7986798631) (lf 2483101701) (lf 2483101701)) (node (lf 1253401) (lf 3490055) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 1835104) (lf 97318524526761) (lf 97318524526761)) (lf 972888033719779464)) (node (node (lf 84122371432581) (lf 69826572574827) (lf 84122371432581) (lf 84122371432581)) (node (lf 86321998758028) (lf 3326247) (lf 86321998758028) (lf 86321998758028)) (lf 16577405111) (lf 122609439695047)) (node (node (lf 112711552835723) (lf 134705476960436) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239724216359) (lf 3342663) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311925) (lf 123709622493337)) (node (node (lf 149534722342920) (lf 69827243728959) (lf 149534722342920) (lf 149534722342920)) (node (lf 102816082649227) (lf 3506539) (lf 102816082649227) (lf 102816082649227)) (lf 140750441922736) (lf 69825364418639))) (node (node (node (lf 13221798021) (lf 7584129065) (lf 13221798021) (lf 13221798021)) (node (lf 119307280490633) (lf 3408145) (lf 119307280490633) (lf 119307280490633)) (lf 106114751733905) (lf 12175328519692063694858)) (node (node (lf 1138699) (lf 110621361578709332567834702) (lf 1138699) (lf 1138699)) (node (lf 10551960965571011592206) (lf 3359023) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35737953542169) (lf 712789)) (node (node (lf 7527046286980976582788) (lf 135805122822326) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005338427527) (lf 3359055) (lf 127005338427527) (lf 127005338427527)) (lf 69823350956087) (lf 104576584825608357357895706)) (node (node (lf 29138736029701) (lf 141304358985919) (lf 29138736029701) (lf 29138736029701)) (node (lf 11068532857727317475340) (lf 3277173) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 112713432342661) (lf 140202699514015))) (node (node (node (lf 11208302727) (lf 7449960491) (lf 11208302727) (lf 11208302727)) (node (lf 10404368998033204142090) (lf 3408153) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1482805) (lf 51132458639373)) (node (node (lf 10403045515) (lf 140203773452463) (lf 10403045515) (lf 10403045515)) (node (lf 999903581552459926) (lf 3359031) (lf 999903581552459926) (lf 999903581552459926)) (lf 864792845495992488) (lf 16443449557)) (node (node (lf 43433863536647) (lf 140204713140459) (lf 43433863536647) (lf 43433863536647)) (node (lf 92919941079177) (lf 3539285) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372719) (lf 68725718556701)) (node (node (lf 117108525670533) (lf 141304224686305) (lf 117108525670533) (lf 117108525670533)) (node (lf 25841409253391) (lf 3187075) (lf 25841409253391) (lf 25841409253391)) (lf 56629748359175) (lf 123709958095064))) (node (node (node (lf 22541129293829) (lf 68726792478765) (lf 22541129293829) (lf 22541129293829)) (node (lf 51129237069837) (lf 3359007) (lf 51129237069837) (lf 51129237069837)) (lf 16443154581) (lf 120960037978252)) (node (node (lf 42332338626565) (lf 140753663541424) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773348927599370608644) (lf 3375425) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 94905178124558541550600218) (lf 12618104422856248573974)) (node (node (lf 96217938911367) (lf 68727329235005) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841543503883) (lf 3440993) (lf 25841543503883) (lf 25841543503883)) (lf 9371810785588483047582) (lf 1135030266232471708)) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015240155279) (lf 3408255) (lf 105015240155279) (lf 105015240155279)) (lf 127007486173319) (lf 827429)))) (node (node (node (node (lf 4630683653) (lf 16040911015) (lf 4630683653) (lf 4630683653)) (node (lf 10330428896601853558792) (lf 3293449) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106114751783081) (lf 50033081294923)) (node (node (lf 110511187370117) (lf 62129856897103) (lf 110511187370117) (lf 110511187370117)) (node (lf 120956816359564) (lf 3506473) (lf 120956816359564) (lf 120956816359564)) (lf 12282290327) (lf 122609439694991)) (node (node (lf 95118293082253) (lf 8523800631) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 3457353) (lf 56628540203047) (lf 56628540203047)) (lf 33538661785629) (lf 1008925627905638552)) (node (node (lf 97316511015049) (lf 69826975227999) (lf 97316511015049) (lf 97316511015049)) (node (lf 1053944579064422538) (lf 3244399) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 46734412161093) (lf 105785658228184424664186958))) (node (node (node (lf 1543577607) (lf 925769) (lf 1543577607) (lf 1543577607)) (node (lf 972878684850667668) (lf 3522833) (lf 972878684850667668) (lf 972878684850667668)) (lf 7084346957107568115856) (lf 129206509461643)) (node (node (lf 5033271307) (lf 132507192090831) (lf 5033271307) (lf 5033271307)) (node (lf 86441664369572064459407374) (lf 3506479) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 3825639449) (lf 1761493)) (node (node (lf 43431850270731) (lf 958521) (lf 43431850270731) (lf 43431850270731)) (node (lf 1035927981531652230) (lf 3490127) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 34638576082975) (lf 53332555816989)) (node (node (lf 46731190509573) (lf 9445881521099734106334) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390292645) (lf 3252619) (lf 97318390292645) (lf 97318390292645)) (lf 125908377247941) (lf 1144036915261587614))) (node (node (node (lf 13355835527) (lf 109412288176133265261412394) (lf 13355835527) (lf 13355835527)) (node (lf 87421711769739) (lf 3522841) (lf 87421711769739) (lf 87421711769739)) (lf 4094074917) (lf 12249124496039062568972)) (node (node (lf 13624369291) (lf 9372026984762366017710) (lf 13624369291) (lf 13624369291)) (node (lf 1351717) (lf 3522871) (lf 1351717) (lf 1351717)) (lf 864792845361676440) (lf 14832803989)) (node (node (lf 87420906365067) (lf 139654890217658) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716705222821) (lf 3539287) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117039) (lf 123709890928845)) (node (node (lf 954862087519273109) (lf 1157564759124345056) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34637770711055) (lf 3277179) (lf 34637770711055) (lf 34637770711055)) (lf 12027736550504854519879) (lf 843877))) (node (node (node (lf 22541666230281) (lf 62129722662957) (lf 22541666230281) (lf 22541666230281)) (node (lf 51131384569877) (lf 3490079) (lf 51131384569877) (lf 51131384569877)) (lf 3825655847) (lf 61029271330891)) (node (node (lf 24740957888517) (lf 8389566549) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517145063557) (lf 3506497) (lf 99517145063557) (lf 99517145063557)) (lf 12550758555) (lf 14564384919)) (node (node (lf 6420178585566483398790) (lf 14020088513050675216444) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32438747488267) (lf 3539297) (lf 32438747488267) (lf 32438747488267)) (lf 1441187619047702584) (lf 53332690034767)) (node (node (lf 10256777044239291965446) (lf 3350935) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015105904783) (lf 3539327) (lf 105015105904783) (lf 105015105904783)) (lf 4899528773) (lf 6778560549))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c3f64df38ad211526f8c44d0fca2b246f7cba3170d37b621d8c351182231c6e24d9d9b3a2ada6f5ca0b163d2e864fb8ba09bd30e342084de78ade1edc16d4c4f800e313c5644de5882230326f1c7ed05fa0f2a251c4a30425378612f82989bbf06bc6e44ddd8842068a4e0c9c11839376e4fc8b71171130ce6198c12990332046044dd99b4a2bda6ebc8650799310629e8539188137565d78b3c9ba705b40d24dd18f1a0aea0d1c16b0345373e4bf8d51130537365e68b1c9b9703946e4c29f1809371e20b841308220ca41c584549b3f001c6cf8b049b8b0bf43f64dc380de37060a281969b7f14b42988c41988230326dec78b135d36b646388c10fda0bf46d683689b77333457b4db9832e36de68687c89a5734ac0e34db58c7219ca6d9cd6d146936c62268daf93fe2b326d6c3fd079536ae5a181c69b531a446d3cb731b4b2fd459b4d49886a35226d1c1091b43001c5138d9f97ae27a26cecbf515ed366e3e68d99997e23b26cbccbf0f9936166c2808b035936561c78c0c9b271ab460a4cb5811632d26c8c8a511d9363e0b2800e99eb023467a4d8d999a2dca6c5c6d30d81362669a8584941b28345bd87cc986313cc1da49c39386271440d8c309b0f0fb44768ab717ea2e9a6c2c1a9035a057c65a4d83887a10dc60c88411811360640c8324986730cc60a4d7f832e0fac6beccf7146935ee47c8c189af323c460c4d7797a229765be8a5c99af07ac66b85829aeb2f846b9cb7114cd35c60a481969adf2bdc6b6cbf514ed35ae09c8159035210a46064d6984aa32526b3ca11146934ee12d8d3b0d79359660483291819358e3e28b7316ee28445038a7714b2351a6b0c89511921a4460a4d5f86320f926aec9f1000d356e0cb8d5999b215fa6abc55b0b26312c48b8959130d156e2aa855b08a9315e1f58c5707c935564ec88f89aa7181c40785e49aa321344aa4d4f800e096c69ccd3913e135364f8803b000d352e45f88c50fd9343e68787ca94d327fc5344d4783d2351c15e4d49919223d26a3c47d0449351657485289a872efc5a341ef83de08926a0c4ed04b534fe64c88cb082533ee4618cfa9a7b232c47a4d3b968e34e65df8a6297ab2f5c5ea4d378b0e34d666f87cc9a671f24698ccdf0b0d34be5be8afe998b2b0c22649f3889a2b0c56389eb13e629045318cc5039134b627a897e9a572914694cc4f000d29fe5068a7e9a4f1ec446486aa9a4b14d40f982bc96871af45208bd71685348e11e84950485348646388c10fd9347e0548c089a3b2f6c5b54d1b99b2161268cc1e50449345e4c887b89a2b1614689ccd9032d34463e68d0f832e34365bc8d0b975e28ea684c1971a0f162466cccd9147534165bf85851a07283c5804a9d975e2a72680c9eb16861af2631cb7b18c6260267fc88519fb33044764cfb917a1fb2676c77d19da306267cc3eb16e633de5fa8ab699eb02640074cf3889a33c65318bbf158d33be35f8772975b2ebc5d64ced8f1e1e3460e8c1511922712675cc1511923062674c2d705b205941094ce788d2260a672ccb31305338e2c18ce18f8e337e57f8cdd96fa2dea66dcbad19b32ebc57e4cd7844a335657d8cd3979a2962137c26f180a09140d780e5052d33463d389c3138e21844b04aa1941e2a82667cbe5199b2fd45f94ccb92921cd412d8a6313e62b1c5a3844d03761af2664c711047d331e5f48be6998b1ae412d4cc381363042660c7c3197f2eb45d78b78997b270c60e4cbb8efa1e2c16c816d182932e63698cb78df21b0265ac097001d08ee25384c3195e08ea659cbe717d22be2658caf90b0132be0518c0894c329845eb8a40995b14ac29e8c0702d60b6a655c5b70c3532a628e8584994f1eac46d816f0d6532961e38c0a992722544518c93082132662b28c989947308432280e1082932863b086c0993f1eac46d89c4993b07940d78219193708ec6014c998ad6115264bc1b1036a314264ac5a30b3e31460038c510d79324e0b78c1499231454284844c991f059c0b0800e991b04e40b782bb0f3a3052645c44d158a2b1c4f789f3151e2a8c64583e707d60c941578817135d322e1c387e310b60c944d682af07d932261bf814d07d5321e03f8c859812320e21788f8990310ec47c4c7f91a2235c3f64c7d8006005c1de83b310e60e2263dc3b918f329c4558cbaf156131de30d86190b6a16dc3f685f1001d31d661e861b0c321f542d987010d812d463688a6f179a2d42639c039001d31c640e87ec8abf157c6064c6f8f8a31b63328c6b96ea2cb65f48b2c98d305bc0d34c679282209c4934c6594e6318e5be8bee98c323d460c4c5f90e631765c487e498b70dd41f54c5987ca0fac5478c57902a0c9262ac7f90ffa0ef2629c00713f627e2628cb49189f2e8c4fa4c4d937e3072625c4c9099e1152624c8c11819311e5ba8c4597d229b2621ca7717ea2dca620c8cb183930fe30c861b0b6616d436085ed0b6e17bc3f6800f0c7a038a61ec70f0e2a1b0261dc73f0e961af261cc7510f9930de3638906986b043c1c683ca986718e433a4c318946081449b4c2f8dca11dc48b4c29898a30a40548c02865b30241968c0c985b16dc3558c2b8c76003a614c4a709860db61b68c08984f179c2dc86c0984b302460582fd07a1308e2da86769843036c32243f1879e0f441f8839e983f1aac35980db0c85) (ReplayFast.packedGroup 6 0x1074466840f0d5e0e3c3214e55987a3a7c60089dd181e38644e88c1d01ca390c73b8e7b180e303429582d3083a104c14788c1118e1b9c2dc87ec967b3a9c74f8c030152375c012800f00ae0154489806901663a7c60080e50256304473b8c0d1d860e2c217800f1caa115422b81d9053609141358b3d05b610044794b3d854227746078c1318220dcc70c89d1183a275c60d800f00761b0c3be87d10f5a1b9c7508c150b3a171c44a8e6b0fde3a0459e8e910a6e399c75b8224967b3a042858e650d7a2d245a589f713f62e1c565844d0a6e3a145f98bf717f628445018a0b16322e4c59e86070cfa39b2732c5cf0c0e2c745038a39033139562178e9f180203944ee8c0f0256304c73b8c0d1d860f0c1c7836906e638644e88c1d13ae306c01d86c30d7e113c23d8ec10efa1f447508e550922225446688c705420b4c60a87ed048a39943f788071d0216747338e6b044a3a5c75b8eb5123a25ac5058bfb134d3b0e217840f1b8b23044638dc507913b06229842f07860da424882db04d61f5c36c829a8ad315a46064ebf9632181a75ec14b1a113aae29c8d2f1ae1375e755842f1bae23e247bc42f11ed3aee0508095001d3ae622784530922371c1cf4eb3881e30326ebceab1d423aac4898dd71d660a7a75bceb514162bf42c44eb5963e2cf45ca86070b9e19f40ff8e6d14962f6c5c14e6794aa296c5088a0b166e2d845c88b1f1cce173c3034eb393a230744ee8c0f00d206bc0e786e3180638647588c0d118e36b43f68363100d3ac629d8eac9baf10bc6eb4e1993ba3862757c6ad0d66218c3214ead844e33542c34eab9d4e3a7c0548ea9053e073c0eb86e3016639d40074415882a3032754cc3d0e2e02ca74fc11f1d3d3a9e0548053001e009c012829e8153044c054829c9d4b0af415d81e71a9d34e669c800693e32efc4f84ea391fa260a750c42f11e53a7643188f28153044c13180a908aa076414f40a98226035c74f80dd001a002c2278ea11d4630f474e80a9015610bc1b183c69d47003400580ad099a02ba750c11301be19d4227811301ae3a7c06e800d00163a8461e8e9d015202ac21783cc815330f406f80d701ba044c0058913039e02a43ee86e70b72182c18886af11de0f2a750c00d0016244c05680af0e2e073c11f842f0dce127c2e382fd06d13a7e21a81a89d3b097c35f87dd13a21efc3eb4e9b904a1fb2717c9f71c5d3a666068d15829614ec68a40b59b660aea059c0b5001202ca489c9130dca0a7a74bc1ff1d2b1af45258e9397b62d126edc7e51bb6001a748c5831b763a12747c77d0fad356e0a5853b1ab539e63a0894712fd392e3c887970d79192e3258e4a9cef27744e88c0f183a13147394e7580b21842739c53b1cf5244e73b8e73004a044c007805900ae047c36b86e11cea0f1447c880308ea275c4894e759cf239d2745c475062139e621783689cef39cc0128113001e0164029805700aa00ec08f86d70dc201a473a8363012a304421786e51cee39e4238811311f60a6c73283d31d160f2423884ff073e244c43489d713153a2e3f483c909fe0e7a732c245023e30040958c13085e129c08980e50d8630346e388cb081639f41c78895118e233460e837304d61fb460a82db0fde39943be8c1b1d0204fc7458a11166e2d845c88e670b9e24743458941105a18845e787e514162e2458f8e8d93f6181c4fc85a3000d399e7338a97905a393a4ffc9ff152d399e7338e6d1bde1af2745ca3503313a2622681ff1d0f2b145ed8a4a9d0b26b44d78945128e3a0e48e891b1c993a060c88a3514222cdc34986910ba239fe2e78e4e9cfb0e2c2054e7b9a5e066273cc4710922136273bc42f13ba165c62584fb053539d630880b49ce70094089800f0122024c737ce6f182139c629c82ba9cdf21146044e6d8d1617443f2894510ea217a735c61f0e82399c32e8b6117ea2caa734c6911acf064c6b38b369ccf251c3a087369ccb24244eb898e9cc7107460c4e61889a2a3c5ed8ac49cbf08fc12180551cbb00940074e5b894e130c2628c091806090c72cc091013a003a72bc23f180539563eb87bf1ca723344794e518f5a1f5a727c61f0c42393635e87e51bdf37bc5a44e4b8b3a192437388fb130539263d789c49c8f271460e4e458a3a1622721cd710a7a34be51e8d2f0b0d390607280fd1c7f0f446054e3d911a14841de4e3b862e151c1f64e3986ea15041f54e3786ee0faa71acca112ae24a43f64e339812166c2cb8553189538c65c3890713ee2eda717cb870fc938b65c287e49c571eb460a4e2989a21152713c55304c20b5a712c61f0c4632522ccc5590b31388e18a88249c43154c2ca4e1f835206b40af8cf49c3b1dac3604e1b8f1e14f415d4e19898a303a70bc093013e003a70ac1c9148f27ec52345e58bca001c5878bdb13d9383e0a381491c1d384e2c28507095a1132708c083032d383e60a8c0d119a107447a4acd959a1af44ff8b4c9c1b27dc705cac908993826003815d13da2f6c5164e059c0a2c226d6c42f1b59381e2118d3c9bc710bc1c688c1118e378a702c9f7148930ae33b8675005630aa701c1450ba6065c3038dcd1471271e4e38c1c9c03313c2264c69884231a26ffcb43039137f613285049b1f057c6c74dfb941e2a024fec00713fe27f26fcc6070fea16c246ac8d5183937de4f78b0e9beb)) (q (ReplayFast.packedGroup 6 0x104c6098b1d0352300407d8069031e051c60387ad1d5e01641e8800e963b104c73289dd181e028c60484c3015230144eb8c1b0a3a274460e853b07960f1c3618025001e0164757877d1ca527ae47d86e6882739940518c09015230144f580e5024627746078c090986275c60d851d13a2307429d858115fa282c51d806918023aa420949eb8cee16cc208c84518210f2e1e38e6513ba303c0518c09098602a460289d7183614744e88c1d0d7e01a421a841d11de30047548c0d0a76160c57e8a0b14760f2c6098e7700aa015c02c86af0d6618e43d68c07028e063c07286770dc616cc2df80b30fda08fc5c48824879701a432380fb031e051c60387ad1d5e1ac402c8643001e21ac0148025079d0f1e73289dd181e028c60484c3015230144eb8c1b0a3a274460e80691d6a304c1e38c0d0a76160457e8a0b147610441e5843518023aa407d84139ca2063c0a38c06882304e40b1841118010f2e73289dd13a2028c75a83c7181a304c60480a9180a01a41e588f3001a1afc46286a30bf230f43eb43cb93ba303c26189d1183a14ec4eb8c1b0a3a160457e8a0b14762bdc5088bf30d86104c44a8d4b0fde3a143be86ad01aa03841e58805108a304461e861088271acc35787ad01aa06a46038c01028e104607d818e878f0034005841d119a05d41c68411081e126419e87e70fd6208c60f86af0f5a03542b9845106220f1a051c0a9180a39944eb8c1b13ba303c28e89d1183a01a421780a3182a27ac60084131806396475a8de9182603ec4fbcd1b033127be59e8198882702a46028e6513ba303c0518c1513d6300421789d1183a01a458e8c131d6a39dc01d805700a601644fb89ef0a5614ec60688cd082527be70c89d718362774607851d0b062bec5038a59044e08940d889ee93ef19dc75085bf1a9527be70c89dd181e275c60d851d0b062bf45058a3b15f2280c5f3821713a2307436180e513ee001c7788c071d321eb452586ad0d6627bc3348d4b1c962d1417e88070dde1af447d89470e4625fa778c13b031d27de0728e1913ba303c4eb8c1b0a3a160c57c8a0314da085c36189ed13ea27bc4fb8a4b16923a640f586bd1ddb1d1412582889d3310bc4e88c1d13ae306c4ee8c0f0d86301c3d686ad0d6619a46a58e4b05fa201c3778369121e07fc23d84d89cef39746154e5391e6392e44a8d4b0fde3a426f4c52b0a7a14ec6038c0d02e623346f44b379ca6303258ec0a9180a39940518c1500d227ac60080fb1cee30344668ea093d710bc67a8993821e171e0b181a88147171c73280a3180638640548c0513ae306c74c8c130eb20d044ee8c0f0a3a274460e83a10d8601a458e8c111bde303477687ef05fa201c47d882d1326260c5f28be71422280c59b8af916362f242c189eb128224744d189a10bfe393c34549938eb2147443a87e5170e27dc5648b491c96264c2988537089a06cc1138a5714b6280c5058a6d163e0a3432c89ea9327160c7488af915f6280c5038be7179625fc4c989409bdf22d429d882d1dde221c43a8def1d213bbe2c18af914062f9c4c0898311fa3a443cb8dc49ddb34847504eeb893a20925c4c49712692c762e38679085e1afc61e809513f718442fd881d11e5171e73280a31806386474c842f068202a460289d718362774607851d13a230741d086c300d200ac2e380a70b72300475e8c0d1a4223ca2e3c59d1826147460885c70fde27ac58e8a0713f32bec2c449eb8eb220b430385d30b9e393c6e28eeb10ea1f945c08b87171227ac4fb89fb15062d244fc8e4b0d7a3bb44bf890105e23bbc32e8e6b165e09345038007140a06c40114eef820203bc0034eed97ca2f9c5f68a111406282c5b08a5716621cdc113826f0cb93bae32d89811dd32cc45d78bec9b8b25144a38e4c99e31134678825c814710bc4798e5900d239944ee8c0f13a230740548c0513ae306c28e80a318023a6460980fb1dce30341c6842f1b893b9e29d814b1dcb346c0c84e998152301473289d718362774607851d13a230740348ee518063964051811718023a846f18e989dcb10bc77288f2871f0e3c2074ee59cca386410b8679085e02a460289d718362774607851d13a2307477286770cea00ac2d988630c8a308400681a901593b9633c8069022e048c6008d5b181a348446085bf0c8a19ba732cc831cc937be3f28def1c953b8e29d89ac9dc31af47498a8e9a3b0a345368a03146e06622ccc4c90b311e8635e87a11a3a2d1276fc8870b421992737c4c51cf539967328e6e9dbb1af45a48ba303ce27d40034edb8ba2173c73f8e4f16722cb43304ed98496091c64a4ed7965a2c6a73fc6911cfe1a4a76ac1230ced3b4e16782d108253b462cd84d10ab6165a4c4c98918350f4601483d09d03225467d87ef1d013b3e28e8ecd89861622765c67718253b2640e86109d8f104c6064ec593d2001a760cd9d07d53ade005800d01613ad608b863b0ce93a9e005800d015d02a67538e9f0152320c75487dc9be730342b18df29cdb28e45038a59044d399e2cb8c0e9ccb30f43ee4dd78b06244e66c8190815302a46eb8025001e244c0498e591cdd39560c98b3d941e28fa489c9d1183a277460780a91bae0094007805900ae015409580e51d4e3a7c600891300d2300c70c8b3d1caa305475787ad180e14f42c38afd141628ec0c78147181a) (ReplayFast.packedGroup 6 0x255c46789c49e231f6c3ee87a519413c3e23281c69e1b1d9438d87dc9e1705240ca4f09829638e26b3cd670d253a4e48e891b0bc61af47498b0e9e0f134c0e682429e0b23fc47e8e829e07275c65087d89e030a1c10f8eff94da2fa452b4efd8a4a38fa77dc31b0632376a356c63b0d59283e5078ac08c2719b408e8111001e023c2f786129df314f477bc1490f3a0af277ac6390d593bce2f386ac9de3063c146807f035e3bbe11e8c029d93065475acbb11d532df451e4ea385120a1c07980e703663802750c981130625244a38e9991fe24045664e5d819e3972740c75f0d8139f661e87da85a7394c03082d29ceb06b408e8d8f0355399614482850a4606d4566cacd0899394e16982d90e0a084a725c74d0f9138a60a38a778f1e343a508c38b0aa21032503cb7316ee28445038a7714b20adc137822086530ca42278dc7081a37be0298ded81b2003a6f4c06906dd361603f8d0e9a7f0ee41de837506f234e617082e51be1347e2d985b50d821fb43818824990719bc30586ae9693130c2c34b37898639ea58ecdb70331132e2658e28941714ac29c899385a6301a47cc3cd09fe0a5a47bc1991476282c57e8ecc91930094097459782e209942b182d88aab0be423c44df981a34fc60e44dd8a5614e4209ce7d181910462cd8c4b0aaa165a059c4df089e1372051ca0f14bd026e20888c9180602cc6008413013630440518763180a1d7c60986bf1942306c36986c319ea043c0cd899311ee274447c48f7983a1efc67a8993182a043c39c8b3711ee277470c8c0f035214740b08b1c966f33d43ed89dd1c32303c6f6851d163b37bc6064a038492091c70049fb83d63b7247acb490d791046604809b082123c66e28980919302cc6008413196a043c0d480d907991076236831085ab0b54603423f85ae301a059c0a30da6107405989d10fb502ce20e806901461d7c609809b0ec6301407d81991476282c57e818b08261afc6508c1b0dbe1b4c60e88c9182a23c460380a9181e277411f8c83016523c603481991476282c57e8a37140629b439c87ad181e14747228ca905123b9c2958245181a1eb460782d902e2396a464c0a30da623243d68c0e9193104c0518763180a1afc6508c1b195214ec59b47ad93ba1f6a20ec0a308261f3c47c4413813630440518763180a1d7c60986bf1942306c36986c300d210cc21a841d181e3004606851d01f6066451d8a0b15fa1eb43ed8413182a23247738c1c9193052c3be80fb0f5a3a0447847ad93a227dc29d8c1c88271eb43d58c07183a02a629e8ca88137028c36d86d31cea028c3af8c130ec6301404d8c0101f61afc6508c1b0db61b4c36e87390d8601a40548c15119227744e887cf11ea303c60e851d08262c7447988951a9623343f78807181a0b7c01482fd0a76003c6048e451d2202dc57c8afb15fa280c5038a0b14da2a6c51d828d05120d440c782450e5e0c6418b8147180e0b6416a849b0ae213844fd4b1d80d204e44898e448827026c60080a30ec6301439c86dd0da61b6c35f8ca118361d7c60980fb0152305446489dd181e14744e88c1d11ea1f3c3618069085e107447784131c8a30246068139028604f40a38af915f614ec3588c071406281c5368be715360a3414483c7048a0b5416c849b042615c404f84e109f2003c06a83cf05be0d4418b83e11d221cbc4fdccf104ba06f469c48c991f223c42198c0f0a3a107460688c91a96307430888070a761a9c34c83bf078a00a4654800f15f2038c460ca03048a29b414440a981461d7c6098763180a026c60080fb0d7e328460d86db0da619e405489fb181e10cc460423f8d7e1f6c3df85970aa60b442ac845509a208fa4fdc0690a3a066451d8a0b15fa162426184c50b8d02a604d8c0101461d7c6098763180a03ec35f8ca118361b6c369806913ba27446078c1d0a3a3b9c606841d015123d64ee8c0f1c32130c2e3cd1f180502a633c86bf13f5026e051808f013602940078c030b8e305447a89dd1c3202a247ac435021e066c2e386bf0da61b6c47a87bf0fb502a60548c0e8b8f043c21a85c681531d8c60286bf1942306c28e84350ebe304c36d86d30d8619e447a80a9183923d64e888c191ea3b242fd8610815310d4087819b180e1ce4054879d0a7a3a443ef88871ddd066e0af81a88153043c21a88b5181a05840d440a3833602a421a80a30351103e0f58224878f221c75140a38152028c6048025021e003c0478410871f23041c740a983360f1c73289dd181e028c60484c3015230144eb8c1b0a3a01a460083d10b12304c57e8a0b1476103c33bc0e50331103e6008c1500d219dc33a802b0b663a9c057864500ae3af4431886b181a1074207419b9cca277460780a31812130c0548c0513ae306c28e806902722c740cd8d091801066e029819b1daa19d401580db001d2c761e38e6513ba303c0518c09098602a460289d7183614744e8806918260f446008b1d08212e266c28c06963b1afc61e809b0fae363c3df43d181f60f2e6838198878f01a40548c051cca277460789d1183a275c60d851d0146302426183cb02720f1c029800f0056009433b8c1307a2104e21a841d1802303407d818f0a7635621e5c413181a23341e588f288270f2c1e38e6513ba303c0518c09098602a460289d7183614744e88c1d0a76160457e8a0b1476))) (q (q (ReplayFast.packedGroup 6 0x258a4e4c9c91839327e60e8c0d182a327c60b426984da09a2133c2a104da099a14dc29b18090a5e14b8c0485330a64602429d853a30121ccc39918190e761d0839c87270e4c6054cc39b2a302a201c40318190efe1df8c0a880310046064395872a302a1c6cc0b071a30321cbc39718190e6e1cd8c0c87230e44605439f87a60e7a4c6c98d1835261e4c38c1a881310246064407880e30321fdc3fb18190ff61fe8c0c87f30fe4606435586aa30221abc35718110d761ae8c08865730341958c08867b0d0419e435386a630221fac3f518190cde19b8c0c86670ccc60443f387e6303219fc3d3067d0cd619a8c0c86630cc4604432f865e30221adc35b18110d661ac8c088af30f4c15089910af10cee1a083d306750ce61e983410671085615082148427085c10941df842e09b40ef4c99983a3264606491592ca245226cc2170af6136226dc341042e136a26bc3410af6135a1c5cc0d0716302a165c2cb180d159660e8565181915ce2bd8991054215ca1ffc3ff181910162028c0c87ef0fdc6064551981a15446074557981e155c606457587a60a844c8857b0ae90b461688c06859b0b3460342c7858e301a2c6c58d181d162e2c58c0e8aef0f4c15089910af615da2b8c3d30af626442b8456f983a301c2b78c0c8ad315a46034567983a159c6034563980e158c6064561981e301c2b08c1c8abf303c2af8c1c8abb303c603855d181915666078559180d154e6078553180d1aae3558c148d671acc60a46b58d6a3052653cc17183a30046068ca71829170e2e18c128b6b304c2da8c10985b304c60a8c2d182116fe2df8c128b67304c2d98c108b83170460945bb8b7630422dbcc130b6e30422dcc5b9182116f62de8c108b8b191c2fe85c493bf25943e0899111d2277a4f2c8e90f8226442bd89e4991b30046468c0c992730046498c0c86e30dc460442438486300a120c241180516462c88c0e8c2f185c60846158c2a304230dc61b1821186630c8c108c2318446084c29982230a460443f187e2302a1e4c3c918150f3e1e78c0a931f263c60d498b9316306a1e6c3cd1815166e2cd8c0e8b2b165460745938b26303a058c2170bfa0d04058460b8c16304204acc11012a3022053cc111802029c604436386c6302204fcc11013e300a11ac235180508c61188c02814b304460080a51805328e6618c00812f300404b8c02814330440508c08813b302404e8c0283430684600436186c230222e3c5c718210266604809918010236600808d181102ae1a08217031602aa056c18b042e17f4056444387a623a40c583410742110a220c3410af60f4c1d088e908810c461a08310861f0d041d0830e81670d042bd82170165199e3338c128cd319a4609463f8c7e305231ec63d1825190e3238642994319e46518c0c8c8b19e432246418cf2191c320463b982618ec60a40af831617f41a080ae8423085c1508210826b0e841368647026904b613683a1031604b2098c3a10c8e062c09841818cf2062c150818082ff0f4c150818b02fd060e1e986790316060a0c2c3d30542062c33c818485b30b6460342dd85ba301a16dc2db180d06960d28c00835706ac60046b18d6230522e5c6470b95078e13681e283c3085c0f041dd84da085c0ee45c98bfa1722106c20d180d083e1078c06840b301c1028c0287830f0460543c5878a302a092cc0b024a301208fc11f1809048e6098c010246302a216cc0b181210b46004417981a302c20b8c088867302c6078433183110c66078c010862302a20ccc0b181e10646064129981604a4609411b9802046c605441b9816300420d8c0c8f7f19e44c882a10f7d06261e98679054206220c3c3d3054219e40c58186888b0f4c474857b03160e84222443f87a615ec1a0818b074210fa0d4c1a91801069e0d38c00835b06b460041279826049c60241179826045c605411198260444600411d9826047460047718ee23012335c66b182519b63368c128ec3305c3b08c1a8edf306c3b78c048ed3301460d8769182d30d660d8ca1182d1db6609876d18091dae609876b18351d7e609875f182d1f3e3e78c168ecb304c60b876518351dd613686470f821dd23bbc7c112ca09b43bb4767982630143b38c168ee725943e086470ee51de64b2826d0f82191c3bc47b1983a1ec460a47a5982a1e9460b47a7983a1e9c60b47b5983a1ed460347bb8f820a8433c87ba93c71f0433c8d168f7b1f044c882a10f791ece60387b318291ede60a8c1d0f6e301a4ddc9bb18390b3e1678c068f5f305c60e87af180d278660b8e2b180d1ea660387a9182d1f763ee8c168faf1f5c60b47d58faa305a3edc7db182d23ce6068c01186a302a46cc8f318311dee4b2826d0c8e1dea469c9650af6264447489e08f7325944c8857b0f82278a213cc0d181e109c60c441f883e303a212cc0f180210946064439981e306421c8c08887b3064600843d181d1b9e46988d90fd90a7e3dc82da823f300408f8c0a847b0734228876f121a0a6c14f86e701a216ec70b800f04d6080411e49c5930626044808949089926fe5e68bca893b271424e89be9e43220c442877198361dc46094f1f8f1e1f2a78ec199032a01fc0a3841e85af0b5c12082db01ae385a20fcc09083e303278dc7170e221b0278cc08300fe304438dc71b18053c5e4ac84cb0b293c5604081989e27) (ReplayFast.packedGroup 6 0x379e1a085fd03163a9a6f1ce9d1831378660b8e7d182137766058c0d1832378c6044dad9816303460c8dad1811371e6058c0d1b8e30226e9cc0b1c1e3062620cc41183136fe60a8c1d181a379c6034c2b982a30ac6094cf5980233d46044cb5980232d46014db5980e37846024d959802302470f8c069b1f36fc60c49c3983a300c4e18c069b0730546da8c129713300c5c48c008947085c2514c69982a30246008c69181935ae60c8c0d183a381c6044d619802301c6e98c149aaf30246068c011bba301a0d1cc01181a068c6034d55981e360c6004d499826387460d4d3d9802363c6034d27983a305460c8c011a92302a691cc19183a349c60a4cd1983235ac6004cab982632ac608455b981e156c60e4965983a25946688c169a2f30746b08c1899df30746068d3d183133ae6918c0299d3306c6078c1d1aae3022664cc19183635546074cbb9806332460b4caf9802085c6748c06995b30346568c00991f300465d8c06990f1f04323896519dd137e26f8c188477300c11d8c00989330646438c0a91ab235460a48d7983a235c60648c39832230c60e48c79832231c60648cf982a233c60e48d1981a234460e49b19892306245fcc15117e306245ecc1d117a30624adc95b1839255e60d895718390a461488c0483ab075460241d983b230120ebc1d7180924a64948c1c925724ac60e495f93623072130cc0504c2301a484c9091835242e4858c1a85830b0460342c5858a301a161c2c3180d102e2058c0c925b24b460e420b8416301a486c90d18350a864b2899112bd09ae150826a83a3074460141cb9806072c60241cf9806073c60241cd980a073460141d383a6300a104c209180508066018201180d08a61148c028407300c1018c06899b30242668c028d4f1a9c60a46a38d4630522f6c5ed182117a660885e9182917ce2f98c1491b7305460688db183926f64de8c1c92b330744ac8c1a8adb30742b68c068ad730742b58c0c89ab300c60784d51811134660184d1181d134e60184d3181108be1178c02845708ac60142338466300a61fcc11187e304a184c30918150bf660582fd18110c0e1818c08860f0c1c605430186023022182c30518150d7e1af8c0886d30da4604436b86d630221b3c36718110be660482f918150bee60582fb18110dbe1b78c0885ff0bfc60444cf9812133c60744c9981e13246044c4b9812312c6074c81980632bc6004c759832320460046738ce6304a2f7c5ef1821081e1038c028be317c460845f78bee3052047cc11011e3002049cc110126300a048cc0301223022045cc0301163002131c263180909961328c0684bf301412f8c068d371a6c60a42c98592301a352c6a518291aa63548c1482c330340b08c0082cf30340b38c0082d330540b48c0082c730540b18c0082f730540bd8c0c82eb30340ba8c1482bf30040af8c0682e330340b88c0682ef30340bb8c0682cb30040b28c0682f330540bc8c0682e7301c0b98c1482d7301c606816b18011d8e60b876318091c66608871918051c5e6018717182d24d64c889348f57305c60e87ab1829179e60a85e7182118e660a863918251a6634c8c148d2f1a5c60a469d8d3a305234fc69f18291a863508c14984f30546138c108bd730442f58c148beb17d460a416f982a30340b78c00918b30544628c18987b33ac60e48cd982a30644668c0c82fb3054606817d180d05b660a8c0102da301a465cc1d181a232c60c436586ca30220cfc19f180110866068c090842300221acc0b180210d460c442b9816303c2158c089847302c7318c0c8847303460c8423181110ee60c8c0908763002477c8ef183110a66068c190852300221bcc0f180210dc604442f981630642178c088b1f163c60746758cea304a337c66f182519c63388c1293cf30446118c1293bb304c60b8c7518211f663ec8c16847308e46014237846e300a38dcc110e36305a116c22d18051c4e601871318211c4660b871118051c3e60b870f1821276e6088c3d182d183e3078c108c1b183460846098c12304238acc170e2a304238fc2170f821c7a38ec7c10bfa1c72095cc05182604ac6054121980a304c0908c0087870f0c60541139816044c602410f9816043c6004295852a3012149c29318090a3e1478c048233301408c8c00833b0674600410d980a043460041159826045460249b5936a30723e8c7d1182d26de4db8c1c930b261460d47d38fa6305a4d9c9b3183926e64dc8c1c939b307460b89cd1835273e6078c1d139e306a4e5cc19183a272c60d49d99832306c4ec8c0e93a7306460e89d3181d274660c8c1d13a2305a4ebcc19182e275c60d49d5981e306c4ed8c169263303c60b89dd183124466078c1713aa3072474c99112611c864b289108af717f410b872087432594474857b0f82279a185c34107420c2a189c3a1062504de1d0826d0316191c09b412f84da191c0c5812e926730346478c00826709b41d08647031604ca46ec67911d2264446e45f98bfa17e22fdc6790bf523864c8893287a70f4c474867911c123961e98679132223a447248df87a623a44c888de98ff307463f8c0c861b0d041d0830c8d5f1abc60a440d881a303263bcc1118ee304a60fc647183e30524b0c96512c125764b2899112b9308633c8c2091cf0f4c33c899111cd238e1e98679132223a447149639322)) (q (ReplayFast.packedGroup 6 0x201c2ce8f7b119a1e2c3e58b7f16f22c0c5d78b0114be2c7c51f837109a6020470186070b9e3e2a51fcd7b13ae296446c89cb1f123e147bd88cd0f161f2c5bc8baf163e2dfc5818a3f14be2c04180890b100e170c2ce845700d2380c68781990c0e052407285cf1f160da46d68057189e02b40078771039a3dda7c5c457094e134c2c38e8904493dee6bd89d714b223644e58f890602242c3f387e9089e114429d8f7b1f1a01a47b28369094e3e2a7c6c53b1f0a0c0448587e908a20dc425384d301023e2e73d80f90ee23c9a7c4c8950c8e34843c5853b02961f2c6878b7f160601a45608f311f0f0c541f64f8592160c047b3c5b5100d3d86093800e9e5f1e2c7af49f58f1604fc3e5800716fe27d45818ba316022b247b085869ce735ec52c89d71396115c7b38ed514b235ec4e582f91ce60dc276acd7b1396275c52c84571ece0be476a8f390792015c01280d3001d3b5617c8a591af6272c7978ea70aaa39ce72084a71ce63b527c1c0691cde171a7c0c14b160628fc0ca4f7b88a23dea7bfcb7f0f993df65078bfe9ecf384c07e8f669ef70be479c83c901a60e7a51eca3d077a2df45594f799b92034414d4f7784be0a6a11ec71904793dd6030833e9ee700ac2e24f71982e1f527b7c7691edb305c3ee4f6b829606527b4cd0b03293d9e5d78a3b03313d3617c8f4c9ecb015c19f4f638ede1b02709cafd16f21f2c3e687870f021d1c35e8b4b16e22b2c7098f618a6214dc2264e139c26161a7afca3b175e2de43e54ebb92163aea792c45105f23ce41e48f2501a621941cf8ed4989f14646274f5b80f23802627c58501f214c429b8195033211340a2813f00f2313a52cca5918e93a9e238847506d129667ad809919ea3a9c4e58a590a5614ec29e89330816034c6ca4f5d8a32162252ccf5b1902275c262858715fe2df45bd87cb1eb6320403489d7098a161c57d8bcd14b208940f289cb11b2113c228877d0f161e3c466816d0ae20b6a7adcea71e613d463be878b0f1e05b43584ea798ea113c4eb89cb1ea201a40468c8106ae0d7426288d9103e0cfc4668d210f16242c7534f598f161e3c0b68f549eaf1be460f4f519ea223627aac77d0f161aca7a8cf51089e207c19f805d03553d4e39c87c69ea3236420481aa9e9f043408c800e9e9b330c1e44ee3916a3b8a7a5c5390b093d263c5853b1a613d1e2698f45839a326a698cd310f953d0e50783ec9e8333ec6304f3f8db2372279ec7391b913cee12f82d89e730be471f4f37898a3cd63e68f3399be162260ec4c51839311e4eb84c5188d3cc61b5846d06dd3cbe237847306d13cb608d89329e57275c6bd4f2992322092793c96313193c9617c8f231c7e034c1e44f239d020dc2790c11b021e24cc78d800e9e3b17ac3594f1b811e06aa5c2c7e517362efc5c24f19923626ba78bc8070fd93c4e4e58cee980f19942cf8c069e2317340334e319c621f92786ca7116632ebc5984bcb97962f345fc4f039592324276ac45108e211b41e48e3f01a63b546618ef506d600947408f03131a3c1c40386db0b8a19b2783cd2111b13c0e22889629deb0cb419587ed001e00c44034ef3823633d4007832b06d53b564e5898712ae0e7c6b54ed39072241a768c91b134d3b0e07281a69d77258c4c34eb9926606aa75bc0b7001d3abe48389409d1314c47444ea78f962dfc5818a5f044e06bc23c4e898a6e14f47444ac597b62b142264e8783fa3a1c2264e9f85fe0cac0074e0d95fe33743e54c478e9e307669a858298371e2c3e54c158f9a311c1464c1186020dc2606c88b0fca3a0c5c3824f1c19301e33286610b42393a602c9cb1ad5300e06e82969323191c6bc46e588ee1b940f047c181ca03f407c877105391b9e733859b0aa2312a33ccc150dce303214fc9910cf21f0414f8c06847b30446028c03047a306a24ec49d18393a767908c04981f3c7460742d79822300c16b8c06982f300c78d8c169d1f3c6460b4e8b981e307460d8f171805306660a8c1b1e263072609cc1518363c4460b4c0b9826306c60b8c031e1a3042604cc0518063c1c6044c019832305c7818c1a8d5b304c3568c148c273004609861318210d061a08e8a883b0d0420e409b9832302c04d8c169c33306470c8c169a4330646908c0c8f5b306460787ad182d3a066088ebb181139de7478c169c4f30146078e27180d352e6028c0b18023a7c60c4d1f982a3bcc6084c83982639dc60a48c99822304c6418c148c8f30546a58c1884db304c68f8c10831709b40c586471191397e60a86471d5d33ee60e8cfb1831394e72f8c0291f3302c47c8c04842f085c7298c0685a7085c1698c069be737cc6034555981215546054dfd9bfa301a508cc0d181e284460544138826302a194cc09181a0ca46054e7d983230346048ec3181537a66f48c088823303c60e84111811321660c8c85181539d66098c011daa302a731cc0b1d723022724cc07182e392460e438f9832302c1c78c0c9cb3301c7698c0c8b2f30342cb8c068337301c0cd8c008b33303c6038599181138ce6078e33180d385e6088e17180538866078e21180d39466038c131cea3002265cc030996303a71acc031cb23022715cc0f183a3b446014e1f982e301c7288c1489bb13746054e1d98263bd460a4e0f98263a0460b4e079836305c71a8c1c8bfb0d042fe82171d6d) (q (ReplayFast.packedGroup 6 0x3b6c3495043804a04d2662cbd7198932760348c9c9d8b2f5c76250418b6618426a1c6370d7a350c591503f97aa290281ec9ef16fd40ee0a38194a06f0de431b4e7387da0de473950359cae078c804c241004e395a7d9c1730d612c062a98b009f431df43554b018ab21152560c61115821862561c31506a12b0601585ca956f1e3c2a58147057528fe14e829b005a1b9251dc73920123ecc51f8ac3156e3e8429d903314760dcc422903700d240d40a38f1f16fe2c0c5608b0107ca161c18a9039894e0dba81bca3f0e723ecc5618ab71f4240cc51d8e29206b0a746e4825f185e3f9c4c650339c7e408e42282fc95372f3454d4ab795863ecc51d837320121ce43a79025156e3e864e58f411c7e263c17e830906812ade0a5853b116a0fac80e8ab705022fd459bca3503292b0e51f8fb31476402439c80e50786034c7f3898b131a272c29d90151f4227d4811874f025223640078865202e2cdc1cf880106d6138427c84ff0cde01740308ac30d3a051c16e50238a760f0c0728fe1166e0dac030902320530cbc22a50238a76138427c84ff158604e40a38992966f01a47378090947f3ecc51d90090e7228fc07280d31fce262c4c689cb0a76405481188d90e9e405c81488010c2a01a459b8e80947f3ecc51d8739147e1d3c33a8ecb0b6a21ac07085b31fce0e7c2288faf922e263251fcfb314761ce451f898b1f5e3f9a51fd0091f66272c29d8e3f14760dcc39c88d9112a219451f80691afe052c8198646947f236443289cb1c7e40d430a88050fda28fc40f84a709860dba81ac865103a1fb4819c803131a14044b1502d8c32186c40e88050fd940a60728fe1202a17aa7d9d00b0e9a1ce47d990259d96236481886469f67409480587510e9a28ec39c90290fd221ac3388e3f006e3eca814d00b0e9a28ec39c902d205219c4818c8051c7d40b6812900b0ea21d3451d8739205a403c3228670a05f020c75e502d9c7e403c01b839f0b9213fc3718298a05719d4435902981c21912813c8050b914096805874d20121ce47658d7b11b216d43dc8cfaa04735ec4e5853b06e6236444a88650c8e16d4765866f0252034c35086990d3a003c1cf861509f213fc04a805505ba2d240a38ec0957b2ebc55e50218d22407e30e86749ecf0bf47b3501d8a761e2c80dce0d0b09406616f8ca49b7718e44364a3ba0121ce41e483cd005e039480590190682263c4c689cb202a14ec80d84c30b0e2bf45d78a3b15ee2fd45f9894311b2225432389ad1b760c1c3be8455032a13f4281813905b1406e0178453089e0c443f48962a0330f341e4900b05fa3d04072901520313d064e58f40a0330bf461dc64711b12ba6130829a9587402c072819514762ebc57e8b790b0a161c22c84ad089a2b0c5658bd716e22ba45a5852918761e1c3e550178c8e40560a590118f1640367af8194a0134044804900d07921ce44ec898f079a00bc1a09013989627642cd5011a01640241e6500f81c219d2806d0090e720f3480589d9131613f4733500b8e9a1d44095500991b21ce44328cc90e9a1d44095867501c23eb41cf500782560f32802c32b200a400e6619002a00b0f2420582f91ff1400e195838b0802312c1b482f905fa11547d387eca0031a2c7ffc6490c0d3ff623a880306253fe62a88ff89ff7190c3574ff98aae11527fbcc4b0b253fd6740836a9fe7157c7634ff19d663b1c27c839c9fdf30bc14c4fed81ae0a727f5c1131fd303641e64fe790d214041cf4fe599860f327f1cfe305f63f6c0074fe39c7e3f860898125001d3f761958fdc9fbf0e2c1e18c4b06cd3f76625836e9fb7044c7e14fbf824a3efa7ecc91d15993f5e13489929fab10342058d2105fa32941b58e5d80a639727e9c9b110d210327e8c0e507993f3e62585570b253f3626c836e9f97090464d86d903c53f261958d210fda398c029805f06de3bae24b88249cc73acc7318eeb07860da27e3c5570b213f1608b8fc3871a0f327e0c1291f7f0bec71f4fbd98960da21a0c80306813a5674a81fc9dd738fc1e682f905f60bf41c58cc3071a115400787ed1aca0dbc6f780591dd53eee6128d209f73269c4b4c96912813ede0f08dc89f6b0cbc198800f072a1fb27d9c5c91f631b8c6e44faf81ba0a727d6c4ff05393eae1b78369005237ba7d4c1e51e8937be2068def1d8d0ca61e68e3f07160e3466182fb05f20bf46258455001e1fb42ab8d651f4e0ca41b74fa790360dbc02a84a49f4b05243484fa3910223b27d0c083166d3e7e2b784149b5f0be4269836c992336bc6484c93914a324a7cec8870ff6260a7cdc8cd11b13e664a0899512fd3e5e3c087c69f2b17ac3574b7b96fa2dec3e34f93873e0f227c8c6150c321b542e54f8f8cd218527c6cc3d0d653e2e4a389809f131edc3594f858f6e1ac27bdc53b0b0935365df8d4c9e4b17dc3f64ed596ea2ab65f48aac9ce70ddc77d4e138f1617ac7ac41dd8dc607726ddc78f0a7a26b46dd8b489b5b081411f4c4f84be0a5a58fc20505ad29666898b48947f191c7a48d2093eb28fc4fa80691da927d652c8d7b13ae28fc46c89cb08ae113c798881f1f12242c180880706e2129c2698e41163e020403a806b1e4a16e47098baf1476065409c89f5119a0cfc0a3800d0bd6186438f87b31cbd2c7e7398a3f9af6236452c89d713963e2448583011f0a) (ReplayFast.packedGroup 6 0x2e0c3f24b4d97021f9239bcb650e6d2d1e5b18736968b2d8439b46f796ba1bda573cb5f0ded2b965ad86f695c72d6437b46d1969e1b42570cb550da12b7e5a986d095bb2d5c36846bd969a1af256dcb470d792b665a286bc89ef2b9c27b4ad795c213da56acae509ed2b4e57184f6891f2b7c2474ad195ba123a567cadb091d2b1e56c848e944b2b5c247446b95aa11aa511cacf08d52886569846a942f2b44235444d958e1132066ca250199285651180cc942728840664051942e0142504ca1500a128065098050804728040114a059412008a4f6ca050045001e4f68006a02710bc22889f52025463619f8366830f2e240878cb5217106160c3800d0309322e2a58c8a9cc735947315127a24e15827e4c00d1f914466443911899d3273c6744ead898a3ab263ec01318f943c63c690f09fab108c7ea4eb181023ac2735c7911cd5380e0378e029f4f0cc47d34f09916a3c22779c4211de53236646816aa17b42f485c5085882e4212761c0fd1d85323e3c78c8e9e9b105c7a64c29898630a2668c14919a13f3e2298fcea317308c7ed4cad8a7632b2738c1471ce146263c58e768477131411d4c898a7e32228a3c9d5228d461e4e78e2aa30b273c20846e7883e1b9a85dc42d2175429e21690a6a30710648405181939635ea8bfc42b082145f62158e329b7f05f46df4a11883228428bdcc231af50e3e611838ea2f3108c6bd4c75939631d28bbc10d1b6945d62198cc891e7106c4794f0f803a3c3a0eec03503b9128e38584a2a2e715746f251719712044465a516f84c236b63da8daca2db385c63b516b82ee003a8b4c7130c213d8608a8f60a2cf073c3605165840612928b1c5030539458607c87512201457e3b686c0a2bb372414e81cb22b7097c0075159839a37228abc173001d45563698776a2a7377c11351518c761aba8a7c3171d2d45364808940a2971b048a4c1d71b91451e60b8c12a24f14ac2ad82bb039a449a8a2cf6d2287383c38887a50fb54506874903aa27f1c64820513d8b661b0289dc959131144e64ed906a9dbb103c76e8224a0bf143482f513786ea2b2a89acec701b20e72899c1eb0f120af2898c1f5057944be48e89aea25b0c4c1b5512b83ca0af2894c491053a372427d846f08a9449e122829aa24b01a40c8512389aa166a890c61d0cc127c600389f117b92a0637d861494db185c77781cf0b95297e53587c70492091c5ba8b7f17d22c0c5368a8114be447e14682bd0432443288ec9db0c2d446e4ed87dc94d70a2415d8d6d14d544662d083c71dd219924e2c54b0f8e27145b9891b11622fce5fa8bf2a22f06c414651158f1a1f2a889c7db0ec644463d386c0a21f0a5c3b781e0a21b089411381e903ce06cc0d88e009c4b19847128664a21723fc6954bf397e626ba884d105023a04444999107996a06aa882c1ad0352058465a510385be00e25f3ce0f0ce12e1e0478ca30c1e003c08886709593089c66589ac938b1e3c3a887c716ea2dfc5b98be916062fd45f38a5f15be2d644c1898111fa23fc4a389451b8a3a0c3f281eb17022e1c37b8bd717462e3456489c509661524207848f0696180c42350578f1e415a880d059033143fe280839ca1fb37dc2d28e92a1f7052487cc78d1a1d43de0a4878d21c543d638d87db20b61c0430850f38c6a07f45918a4d977e2932878c0f90ea236dc78550ef98863c7a876cc1720d543ae0cc90e99a1a3c7a873c175001d4396048832b06dd438e3a690e18f92437e6868194a1bb0de44a288ab135a3df41f550db8b6e18526fbc7e50bc637dc5c150d98bc60c9486bcb1516e22a5286ac80f0fca211c5c08bd71719434e18d83171be143462e68614a19f1d343e650cd8abe1032584cba31611432e71d8d3ea19318541b58f310b6e0c4a863c07f0331431649d89aa9c47246471150c38df21c7a860c8ff1b8942fe37c87bca17306ac85c81aca17b023c6518d3d001e043c0d450bb9b2a429c85cc11b1a7942b685a8cb5035642b40d650b78236003a85ac10f02c606a25a5cb4b0d7942ce3d586b2a163124426d84510af142be0f38c96a15b046c0b4800ea157198431186211bb542a64a189aca14f06ac0d4810f19e942960f48224a1473a644c150a185f2329284fc59b0996154c733509d8c2a186436a909b8e261b0284ccb010b21425e1c583cca12b072c14b50818b364204265509391fe16ba848c4330b36399c265855109f2051c7e8cfd10329423e26a836e938b27142888523089942364f0908b82f21aca844c25f073d421e3c38c9493d30894207822703d2079c00389e913da2f5c5ed8a41177a249c4a0890111fe07226f4c07f1bd14216625832d1421420e33086650c42188c2d085a31bb542062a88e66a0ff311451b4a6784ba0e245338b71154d41f64668c60a0f701fc0c75079966a2ad65818ab4a0ef0ee483acaad146d41ce0d681ab019e04d40048188a0e3014c0c44e739ce60faa837c7dd0fb61d8c836c7a90d8141ae3ee87db0ec641a63d286c0a0cf187c3118d3aa0cb1b3400f81c8a0c71ccc39582b6a0c3143c82fc375077141761708e3c95972b2c226505b8c22186c02c85faa0b334343e6505781fa36dc81d50559b6e412a829c14b0f1641466db8192a09f073472b504d8bce1842825c0fd033141260a58d0ea08f1b5c65b5045853a0a6c01681e09db7))))) (q (q (q (ReplayFast.packedGroup 6 0x490226fd22124a604848f3811101ca48cc26f8d7b13a21d444e55253a45619d476581a901b647040d6524b8f1a1f2c5bc8dd511b2232c0ac8d16a457492c91581232466066c72881a91a7a494601580290ce647dc652524f8ce61914926c0e10799492e919922b02461ce491088d9119633ec921878d0f8e2dfc68192471849492629785351b622f1449352478a722d22922c16d1f0948ae910923b24561ce4920924393a235ea920d221247a3cd291fcd030b1148f626284c31902394291dc51b0a321dc291cc0a5035948de2da8cfaa46b1afc3bb5233987a2362918c853130148ae9158739244235ec4e889cb0f9a146c5bf8d031d9a3d2c916522f91962362916c1ad0352058467a522b8e724884090811d0cd635ec4e8922b0efa1e3461e91db0d6148ae6bd89d111b2232c911d2230f8d48a628c8ce11d99488e5bf8d032449137e01d85191af627444e5878d0f8e2dd45bf8c45155a340c144828d048e0924766808d24464894465816706563b1c75984df1fe214ac1b9845709a621242c18367095a0b7c70583bb1112489e4168e2ea44b14647a55223983a06c40d985351c0148864e98d7aa43f3bbc26881e2a43b383c3d3921b8e221f6a90cc2492219485e44188eca42b2444208521392223db2908c6bf0daa483e3df87d6a41b0524072812b1e1628d46b68cf71b4a0aec1f58fa50192092c124885d070e18d4905cb27154d15462a884129da3314c9048c5d128e3b42904c9fd165218d22eecb5b0bba2d62903c55f18fe3b1a902cf6d0fb21f743d386d50af5480e2d989db0d821e9c3ea52019d8e2d9420551ff80ba016c25251fd8c32003c2f786c0a3f7020430c51c180a647028fcc40b1bca207c46e51f790d619128fac8a1113631728f9c959131547c63a5873f0d7947be2da866e9193385c06a88c8a3db05ec04985eb1d6147ae03f90eaa3d30024006812ca3cf0474088800ea3cb05ec1958ec6a3c7235446787eca3c3184430c86691cba23228efc7c716fe37ec8eec2bb057a091c12481e91c01476e0b48163001d47668c791d793b61f525cfc8bb16b62e7a8eac78f0f91469e33a863b234a463c74091a723252f6635586b30c763a045ec51d38d8247463b59026a39f23d435e8d2914a604ec1238195146a35b415d82b70a9207f28e6c835105238ba8e5c8732393226c47651c78f1223d28e2c199032e03a407a81411a51098e6e4829d039a098c22a51978fba465c3ed51c3835206b4350816902c619cc8e0c02b001d46fe0d481ad02d2058c8decca3001d46ee0d481ad02c633d28dcceb5032d46de3d2869d0d821b5433751b59bea3b2a8d9c6990bce46725a8c757036a23fc5a88284a3631a647c751af81e606c40c7907f0519469633a91a5235546b629283cca35719d4619863b13b631da6fac37106de20146fa51a9801e1fb437f881f00cd469634e869910c63b2c61585b50b66183c02a87ed0d82206c386519fa33e46948d386ab0bce383c33a866f019e00c400751a7a34a1a6c4ed8c2d0c2d469602f91a0a33f1e9434f919ea34716cc33751a193b6186256ac54315a9447688e85eb0bce467c06a800f13b632aa8cfce0f233b44f4337511d8d5e19a488e519b9c2e035435887cf11912b56124851112922b528ccc6750d62465e3d28e0ea32b383c36085c11d95464e8c786b30d6217ac2f3863b001e383c8c8c5b71d95463e3d28e0f21371b04813c5b31d95400e2db86731d961a6c7e7c7770da6185a7e4c6691de72fa430d4eb18d5e19a45f486169cc7045c094800e9c5b3e3c3574d5d806e409a623c63b001e072c64d82430dfe457c3608c0b8daa3b2a5fac05d06dd2f6634d869f17b230b430a4be98e32426a5ecc05d0bd62f645edc5b50c292f6631c87ed0c32185441285b30dfa1b025ebc5b30e32185a5e6c6730cea16cc3bb4bbf805238fa5d7c1d30d812e8e07c9100972f3ce46e34b959bca2e4e1c58b91989616425c5c6750d621abc380915e970738fc265841d039623e219ac337066a003c1828454970329747548cdd044a065c15787ca96fb105c7314b71885e3f225b7cc4713b12d9620c900296c713147584b61821e3bca5afc9d518152bd620f8fce94672bd45194a2b95ea28aa524caf514912a2e57a8a8a95532bd45544a5395ea294a5a5cb7116952d765b88b6e964f2dc45934b1596e22c52585cb71161528c65b88a30943f2dc450f4a5196e22942592cba316492c4e5d18b12950f2e8c5434a1d97462872552cba315492a4e5d18a9296b72efc7164adb977e2b6a226cbbf08992d665df8d5c96232efc5884b07977e2c1a542cbbf15092a465df8a90969f2f6c5a74ad997b62b62003cbdb000d2d365ed8bd894872f6c5214b0397ae2d32546cbd7151913de58184f6891f2c0c247446b960611aa066cb03019929d65818a748e6f2df439b46f796fa1bda570cb7d15c128565be8a1480a32df40284b3396fa2cca59fcb7d167d29ce5be8a7296ab2ebc5aa4a09975e2822502cbaf14092b965e68ae4958f2f345634a17979a285a500cbcd140127b65e689ec90bf2fa442f4b4797d22d1a368cbe90da12b5e5f48ad694472fa45114a1397d2284a011cbe900452d4e5fa8b52968b2fd45a24ae397ea2b8a512cbf51449217e5c9885e96af2e5c42f4b55972a217a5a9cb9110bd1f965c587e4969f) (ReplayFast.packedGroup 6 0x622936c949135927162e489c524da3c6e08e91e712663c6a93bc8d9136231da934ce8310b649a2936c5c9138a495e0d681a91453328c49949c58b9228a4090811d0222479c04789c524ae441c02f805b17ae2fa490fd21f0481495e4e28a2923ce00ec090812301ca49b24e2c5c91452479c047803b0242048c08e80e509be271493b925724f949de8f3808f023a476c939c5eb1d622b265ed8646938b489457f8cdd15ee333467b8d6d0a961e3c0d589c50f8e04e48ed874b0e7e386c89988b51dc62d2c12483eb17c20de44a94a298b9248e456484df0b9228a48df81591992152c3c787510f8e2dfc6fd80a30576092412381ad00d2029c263910c94bf152c3c787510f8e2dfc6fd82bd03ce44cc5ba8c4514be03fc93b4ac989be172451491bf116a05642a5878f035a06a4034808f014e02940c484c71af602dc06d89d90cea1ce48af87c70dd22dfc5b98dfb0146333415d8d471591400e80191da9453137c3c785c924e628a293ec8b502b2152c3c7922515ee35b467b8ccd1c360af41f583ed1c723b8c4d787350dea012c1bc848912a607f493dca5317c549ce0d681a9011e029c0c4924701b62bfc33a8cdd1ea5406e12d85e316262992514d1bf0b93406c8e185c92036137c51480e50242047409191e712664a1493e8f2b0f3a146429e84c50b062bec9398af9188a49ec7769282a4fb17247cd4a2989be14f42e4901b24fa4a443ce9105098a4a64795851d0b062be457b8afb15fe31146b68cd324e649e451482bb253a4a5a514c13902aa053c0d38d2916b201a45148227021206d477688f4a52f0aec15e824b048e09240f381e913fa443474c86bd04324a5a94cd01b0b92441426284df25221e7493e853d0a32160c57b8afb15fe35b46668cd324e649e4795927b10ee222494d82bb25324a7612382490c0a443294dc79d0a7a04e40aa814f034e34a4629806924c222bc62e52998a7a0aec15e824b049207a49408e99036a4a5e3ab8ae0a4f71e7429e84c50b062be457b8afb198e35b4669927324de4a2435e927b252b053c949c24705754a462e4928f82de06a293ec767245a44240d681a90bfa470476551df94a62f122e4d01b0b92470e4988d7aa23f29ac124824715f22bdc57d8c451ada334c88f51b78f4a383c8db4e758fb219ac6c945c989be470c45a81590f3a152c2e480e50242048c8f3922500762bdc6b68cf7199a0aec15e83eb1c720fb47718f19135e1cd412386f506f2122473a81fd149620e45a74e75a44a2bec66984c524fa49e44f889528b93470c80d84df23be39d479585c9035a06a465a809b01b6036494686728b9313140ac879d0a9614742c18af71ada36942e44e758ece06b473a902b01364a366ae8ca4a3bf477c0d69287908a32028efc8b502b21e742a584c50b0e2bdc57d8d6d19ee333466982bb057a0fac71c83ed1dc63c6439a81e703d20ddc8ef9279221a314c0428a950649477e262858715ee35b415d82450ece3a9414c807d035e3ab28e1d28723be137c80d91c301ca048408e91e7244a476c57d8d03250a334c262928d1e5649f69128af9188a1464776927ca51b07ac48e928b881e180c57352898e8a3e2a8efd1df250f048c8e151dfa3be137c3ca879b2036470c072811d23ce476c942927d1e554a1604581aaa4fb489457c8c450a3249f4941c87711124a040da875705194a065a5927f905a31728e1d1c311b149f69128afb19a62be46638aad0a3249bc93886bd24f7131493c89fd00e63b7293cc1b100fa089a938c37701da0ee2937c8ff0eae260a8efd01b02421d9c0d681a900a630aa80dd01b23be04448f3927102ce441c937803b0242048c07284df0f1e1f2c5ba8b77188a49cc66492778ea21494144828d049649d61238c96a4e707ac2e7891d15c949c693791df23ce00ec090812309be22d40ac854b0f1e1f2c5bf8b7916e62ddc6fd8dd5199a0aec15e86930d2226bc4d6824b0492091c37a85d110b2247c9048635164629345ad8adb089a07f417681b5120612fc28f8a16a4df406c8ef91e7007604840918111023a03948ed91071f3649b626f8cc9138b152c3c787510a4a27143e3887711122dd45b98c45199a0a3414481b1036a091c935c9fd1d0a22c43f2501ba3be048409184df0f1e14f428c901aa4d321341dc5267935a49844a28e2ea4cb12fc931c1b3044d49864d789ad1d0a247c4a481b524c2382a8efd1df0351498625f8226a4bf1914339525d96fe2de45b98dfb1baa172666685c8a4b71fa43f388e711b14966004800b0311477e8ef84df0f1e04e43e58b7f1bf62de46ea8b73199a1724422922c8b9322d42a586930d2226b415d85d10ba61874064873310b219cc33a863524121b6c591801116b61fbc2e451df908a46ea52fc54b0f1e1f1c5bf8dfb057a07a40f39133057614944e282490496477c74c84bf036611ac1d78a5ea4af1ee46bd5253996a06b226fc4df1af6274492b9253023a479c69e8f1a9e3b30f43db8f1ca4af137c91092530242047409191e7011e35ec4e587510356146449991db1e961e34670524b85c60ef2896cf31225949062e086c0a457072411144dfa456137c73a8123249606a49208d3ca49748ac26f81231af6274433a861d249648ca920c0371c7d137e91584df2482274492ac7af0fb14906929918109be488409085190ea2)) (q (ReplayFast.packedGroup 6 0x2fd416d52c39a062cf495a8195027a314a80bd2c303120ba40729017230230f428d814b032a342c57e8b790b0a16243e687cb0a6614b425c873d0e921e145665017a586062417480e518b214ec80b90150fd235ec3dc89f525a601a4040806f00f24b547bd85870a3248ec2538f611bea2fd4100866f19361a7496852d581ca2bf457f8d0b19ba06543e687cb027204f43be878713fa47c47b0820105aa09841478455099a326a969c0e5033227dc73d8d0b0a32129c2628b791ec2080404887cb17ea326c3be92d1851e0b52961c2e918b245e496188d8a5930cac0bb8ec6a587062407288cb119a34843dc878b13ea1f2c6f98b7f1a062cf40cc819500d202040378079027204fc95c8c530a32144c2838f61159608044c9847b25950ba60c492c311b2225462c8d7b05d2232c4668d2113621ee43c587ef13ea1f2c5bf8b791a062cf49648d0f033220b405c814501f203d46298d290ee2317433a8ecb0c3a200496783b1074e26344a18b54a59f16142c485310a6e12e470552c980d2020403780792572146491d91b525920a72965c26108a94ae62c285890a6214dc25384b91c1643941b88d2906063ada174c18911b24b0c6bd8c5905d21ee495c92cb247619d476588632092191c31d86a10d3a170c2df88010d82003c4c6820d12c6140c966c4fd05b941263c59048a59714ec7bd901d13ee2bec57e8aff01f203a407a8dcd1a1633743b881970f963b2c0a187870b3a001c5878d52a573062446c92c31af60ba43dc89f518b201a404092b90a3248ec33a8ecb053a218c6fa92c984c2133422a52b98312020403488d91af60ba43dc89f518b23dec95c901d15fe191c66e87cd0f961ce43be86751d9646d435085bf099a1b0422a8205258b0b6c27d82d485d3062446c92c318b2460461e8cfb117a052c3f792c51a1e344441687850efe1d2417488f510ee38ba962c14b0a3601a40378079258a1ce43e68b7f1a062cf495a8195258f03a462952c58296146c44a91b50cea3b2c253861d100a16241b58af715fa0c5467b8da51a160fa434781950756174417452c391b206247dd92c1912a28ec3e68b7f141e4b0429d83cd1c7e0dcc17e83eb0296191a960cc2519f54afe1488c9aa57b219c617898ca5771f343e587390f1630ca95ccf7b203a2bfc61992b799ba37e639c87cc96d7382c54382f485d3146c95b8b6b01ea06644fb8a370a6614b455683b9077a0de417482ed1be12dae95b851b20ee2dac0a181971a2228e4685873d0e92373457e92b516162d2c2ea8df8a56f146c83b806f00f22daa83bc13d20ed2dae28d8c531a524ad457f8cdd0f9a1f2c39e874916d61e1447a507781d20ddc83b819496d7146c0038ec518a62dac54192b515f22bec57f8aad137e33743e6873d0f461bb441c8c5d06f20ed417a845b22994ad62c2858908fa14b425c8acaa567001c54752b1839a1152955cfbb11b1442e4bf890122154aa62e78e4ca4bb18f40074c59908a4aac954818918b2488478f8b7f167a1e3c0a38e29032a01a404080e509aa4974957c8d906e24ab617e8646a553062462c922125524aae0c48c5924423c7c5bc8dd516fe2cf43c788d9112a23344d890fb1f4a05240348081010618740ca84d501ca37d433952a99e3e2dcc6668b7f1bf61e3c0a38e290a962adc8a080690102020c0378079057a091407c80e909aa2d6400381e514c6292c1208c9b039e1c7437481fd0896247c12d89ab128e1f02953c7390cdd316662c8f1f16e633345bf8d030a7a1e3c2c3893d254b236444a89ae98b3062462c922ea54704ec074819498b3051c29c918109be28ec3e68d1116fe020c0378a0f1a062cf42c28587032a145c28584ad01ca0f34562837318b1137e0a3851b1e962bf457f8d0b19ba40ec0cb84df0f994a8678f853d1a094a7e5588afc89bf1f2c39e874901d203d4037878918a106260c484df1ca14a7631d88c50bd21aba934c9ad24d226ba94dcce10b113946728808f1946479c69e81a8959317ac56452518f521f6a6d3c55d1ccd137e6d384df238545c63b38eca89bf06248b884df02d64a6c0d4523d9526293a8b8c1891ca2048c0cd81a91a7a49440b644df89be14ec0c4923d1ca2161c8b88af719ee137c29d81890352365409c8d3d02da20ec00888b51ce54a4607f91169b4f06249488e511b4e05ac2ae81a90222048c8f3805700aa3b1c2058993136213fc1ce4da78312394426f8da722e304444228cf49b4f39448b88d95035217f409c816d23821e2c45a86731d96187439c86911b4e1f0a948d291253721140c4811119ea39428b8d1711ca13e5e39f8f96a53306d43a5828ca5230624948816b03514a460c484df247a06a47a4816ca4731cf47c549c5929226aa2e4c63b0c8e16d43394189938a470c2e481891e3648e2941cc5d24fb22bc78c52398b92495c0c4c4df0a7a17240c481210246479c28c922500762bdc57d8d6d19ee369466692390f3a056445a82bd057626bc78c83ed07d638e437a824b048e0de434985e31d2637dc5878b171206001c52982ed24fa12240fe527d898a07a40da8a17158948e68f3808f023a48668ed81aa8313172491c85c9138a0624795851d09be14f426281ad0b0601a40478ca315ee2bec0078d6d19a602dc8df879d02b2486415d4fed81b647f20c4c767237e06b40d4808f1fda) (ReplayFast.packedGroup 6 0x8144f153638a624d8a9b5c7ef1a414da60e68296a6cf38d49b2c00f0396090a9b1c4b715954d864fe92dea6bf0ddc1d94c9d993a0a329aec3c306d532762c182bd094e32729adc38d1c6942866f983f921414d662098454a6af37cc205535594a207f29a9c00718a6292c56581fd129224744d55351879a38fc9a78cc307160be417e8da0a69f3f047e2800ea69b12b42998586a697159c2b684549fbb3f047e283cd001e0e2c7ee534985f20d9a9a3c9011b9d4d1679c93439fb638fc7df83cd05fa003c661838b1b432dc422a410b9b42042a9a0c4d5029242441e6859113a60dcc29588b5057a26bc1f7804b123a1234192923da47a07f299fd2b3064d4cf65458b0ca67725244bf5339801e38d417d8370a66f274c63053358a8e150470552bb93fa34a435e8a4f036a4aea999c14b1a214cc6256932f8a6a161a996c5890b0a12e4256852f1c154cae28d932700de01e499487cd16fe340c96192c725694ca628d932901d227f462991b5256a1e1470653298e7a146c0a581952586342c5bf8afd0f961e1499153278296343c68881970e461e146858afd26454c9607c8519261d4c8e28d874916964ad2990c37307654c7e1218c9b0dfe085298ec7e71e814c6e2c8829704c2132a988c8b50f16437498883eaa633020c6875317835e0a627d4c2bd1f52115298ac9d31ccd4c4e26a8590a6230e9c96d48f7810623da987c14b032a342c57e8b790b1216143e587cd097212b429687851b6247c2986c78d02924032985c77f0f894bbe2ae820125dd4c2664e82bca60f3d7c81d42e9908a0ba2982c6731f8a1912981c52b0b214c060bb855d213e08044c989d305b60a7c13486bf0df2104c02b921ea5ff08143d982daa5ef191c97b81790d4205cc33992fd8b86003a97bd2f70b7e170c97c82d905b6097c97dc201001d4be63d986c0a5ef19cc765869d22be4bd610282daa5df05dc802c99304c23166265859087af0f5c1d983b70a1e21dc6f84b9581ea06622d8c9d9213d15364e9909e865f187433942e983120ba41978c590b622e549558a3b0f9a2de46ea8b7f01463ce45808081200a129c62582251f820f3471f839109fe0794007823f132623643be813902f22254348861d0a99401662c82e9065e16c49778b959cc603940c4808125c2402c3e68b7f01462cf40c8813925ea052c2ae900517294bd68be8189010223649788647094e162c62582fd044a0f2427f92f383ca264a978c8d9255e191c02b92ed85fa0da22d8c2e9065e488462c84d525c24bb403492ef09aa039409581291cc616c4805820116ea326c1208c45035e1b6414281e30e3a091417c86f906ce017416a52ed98b20ba497084d5065e48840c492ed25df3ce484c52ed89aa039409581171cc616c48058e3504022dd45bf8c9b0482311459e81af0db20644142871d0272091437c82d4a5cf4b9c2c852eb92024ba64a489451be14b9e2538c4b044e0984972c1af052d4b8e276825c9a33264c2538d189dab3b543e652d9955a0ef296bc7e90fce239a8dac7490e7a1af22a6c6730cea1b6c6ae432f85d2488462c8189065e03942a680690102135497085b116fe2cf40ca901702720ba426a8c590312052c8da91e911b20dc41b788c5005e04b419f80d10ab2127c4c951b589aa3d8410091b5193609043d992d18db21c722d8c7cd0f961d443be878b1ec205e48da454d865e062407281991a162de43e5854d22021c8c3be8a391b9a334c1748c5920921e1c6bd89d922c21d247b08ad91a0200ec0bc8a4b161e2c146a988d90c8e1fbc2d8801f236a4aee11384b303fe08828dac4d5012208049688c9a8a9b0ba462c81890aba45e44e989d90f16458446691e51ec10cbe1748c5903121534034808109aa4b5c96c832f0f9a1ce46bd91b52576274a8dad1b511b10cbe0c48b7f167a065409c814b09aa23641b8836f0c8e201418183010ce61a7431d800f04020cbc16d855308a94b864ec8e32a5b34b5c0c4854d00f201bc04082e918b203a484f89fd13a6276496c92df8f9a1f2c3a4873d25bb1e1c35e52d985d20624040807900de03a44fe818d09aa01a45bf8a0f25b14b6e5ac8b230f1622d434886351da2222491c52d9907220b446c836f0fca225418a837907d14b5e17481890a9a020426a8c59202f15742c8454d85d206242a690170332440451b8d0b0e722de46bd86750f96274c4ec861d11b21e1c3c08749112a23d441c882d1c5e37141bc887710bd405e174901725ab274c20850178a9a062482480f501d20ba441c882d1af623644ec88950c8e405c3e687cb0e721d2439e87870cea3b2c47a863b0b8634a401d800ea02f03d40748b7f16f22cf46f581970286001c5ac89fd161e2c8c3f2837910ee25145aa861d0c6219cc35d859d1aa515361748c59031245e44e989d9202e2dfc59e854d0331405e174917913a61f2c3c58f9a8a9b03d40748839105a236444a88cd0f161f2c6878b7516e605146638ccd000e27f457787e510ee25144d689a71272247c4be850f0a990ba642282e89faf2c2447a42e98312316417480e5202e04ac08b8e6300763f5c51d87cd22022dfc03c8d03167a4b0c0ca851d0a2a142409e918118a614ec56584ad0b0d3f5e8bc832b02ee23644658d210f720bf44fa836b1be601542098fd6a02f405c46c52d3840216142c4852b094e))) (q (q (ReplayFast.packedGroup 6 0x19d4034861d10c61a444738b41103a207c6818b492191223e29d88950c8e16d45cd861500d2223c3b8939d27363b2c2628b4901ca3d8457b8afb15fa2bfc01d8ccd19a62a6c4df8d0b19ba0894113818f028e04f497b89af135a1f1c48f891d0d921c9c74b52f78f021e1c8a789fd1a521af452786cf25ed223e32385b51736185403480f90a32223c4898f7a9737179c34c8d4923dd223e28c8f7b15ee333457c8aad01f2191c3f7853b112a04e40a393cf279a3c644d789ad123e34fc4268b5b1736223a9e7c64727424e6c8d893a91a914f363c3813d028614647bd8aff19ba03e429d84c31cf601dc9e5c9fd279347c43e653c7957a29f296dc5b51ebe0b640bc81730d4e1a840078615004a19ca7afc5b50d464be434e86110da647ba318cd7b0f72236444a818925b63d7c31853119c2e045412f8297039a08d484c4f5f8f16052c687806d00fe01dc7af819501d21f2c5ba8b7f16f22dcc9e38cc7141e3754666854b26214f1e0748d2901ca1e2c0a593af16ea2dfc5bc8b73198e283c6ea8ccd1e1238ec9888e0b0a56148448082e1097a288c0d7931a8c634b6c17488d90312191c2da863100fe311e0348ef28c630ba446c86470b6a1fbc96d8d7b0f72062462380f90ea21494318818f146e28d46858c45198e33dc5bc8289051a47543a888950f8e4cd671d8e390a4a1d443c087871d3225fc4ce8e73000606f467846318a4a1d4407c8895028e050c09e863127661f1c5ba8b7f16e631140518ccd26694ece29287510f021e1c9d68a6f274918c609e8143028e04e407c889527664f1431886a317d218429e2c7510a562c0422b93bb278a1adc9dc53c58ea21f1c9df8b7515364f129d9c13d0286051c09c875101f21df43c08787068618c62c885ab05b50d0e2958b0108ae0d0a2d5c233045e186a1a1c525068629bc5578beb05120a349e182e3037e0ecc56d837514c609721a1c525153626fc9e28ab917ee16ac4fe8d2916521af431888ff0686250448d89950fca25fc1bc887716aa2fb21a1c4b11c1625241ba897f07ce2fc41a18ab5076516ae54d852505c616ac0df828d14e22ac41eb83b309620dd489bc3791b624eca2d5c2e31536149456d8d0114c62c142d589ed226e2acc5588a7317da0a2412e844b12923a844d4897f10ee3c129e2c525188a2ab46638289051a44dc9e1cd291b56299447f933b04b944de29282e3037e0f5c1d98b4b096244da623c6470b6a1fbc44a8c47273a131c1d6878f0a964f1c6698227142a28d45b9818f0f8e03949dbc7391d95285667b8ccd1ce606e474243ad8c8e16d43f78895075a28543398ecb0d321a74350873922be18443e386ff16fe0b6c5078b3d0a564f1250ac6470fde22540728f61031e2b240bc8a351a1601546668b79276e1f1c29587491d090eb69ce84c70c8e16d43f788950efa1e043c393c30b9219cc765861d0d321a8439c915f0c2a184437f82db05aa14ac12293c71536285401d80010632003c739835100522ae455f8807198e3aa447d818f075a0ebc4c14a15898e4f1c6698225044e2a6c9d6914f01d20ddc50a8abf1ce54f1e55d8a39278b39cc07a818ea78703947b0818f007617ac5648179146e28e46c98055275a187416a8377048a284a9cec6470b6a4e8c7b085c90ce6385c9ce4c478c8e16d43f787b9112a04e40a38143027a311c9da86731d961a6434e873922be184437486ff05b614ac9e093bb275a4efa9e0c13d0286051c3c093ad16ee1f329dac4c70272191c2da87ef112a03947b085eb1592184402a93b5276e14ac580845727764efc54d93ad0dd21adc38f8e85121e2fdc4038aad05be0f5a9dfcbf916ee3a149dec7490f8d4eee35c873d27733a146c6cd8d0f8d4ede4c982db05261a748f753b5898e04e43f7877d0f021e1c16d852b1602115c9d68aaf15764ec452d8a5d153a2f441eb82df05c6201c4fe88fb1282246c1a387e506f20f9a1ebc351105e0c5c1eb53b1a75a2aec5fc84c7044e08949d889fd1a52293c0ff831707ce0de49d9c82f0fc94ec60dc8e97123e26a44178dc4a75b131c6698a9b137e089c112914f13fa34a435e8a4f11fe4bde0ff891f1281453e17181b9229e0d42623c6470b6a4e8c7b085c90ce64bdc70b858b188d4e8e0498ac8a5b70ba46bd87b911b206249d18069275a052c3c592db275f03e43a890e0a5b7052c3c58069112a4ebc03580750f962dd45bf8b7916e6331c5078b3d1baa333478481950d261a4407280e90c3a19d498889fd1a52457c2a38b171c161ba429085e30fc64b6a9d7c4d506e20dbc2c8881f0932239c19f87e9001201847a38312a75b0ba446c86470b6a4e6c30d86150da64eae2f386c0a747062482493a2a66b499494c92911d0a34a499a53a98f66347a9d3c0d105a94e9694c929118a14e8e17488d927420394323939b0e7244040c453a18c8e16d42e48673273f3a049cec6990c294e6e2da91ef1d9646c68d893998c763a029cbc52d0b094e5609c81491be637929c9cf330f954e466f98dc6a71f14dc2c3538d81e6314a9c5ce3f100a497a9c4c37307994e1e1e6938586e60faa9c1c94725121fe44bf5381873e0f329bfc64720623b2a9becf6122b94dee2988acaa6f303e49bbc51907954dd63b8898ea6e74a4c31a53719d2a2d2c89b8d5ea4c712ec931536f94d22ca29b6c2d91326) (ReplayFast.packedGroup 6 0x30f445e88c3137233ec2da8a0d249e0394095851d261d283628d92d3098a3af42c4807500d62bfc9948a0ca5a7146c96986730c8a00345f492c10c36130c0348ebca5a7146c0a580e5032a342c57e8ecd1e964b042e392d28cef073426b46318e7248ec94d462d8a324e4a197c2e90c5a35ec19789d9031218c446c878b112a34844d885b526ee1f2c5bf8b79167a3754988806927164c140348676a7171e2c3e58b7f167a340c2628d0f0b0e16240cc8145027e14dc298851301ea38029bbc2e90c5a0cbc46c8d210b6a35ec0c489d91de601a470b85c709863f149bb8ecb24761dc407c83caa6ef03949bb8114a6031ce46dc525f9bca0174206432f865e18c43c5818905d218b46bd87b911b2225469089b10fde16d498087cb16ea2dfc5bc8b73188a028c59e8dd5199a4c449fc937f24be04ac9c5525f8f164c443a8925ea7f34aac08b8e80a4bf01a493284c7044e08940d881b51d0a12149bf925f01ca398c9fc803b027e34a4705851109da0a229bfc00b001a02aa988c6150c36173437d868b0e3e1874369866ea6030ba49808fc51c2d4c0617488d91a4216d446388950312185430d87cb0e264dfc2fd93110012003498050e78b6e05ec87353ff898201fc1e553fd89a2073423c53fb8a56162c15e81e504810cbe46c86310f160cbc3e550f181aa385a197c2e90c5a34842da889521e218c43c5818916f237549bf93fb027205dc3488f61065d4fee174862d1af61ee431890f11a4216d40c4878b112a4dfc988855d16fe2cf405189b127f6431c03f84c701ca089433981e50c8a037c4c953fb8c5a15741748d210b6a26c49fd86730c8a257407080df0a0a2e429fdc2e90c5a34842da8f61022a025493b86150df6018c14f537f96f237545bf8b3d02923e9430e867301ca4fe2988d3111de543c6318818905d218b46bd87b911b21d44292878b0f922dd466393d301f23114144828d16e633345bc8dd516fe2cf444a8d21118e16d49fc8139029243c4948929903663a14276937ea1e315743a880f90a4a1f245ba8c45051209144c9820121e14fe60c88693270301a4868537f8292051409f8d2914ca382c12e891f128e269a960c5c70c36185438985faa1e31d4407c85250f922dd46228289048a2dfc59e819921e24ebc034855d0272186c30a82d90df217ea318cf9b0c5b18b40c48631147645d446c853b26fe1e2c80a87c901ca2dfc6818b4925814dfe31682e90c6245d429d818911b228ec32393a30b6a2e6c31d869d0d42184430a8be900d23a042628b4915f62bfc6698cdd044a1f1c0f2878f180604ac3b8937e98070b5416d84fb04d12efe45a814b0f1614ec3e48db916fe2de45078d03167a37541f683eb19520654349804f017a004c085462d977e06243c5863114761f2431688d910ca2dfc59e8631079a06240a58b5181ca0652316cbbf0c620ba446c92d71af6062451d88e71012207440f87b9116a052c3c587c916fe2de45078dd50d221874316812b1c7e0f34339867506e616cc2db915f16a20c4420e8db907d637a4034854b040a3d125a8c3cd1dfe3ce40f08b5106de300c7404b5191f2312a316c78b116a052c3e48b791baa1a4434993810c3a01a402186150c3216742d98be900ea1c7c37487770bc619d458780e5000e18b40648b5115b14fd658b85e2a7031e2c45a814b0f922de46ea86910c3a2dfc59e819101ca2f32847c5411f9f252456b4eff8b8e423a6c1c6391b0619bc0958e630bd61abc72e8fce977f0ba431888d90c8e16d40c488bf1dfe35ec51d87b9274618ec34c869d0c2a18440348e171d02131c5df87c716fe37ec0518b3d044e08940c7826f03ca039455b938122aa3b2a5dfc2e90c6223649d1863b0c8e16d434c86151d02385c263861100d21a8434e8d7b0f72062445f88951dfe28ec3c787810f0e4fd40728ecb177e1b4c007877700aa4e029fac18f146e28d451c8c4519ee334c71d822503ca4e0416a824504d2138473253a38c8e16d48f786731cc617ac56493a30c22397436990c327e93bfe0c4813d0286051c09c82e90c6235ec51d88d9112a191c45f87ef0b6a3d7c9fa863b0d32185430880691c2e3a043dc84c71dfe314c69493f90f8e2dfc5b980a3199a089c11281e5270249840d985410a8e2b2a9fcc7810f0e4fe277fc069028e04e4008800f00aa0b54122938101e606c41428eff044d4fe676289fd160a1af42d686c311fe1b0437f93f9270304ac7139380a7f327f435e81b525764fde0518adca7eb19cc6c985eb1cc54fce45a8cf71b4a333434986911bee3b4418d837707d14fc62a589aea7df352433753ed9c5e4fac0fb8e0aa7d738bc6e28e0b123e26aa7bece731efa3a129eeccf727b94fa65ba8b7f198e283c9e98efb1b8a0f941d58980a7cf382c480897ea7cb29fc5fe53e3920237c29f0ccc51482071a9efcb7b15654f7666683eb135a0dcc4a1886ca7b71e1c3c0878f0a4a1d4451b8a35188a331c67b828d05124f4c99a88b1133238bc4bf88ff11e94f6617182e11c014f5e29293d3027a050c9dc93d591620f7462e83b305c6314a9e8c52527a64eec9e853d391fa22244c153d18a4a363493453cd96ea1f1a711c3ed1c4626ba97bc139028e4be4359488f95b606fc5ac463183120ba46bd88d9112a18c44ec853b111e1e2c0a592d7202a039407c87711a1e)) (q (ReplayFast.packedGroup 6 0x2334a0091990d6618ec38483cd05aa40ce1c582689cef0ba449889d70ece14743e787d31c1e35740c489d1046214ec2c28af915ee2bf46228cf71a1639dc8199439829650de45a9386a86b25144288980a067236411882e91262275c3b381891aba383c3e987cf0a3a274429d858515f2311457e8d0b1cee50cc8198646a8670ba43e98e0f0bce2364a18c647281f16d43084e778e720394731866d28020a24106814b048a0b540c7805300be020430b4d5d85d208c473b940f1aba04ac60b919f0fae026ca0fc1cf1dde0b1414c4d5d85d239dc118940f283e3b2c7e88d5d233e16fc7834d5d8e2e357471f541f85d239dc118940f2846045c7318201283e1f448cf809b1dde074c3718df30cde191466189b124bd507e1188e63040239dca01540f8ece383c3e7820528060ffe1e6838d071609a416a83ff047d500e08b8e6302ee0b6c16a856304d139de17482311cee1d9c095942320560f327e8c71b0b66467a73bc2e91262274429d818913ae08c46548af715fa33dc6d28d0b1fa2508c0a588b507d60dcca01819501ca3b2c33a8ca50c3a357434886d51ced500e17482310e36467c3eb809b0b661df45eb866f0b9a187434a4fd191b20ba449889d10a7606244eb8ca915fa342c57b8cf704622254a01814b07d60dcc7e8540385d2383c3e782310c8e4ae442282fd1c7e5006731866b02f217d46c952b98bce16d48b452438b7e503a8b8c9e10fb14136681858084630ba492182311af53b9e4fe81ed1b6108c611888d89beb052429e8d1b9a360652118d04d0312500ca0082e913ae146ca0f8895046201a4040806f00f23b9c4d88d2125722be457b8afd188a35b46d28d0b2862039407c9171031a1d9c6fa88050b8619d426984cd06d6187422a832b0d22003c3be879d0b2d50c60ca81390292505ca078df50b7e134c8cf8df30fa208cc16d54178fa6505a773c8950a76052c96b8f7b15ee2bf467b8d0b07da065418a917106d600dc8964231912a41340c4940328020ba44eb851b283e08c407280f901d203d48b887670b3a19d430e8d151a421fbc7738197146a342c6d28afd0d1e4b3c2e98d289dcf146c0a289fd1a524b3c57c8af715f6331c6668dcd105a181c3f2868510ee25144be8939134d08c617481891dce0f2c0cc89f7136234842538e19146e14ac62090e5188a5084a178171046150be0078e3506060dc2118c23101aa3b2c60b85bf233d08c633a866f01a216fc6fa89930462467aa01d40311b150b639c87671c1e1f4c3e7828d0d5606bc3848eeea85704e40a389e10d61500ea0082e913ae146ca0f8189112a191c466853b1ef62bdc67b940300d250ac8b8818d100a0fb418a836aa85741340c49403010201a4a0082e913ae146c4668f7b15fa342c45f8895283e50ac0ca8147284550ae28d8f7b15ee33dc57c8c450a761ce43b38e0f0fa60a34144895d035e09141218eef19d6134c102857708aa051c9c28504a807500417489d70a3623347bd8af90c8e1fbc44a904d031220b4a0180e501f203a407a91710ece170c33a861d0c76003c01d89fd0fca50a61bc8877128a217aa01d40105d2275c466853b0a36500aa12c4b9095a24f497489a8a8372be46229425094e3864a1044fb85aa0b6c27d941aa84f0dac1b88493067d509657d8cd315f2311439c87671c1e0a2412282d503ca08941025423982e387aa10c7390ece383c3e9828d040a06bc72b541f908a4132a0ec9451301506e16a86ad04d1506649887ad0fba1ea470754178e721d9c707828d035e3bbc0f28ef9040950562e3836ea813251c3948980a5832d64692844ca33f41b43eb50c9928a26b2826d04d0312500417488d91af627444eb851b233e432469088c70b6a45c4960858915fa342ca0480692827276c30d5409a812063a960c4a71c3243949605409827205244ed861b0b8e3a04262858915f23114a038ecb01aa19ba864c8950a763dec0a592d715ee2bf467b8da5199a342c1f683eb062a0ddca04818f00d24324798836b103a0c4c0048cab28231c3c2fd5409862a4b5c0a5889501ca03e407a91710ece19d430e886311ce202440e90c90c1e46244d78695123e013c959d2b30649467ea0082e91af6275c28d89d111b2225482681891d9a2be457e8c451a16467c69089b10b6a45c4a049410a2e3039407c9170a823063c09c8149280e503e765866f281b0354322540b83ca0b52a03c7390ece383c3e987cf05121844122870905a9467e28d8ecd15fa342c57b8cf70a76052c1f6834b031e03d441d8e72a23b467c88e9192a80b276c308504d9af60ba446c86470b6a50149cd8e0f0fa64132a02c18905d22364a0386470b6a3e6ca02940980d23a3c30d540781ca03e43b391a4a80b0ba46bd940113ae146c4e8853b280727dc0c4540185d2470a9fcc71b0fb9487e0348e8f00fe1f743b38e0f0ebe37843828701243e16dc30b53779bc21ea4707911a865f3b3457e8aff1a16337419787cb0f0a4c468da87cc865f4c3c197806d00ee27f2987c0e9245f04fc0ca432f8332065c07480f5028a27f2174c32f05d248ba7c4c17d1f114c164c089830f8e1cb448088ff0dde37fa969c1e501f21d440c787c7055e36fa927c17d1f092e0609c81471f090ba617488d896db2e040cb87b702723e32506c7a315b62db2174c18905d20cbc6bd89d31396) (q (ReplayFast.packedGroup 6 0xf7e946930887af131c09e83d70a82151c1ef83d927b20d4454c8a9f155a33741d983b712f21f1a1ebc4c7251a4094290850f07ae1f1c39e897712e22f2c48f8fd8979726ac5e5894087af2dd45bf8b73155a2a84666883b07ae3a1417188b11bb5409626390250e7a4ecc55693bf11124f4617283bca77f131c812873d27662ab474193d5277e334c4df93ad105e08944a081f112e725cc69f53b397922fdc41d93099d0625a44d5528d8fc222ac1bc894510ee3a145aa8bfaa04b1f1c5ba8b73155a331c66693d31d0a22ac9ea43ff831210f421c858f13a62764072875114b20ffc623c0832201296629287510f1e051c2a590dd2062063c3e38b7516fe31146fd930905190ffe4ec85250ea2062421e858d0872274c07283ff00fe131c25e907b146e28e46858c4519a62de414482250f8e09140f2877d047d12f603f85250ea2050c09e84bd27661f1c5ba8c45155a331c94c93d111564f5a1ffc189087a47a421c89d313b223bc0728a590bd20ffc4248c47204a01b403b928d0a4a1d443e38b75155a331c9e9882f069e31741d9933586ee314a812c8490ea20394812818ea51b01a431c877d1f6644de09690d797d232aa818c751204b4f6c6db4c478c722124292875101ca04e4358877d25f21b0c38c85b30c3601a425e93cd0ea22ab466393d687ff1fb42da8c4707fd29660c488ef227e4be461686b31cba18521ffc5250ea203943f785b507fe15042a384bd031e28dc6858aad198e2de452c880711f625fc4ce87c694b3039416f802f06160ecc22b9136912320bc71744bd8a8e15040a1813d07be0f649ec83b3155e2acc54d8a7319ba0d4414484bd1f2e33c21ffc7ef0a4a1d4407283ff031e28dc51a8c45198e33dc14682891b6e4f6c455933487ff039409c83ff0cd618ec464868597d231da1ffc1390b6a1d448f786b10eee1df436186dd100e0b7c9e685250ea22ab466383bd10ee4f5a0c4c1891af50ba628e88f684631ebc90e87d8831308c4174868511221d9c765818907fd27e60418a5887ff23648188d2083130ba44e889f9116a0624498868511221d9c33a861d07fe1e7429e9025098a161c57b8da51f4940ae86b85e2a04b062411882e912620ffc4e8853d0d0a27e444887671d9619d445a88d9204a378c473881d24224d44815928ca6a31c6c2e38618a04b05245a48af719ee4e1a448c18904620ba449889d113ae0ffc4fc90230d0a23649a8818904620ba449889d113ae0ffc4fc90231a421fbc44a851d0f3a14f42618b491d222be457b88ff0eae331c666897f130649f44a28b851121408e28e81490f3a14f445a8ca915ee35b467b8ccd1df20aec1f583ed1dc626bc02584890492092c1238945123a0e1c5518a4d16b22b6c0fe80750eae46ba4fcc2e913f21d9c342902493f33e6c0c482e912620ffc0a389d10a7a275c65482310d0a27e446c8af719ee225432383eb06e6408c65249f98d0a50cca00468583120ba449883ff13a2275c11880e50256045c73189f92872512c34288d8a89f1d7c3e98eef048211bc0f146858a3a23dc0a4879d0a7a225469087ef289a131434285831d221b1488f544d9c6a0cac17e836aa89750e47cd54498f4a511e04d86c0a88b383c3e785f50d6550e6174893113ae08c4095851d01ca06241ff89d10a7a49de0a38d1a9abb3da457e49f983120ffc6ae814905d227443ce89f91262275c118812b0a3a039429e88d9112a34843f785b524ee1c6c26285831d221d5c88f4d5d9f3627e6174893113ae08c4095851d1cc603940c483ff13a214f40a3858515f22bdc57e8c451ada33dc6d28ccd1a163bb40c7806913f222d43ce81851df20fb41f582bb1dc6079418a8249048e251403383870b9a2a9c34a8b270c6927e61748ac922390ffe1ff89f91aba08c409594389abb27e41ff82311aba50e67659439108a4d42a1cc5b51e0d3576174893113ae14746ae84c503120394a1c926781020f2a342c0810a3a13142c18af715f62bf46668cd31b9a342c416860703221a1493354439d4e2452a20c49109b149de1188e63022e49dc02c8610a87327e4118811707fe0ba4a1c87d70f521b0404d9276a8730ba44ed49f987fe0ba44988d5d098a06244e882310a76161c57b8cf713f204aca1c9024a87f16cc4ed919e93f30ba449881891aba13144e883ff13ae14744fc943f0102356c812c231204950fe11883ff05d227e449881891aba13144e8853b0b0e2bdc67b943928030ba48d288d893f30394a0089f8a87b1bbc47a874528771cbc14454038bd650c4846540185d224c40c48d5d098a274429d858715fa342c11889e10fa21ea40a586c1031e026c0408e778b66186a4fcc2311cc600ec08b80e505d224c44eb851d0312357426289d10a76161c57e8d0b15f6334c57b8cf715f231141ff87d713f2052c45a83ed031e0fac18a80691d1e01d4798836f09b211ec2488495047e091414181b31cee2a3c8ccc811064939de003837f158927e60bc8c0303ca089404089da87ff0ba411887671c1e1f3c73b940107fe35741749199031202043b3893113ae147426281e5044a334c4fc519984620ba43b38e0f0f9e39dca0091990fa6500c1e6838d19860e2c32282690ce631dc8e082d4a80739dc17487d31c1e1c2446c940f1a415006731820d2805466673b82e90f9e383c3b3823102fa) (ReplayFast.packedGroup 6 0x18c0918189086604ac731842f11de03941e289d113ae130c29d851d0b022bf4685876b031e01a4041911c8ed7051c84688450bd50f160318123031210cc73183c5085e039454f89cb0a7621145a485eb15ee2bf46668d0b0ed6063c794c06900fe42723b5c5eb13960624477813925ee3d54357876b0b66410436b86390c2a2634403805712861fb479489aa953f018c0918189086604ac731842f11de0394805851d0f72211476685eb15fa2bfc6858cdd142e063c03486150f8e19a47d04a178272051c78e406383120394031893113a2275c29d851b153e22d4a1c843b0342048408e91e7098600ec2c08af915ee2bec5568cf7204a49ac71d83ed07d638e418d837727b2432c4448e731c5e382c48081bd142d49ae422815102b2039428d853b0986160457c8aad204a2bdc6668c4515f600ec45a9451275a49f477189af123e34fc444896d24d60a329d6c15102b21e443cb883b275a01eca29cc53105e3172a03c0e50cda501aa28c2010e36513ca25cfd10c3550e628d80e5285b14ec0a58d1aa803305c12053d78b9e247434989af266b2cfc5fe512ba66a2b2a7adc14b0a3614ec68d4a9f831223bc7ad843b108a2a7a7adc0631262275c28d89d10a76062447780e5087e3d6ca16943928023d8404893d713c21f443d28f4b0d822bdc0e78d6d22563bbaa1cc53b01ca50ce6ae8ca8a85b3d6c031893113ae146c4e8853b031223bc0728139028e050c09e942b13c2187433586690c721acca118fd916c6161457c8af7155a25dc666883924d63d842fb85f50fae1fb436086c30dae3a1440383dd05be0eca935c1b5036249aaa14ce85264722c462e4f5b80c624c44eb851b13a214ec0c488ef01ca1df47ad932323d24f5ca00c58515fa342c0c78069010244729ebc767182e1f5a991c77d0a7603947b08ca915f22bf46228d0b031e01a488e808127ae4c8a9f6c1e505694f5e07280cf02fe003c01893d70cd6508a9ebd42d0cdd4c8e3588c170cd61f5a7adc77d00c624c44eb851b13a214ec0c488ef01ca04e40a38143027a50ac359861d0cd619a431c8fd9284613140408b630b0a2be457d8c45155a331c4bb8cd3044a07943778f5b1ec21f5c16a82db0bee17d42bd82610fda1b0c36b85710fde201c23d928105be07fc4a387230766292c4bf837512022b127adc1b5036234a4a1e4063831203940318f5b087a067421d812123ce14641a289cb0a761e2c45a8f7b15f22bdc57f8c45155a33dc6668cdd135a26bc93e891f123a34fc42693231c724e943a5873f16964f565f08952a74b14647bd8aff19ba1e2c3e353238f1622d49d2874b0e7e20ec93443458ea214642618ecd15f22bdc57d8aff188a2ab467b8cd319ba4e943e38289048a1df43c6932305aa0b641bb81e5040214ac1f283b3068a08929d2c15902a24c8c3e3539984023bba991c289048a00ec3be87850efe0b549d282009eb7018c0728f5b207b40544e54f5b80c6052c0728f5b032a342c57e8b790f961e143bf93230f993d6e031814b01ca40444e943d7853e1be416d4063831223bc1eb903d13964e649af80e52282018c7ad81951a162bf45bc8f7b0f9614647aa81791ec13d6e09c8143027a3d543e58b7f1a062cf47bd934d0332144c2838f5aa77f01e4694406381ca450429d8063032a342c57e8b791ef6161c3e58519098a1df47b0820102f217dc2fa93be80c703948a0813927661dc47b085f70bea018c9df877d0d2e4be43e5866f16fe16fc68187ed1ef64d3441c882d1092144c2838df0a77f1dc407291410d6218e43f686c1121226344b192cd84c24b329d9c13d028614ec28c8f7b244627dc57f874b0e7e01e466e8d290f961e1c47a5399a07a0f5c0c488ef153e10fc8ce8bd92732397430c86150df21b54360519d8bce3f646a4919ca73338b49cc86aea6c314ec28d8f7b13ee2bf457f806f00f2342c66e8195027a4d82946ca8305e940f61eb818911de1ee481e928d26bf211421d528d8a36039421f84df0f6e4a34359813902f206547b093099a162de461c528d8f6e039494681951a162bf45bc8585187214ac7b0817900c60b6a946c0e50272050c91187511ec2018c02c928d01020b6c961cf4726954a364fb852b05b5488e88087cd00f24b0c5bf503d87ae1ee428d818911de039454f843f261240f45ec87b70f623d2c3608afd0b66342c8928614a07b0f5c3dc818911de2a7c94685eb1fb23d843a892231ec21edc7c28fb320794c260c488ef153e051c5c087b71fb22f62946c3d7031223bc54f843f0efa2f642f58f611fb21ac4067903d9cba04b42db8cab22aa19ba521c0891436290c0038f0f26bd40961bc887707713f662f58f610bce17a40c488ef153e19ac33486390c761fb4360812d190632ac0178bcb8dae201a54fc19d0342479c2f58e2c87af062421c884507ad25de455942887ff40f43e543d787fe3d840c4843d0872274c07283d70f1e051c4bb807f098e41ec51a8a391a1635b46698b79156e089c3e38245035e1ce414d49778bd6024c84e43df8a9643741ef8e7292e723fc36843df91624fb21ebc3ff1ec217ac01d8189087a10e44e989d911de03940bc8f550d5e1acc30e866925f21854361913f00d2131c1eb907b146e28d451c8d0b155a333466989bf16f2089441d87c70e7a0f7c2a38e97123a2504417897712e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x741d94e2d830a14ec0318189087e045c7318e171c5a1e3c808900b19c232a20c2c1851e5f06240eec8450871061687981dd00c606143b881151e5e40c491b8d78830b06140c48439086643cc03191e90e423cbc8a7cd7919f6230c2da86150c361bec2fd4f2f831210e40c280e521e6052c797907aa26f0894110845d036236c456586bd0bb6314a879c063213a062421c8845030a07740c484390866018c07290f323d247ac3b8898f131628fc6bc8261117e258a879c0630e4240466bc86470b6a2e6c30a4185831210e442281849e23453c2ca48e78a0609a22d5c78b02964c620c2c1dd00c616ac3b88f61022a024c4c5818512ae1a120c2c1dd0b561dc4031898f1ec2024c89b814b01ca22d43c588e7030a40ec2a58a351ada33dc6d28ef707da1a4c0f283151e21239e04982011af2239c96b85b3185e245c2688c9a8b5744dc0a581dd031210e4219806301ca065451a8d6d19ee36942d5878d202235e444a8cfb1a2e1a4c2da861d0b9a19bc8b48d48a0231e340a588b50a962adc7d28e3b0d263bdc1f5824b048e1bcc026837921e516ae89b8189086647a46dd8063202215846bc8cfb118616d42d582db0f6a2fa482d45ab8b561652808d13702960394808514fa3e6132a89bc189087207744229136a27f1734355513780c635e4878c64717364ae489f86c0a13b30f46bc503da24e1652818cd790cde22f4322500da5f20b520eec189087221140ee4fa18f6a1b02473c6150cde207443188e69c5b05e471643438f164eba0eec1dd028e0d0c3c680e520190d0e0ee8147031210e4219806301ca0d0c03f84c720f628d451c8cd3044e20ec6bc8eb1912a30f43c7854b14290d0e1a18063273a35e210aceef19d608521a1c189086607740a38343087107760c48439086603940ee8f6100763ac40a581951472342c6698a9b16f23e8403f84c70f961f3411382250f0a1dfc3a491b51d2e453c524844703913e86758814b03ba3e827ecc993051e2fa47774fa19ec2018c0728c831af2457c806878b19f622f492186c09d63062421c81dd1ec205e4716807f1e3a00ec21980631af20eb409e93b49c5b024c93941dd831210cc072852523d21d440ee814b275e06543be878b146e15846228289048a0b646ddc0cf030507760c4843323d210e40ee87211227018c6bc86470b6a186c30a86fb0e3e1b4c8d941dd83ba062421c84330687018c0728d79187a06542928a3720620aae556902483bb04f40a18189086610e403180e51af2225461e86470fde16d45f4861b00d2385c06892db278a1e043a893c50f0e0d0a031c0e50312018c2138423184610a448989d70a3623dc0c48063084e308c48989d70a36108c4e882ab085223bc0728ecd15fa342c0ee87671ec236ec0a483c520f63a3c641920e9b7706244778063084e108c61184290556244c4e889d703ba3d843b389db233e1afc2d990410be2416a0eec51b1d9a2bdc6668d6d01ca07740a4879d0a7a3be41e282bb24fa00fc03b824718a620ec62e8945115226b20eec51b1d9a2bf46858af71ada2be462280e503ba04e472e907b282e36ea0eed1e90a363b3457d8cd315f2311426194071b7601fc39081dd0c3218543e885b7044a04b40f293a683bb47a428d8ecd15f23114a038dbb0e4202cc4ed81dc8e43009405541dda3d232ac30d812d0b6616d40ee80d301a241b4390830f08f237cc20a82dd1046127c19e4dbb8e363f4430d90f10cdd244e0c48063084621140c480630852109c1558c230846039448989cb0f1618b47b08a9f190636ec0a4853d032a336666c8b489b77024c464c17704022322641c0930e2617bc30c48c997d2232254fc07f271518b6261862c922706240318429084e0aac611832f08452326777829f0f7b07346f9432f8a360cba1e2c51b12263b32155c063055606244778423085221141e2476b8312211421145699dda04ec62843c5a23a3974012919b015617aca2289db23c10aae0c480631846108c47782ab139621148ce83c50ee2049c7b0811523c205ec35986af0df219a431c86c10c2a1ef436b80570616201c3f68825126a114c2b4839d08290c2e18584511e4d0f160c4806318460aac2148423108a467447791e9078a1abc0ba8e5d21b604b21e2c18900c6308c1558423108a467433586690c76320c30a42ab8312018c2138c230a3610a421188ef01ca3b3457e8d0b11ee0aac83d818f23da01a47b083c502ea44da1e2c0e50312018c21384230852308c28d88f711de3b3457e8d0b055641ec8f68f610ea2063c0348eb11fb21ac43be922885570aac7b081390312018c61184270a3610a42118ecd15fe337457d8cd315f22ab426187b911de03948f685eb1e3a01fc35986af02761df44dd86690f8e18543a4873d00ae3b7420a82e326410aae0c480630852308c21182ab01064582155c18900c6308c21491e90272109c28d84231d9a2bec54d84c30f7223bc1558069004a04b4055863b01a64a7446486b10cda1ddc36e89bb136a10546dd83150fda0d4416f8806855704e40c488ef1c5a06240318c23084e146c2118ecd15f23114072875105121ee44778fd9249e0aac9144063831203940318123086604ac1e2814b0ed627444eb853b28651dae1e280630246039481e806302460624219812b078a052c07281951a162bf4767842e878b) (ReplayFast.packedGroup 6 0x21dc1d783ab1df638bc3f2835111ea2a640dd908f1dcd268e54e8abd13463bec5a78c5d0fca0d445878c5307460b842ef8a0907ca150477349a391560de44a2887716a9267e51b8a351472342c4bb8cf7137e2de441d87c70f0220bc71788f511fe25044d1899f1ce512f639c8189084e10f421c858f13b210cc03180f914b212f48148bcd0c724042814c14b068512f629280f900fe12f40c78a371a162ab45bc902527b61f1a808cbcd0c763b865f4916c9d5b092429f82ba8e4314948128eed1c9915ee2f78616868b446c6f087a71c1d08c64a2897c824f38bc5e04063824e018c1a282310eca35e461e8cfb117a490c2bd87209ceb01e4629457b9eda1f643ee87a70af508c639082311c5b4d7c0c442318e420d140318e2d046235e2174c4c5079508c6093806301ca0624465814b1e5e06546858afd046210bc174812a8463146c7a58589098a08c2390c0630e4235e250acc5317c231744aa888991fa25f2390c3451c5a049c0318cfb118616d46f087a713b6416a1a2c063024e0d14354c765131e1f6482387dc8d0b1d9488d434580c60d146bc462d80d20f121a2c12700c603940c48895068a10f421a8429087604841a488451bc10d2628c853b0986160457c8aad204a2bdc6668c450efa26bc78c891f1a7e222456443458c5a0d1479787210a36147409543458c5a0d1444a812700c606246f083490d0a308c095902320da026c3af89dc8d0b049c03191e90ece446a1a4c12700c637843be80e5031210cc21c842726ee487c1a4814b0a961d9c0c7883b0fba28d451c871b19a6131c50a82268c5b0d143428189024e018c31686a90fb21d9c8f488f7908a10ba342c647024e17ac2da9404868b398c7b08525068a1a14797872181ca062447b942d08450d26093806326ee1e741a44685868a3d847318895024e018c07281891bc21df41a486850846231c69085b521ea1c8430d94110c291a16292814b0a7610fc7bd90dd15f22bdc57e8c45198e33dc6668d0b07da26b44d78f191592063c4a3891f123a2224020832524de3b821a4c525024e018c07281890872109c9bb921f0296152c0c790dd105e20ec51b8a350fca31145568d6d19ee33347768ef71e1238ec1f583ed219639cc74289af0dea3a646d883a5069206fc51143459ec2398c2928895024e018c07288cd0c8e1fbc1a286850a763dec57c8af715f62bf46228aad199a334c685902515921df452191430fb12b2674289ad135e3c643ab8949123e1f9414681c11b61290e29d80811d5a131493c8225031e06d4a1e89138286223e09e8d288d0b049c0c4864703ba0d12316d197236e465c3ec8e750df6383a1a2cf611cc616d4a098e5d004a04b431d91ef1c1e09fe3d28d1e830b08340334127830a0624093843b23ce04440d0806304fe21146bc8cfb187a16d430a85ef1a9240c213fc189024e10ec4228189024e10a421e818500c6048421a85190876130c2c48af7199a0684808878b1dc64e944a1819d8e72262a0c2c189024e10ec4228127031206848f3843d024210ec0ce8429086a018c0728345159235e2093c12700c609fc0c281271ec2018c6bc8189084e308c21188cd1a42211454f85b501263bca0c2c1850312049c61184270846018c316878b04ff232c6bc4185824e2334521412780c606240c2827f111e04ac0938f61087e244c34290f30ee203940a581951a162de457e8a39137e4d3498687cb0efa1e143bf919d0a26141c4c7898b1b6223ec7fe8959178a1af436186c1041a40a48eec941105a249a814c4a7098a02447a3902906d946762c285890a56129c2628091040208fc8cdc28f193543ce13f81851226223c995812a8d0b06140728913029606546858afd146a3334447812b00c622d434249139c5a223c072812b04fe06149b087711ec2018c8a0898f131635e40bc88bf0c8e242497c86c112c60834966488f830a0624489888f264a10ba6e9c14b26120652489c063213a0614031888f190a146413f80e50a764ecc68d488f908a09fe0c2806301ca062413f812b1ec210fc04a8d79112a2b240a58195146a342c6d28ccd15fa1a1467d85b50c2a17342f7868f22be187433746858a761e2c7bd89ad0a3648ec4a1898a84ff062413f842f23d20394447901500c6453c6bc80691d0233ec06a85b50cde1ce4999427f81ca061444786850296065451c8cd300fe13049ff910104fe089a342c88f029606240c280e5032a342c57e80630d0a10fc28c91e90b8e3dec8a74685911e039480a81171c2e018c6bc88bd0d09223e03181851c5a14ec4478dd3190a14647bd8af71ada2be462280e51af2191c9cd873925220a340d98913028e1e3c805c2bd03ce4772489c1851c5a14ec4478dd300c635e448990111cba4f3a489c18500c638b429d888f1ba6321428c8f7b15f231140728d790c8e4e6c39c828d0fde225494c8aff19ba2bf46858913098a3a447cb80691d021e1c0c780b70286325a6e9c06301ca062421f84c100fe398c2c385eb15fa342c0c781391ba635e43238ac91ebe015427d4e2d987a290e0318d78911f06140318e2d190a14642e390110ea203947bd8af9188a0a341448aff19ba2bf46858af719ee331c556853b1af222547cb87c70f1e1e1c447818f07da0fac00a804106ee290c0e093c2911f050c09e888f14c6097422483752786)) (q (ReplayFast.packedGroup 6 0x263c4008990a28711444b1898aa1eb01bc879c143032d43c61d6826d00c6062476586751af218ec32385b50b86003c01d90f1108a10bc28d93611ef603a407a8aff13fa337496f50f1875a018c76586471e5e16d2873c205196a38b612f82d4875b09b41d685c99c5a17225bdc8951af117266bc80630c8e17242da86730d3218544cac08f23790eb61d68d490ee21ce40c48b7b108a265421c4b7b84da35e42f3826d1d62018c32390f10b9216d426386730c221a7435086ff21ce14ec2c38c0315fe1e3c5bd50e784da3ac40c4843301f213ec3c781470f8e343483d43ad875a265629d8a98875b3cbc39c826d075a35e429d818904da3ac45a48aff19ba2bec4df8cd315ee333467b8af9198e10fc2618063112a191c2e493a30fde16d434c86150f8e01a470b87870f1e08944178f25123e265449c897f12f6145c2858db115961f94528885103fe050c1f54f25928243044d44eb180c64e846bc43ad84da0eb46bc45f3964e31721d6c189087210cc39c80630c8e17243f785b50ce61a6430a861100d2385c36984c70eee1b0437486ff0be61f1c5bf8b730146089c1d681471d610eb603185c90312191c2da86730d32185470b80690d421a743f78895087210cc1d682db028604f429593bb276117ce03185c90312191c2da86730d32185470b8069087210cc3c793c1075916fe2f986c10b8216fc792800ea11f130479a508ba5f21ac254fc67321ce2a7a823c17b001d407e007808f23f93ebe0d28eef039634f27aac5ef011e18625dfc8b50f1614ec0a58bbf0e7219d430e8691168237546818bfb0b0a25c47714bbf8f162efc3e4851b16fe340c7bd4f2783963bba6c1c94704962d1a5e6c78f028e36e25c5c1630c762a7e5e68b8a94bf17a42f5800f0b6e360c3f683090eee232636e8806897b18ec33983438db61b02136c18911de018c1a187b9097a108c6118429108a130c8e8826d0f162a7c3188ecb0cea16dc2da8a5f1c2e003c64187cb16fe340c5a485890a7a14644644a5f8f1618c406d80df0d822fa4818861900d24de47218db50f7b1ef49b6426da3a6179c2fb892f0c623b2c61985b70b6a1fb4007833702f609b4359492f8f1e05f47aa45f782ea454225ec343031212f42fb843b09863d22370c6e1196a06949208d3c8dc3459c8bb45f7897a0d0c29d818900c63d6454c901e897b062452f935f14be0d0c29d87b9031223bc0318a9911ee19d431d8c331d9614ec21f85f70d7e17cc25e86e1001e00d474d8dc886630cc449788249d37146449ac0f91a351b8629d803b0bea343c3e5807916fe340c59e8585269a0654283851301d238022fac78f02f23d522f9c5f30bea4bf43f645f78d8217042df86e1001e1fb419985f7104a24d42298f269533062439c87cd16fe340c2c28b49247610ba52fc3430a761ee40c488ef00c6474452f86750c3a2a643c588b51eb210d421d86c10dd23a6c923815915ee35b467b8da5199a0aec15e83eb07da38e434a8ee324fa1cd4025885b0bc6254c5a68b0e9d37474433a8ecb0b6e16d454c86c11a7a40c445a878b0a762d2457b8ccd1dc626bc4a189191f5e3a6c322800f0fd6023c106833b00cd3a6e006863d06723a6a7d7c44f1f5d40c62f685ef24ba1fb2814cd3d04020b527acc8b50f1614ec80a814b0d222d045078d0307d616145a483a7085d2a6676585b50b6e19d48e8853b1866474c31d85e7001e320c262858715ee2bec57e8d6d19a6342c7ac8fcf00fe2a64113818f04de386c97c908a9f9f179c8ed808f0d661be430c4f598b6a1fb45ec833304d9297e1a1853b03121ce452f878b1eb233862178ce116913d6652f878b06861ce491d8e2399c23dea58fccab1a79297e1a187b91a921dc439c818900c6474429d88ef14be10bc5a48aff19ba47542f392f90d661aac0b981790cce18e400786110c2a00a437f83cf07e213e427f823e94bf179c39c923b1ef62bf457f8d0b19ba297c7ac87c694bf179c21f84bd01f22f640c786f9075f01a430c4343831210e4422818900c60ebc33a8ecb084e10f421c89d9086623bc2d985b70b6a2a6452f878b06860a7406f800f0d8236146414a5f831223bc21e842700c60ebc33a8ecb0b6616d454c85b70b1a2764219863b001e1b046418b1f14be372414e81e108a209aa58fd2f902f2083416d4a99829612f431c85e90fd90ebe0c48439108a0eba25ec14b25ed0f7e2a083750a1e3f3a1d7c73903121634213843d0872163c4ec843311de018c25e915f0dd20ebc0a38a990bce296437c86110c3216742da866700d22e2c8e080b701ae0a5c0d78b1f01ea1e3c2a590dd0f8e2dd45bf8b731c4625cc5078dfb199a22c49f482bd1076143c29083dea02325244a38acc9c472dfc5b98a0f199a4f7471187ec963f051c3c79050953b251c4d54a99828e1e3c2a590dd1a1e1f24036807716e620ec9f94a598bce1acc35580db02fe199c0298614875f457c1d7877d0f661be4380814b0c3228260348d0e9347150493643afa2be0ebc3c5814b1b0a267e3898b1e875f457c374876d0e72179c35986ab25ee05cc0bc861d0cce003c30a91690022009c03484c7052e09144cf907b01d20ebc2878521076220bc41d89a314b62de45f682250f8e3b9c3c087e50d7a251447f897a875f131c417883b1346296c5bc8bed044a089c3e393050f02) (ReplayFast.packedGroup 6 0x337411387cb035e1e348b646e183121c4c21e84350a3610ec1368c3d117a33ec465806322b643c433a8ecb248618742e192350dc205647a58dd91a2d1b8637087b521cd43c639c90f0a1cf34f487381a4a2b70624389843d086a456c21d52358efa1e3469e81a5196a037c3609229840a0b528adc75121e3146c797cd351d991c4e19c826d119630f419b90f1031118f62968aca875b080411f43399e5e0cde136833911960cdc4e58d78866f062419c842704da232c2148c230846018c1978a9f0c7218ec1d68ecb0b6616dc2da85bf0d82003c3f68337125220921d6c26d03120ce421384291846146c21188cb1d9a2bfc66e832f00c62a7c31c863b1dc201fc57e8d0b09862bec669822525a626fc318915f0bce3e24157907b01ea03a441789e8867309b431e89cb03121c4c21d843506720eb40318d79112a33ec45e87ef13ce16d439c87711a9248ec33986451502308406f80a5098a3adc505857f15f22bdc6228cf7252239cc0ac87b505a93ade38486ff0c2118f61d681890e2610ec19c80631d6e18f433a8ecb0b6e456c0ac85390f1a491c907caf71ada0aec8f0c2450539456e69e81a5011e003c06f829c8c7b0eb40c487130876130c21a83390c7a1e343184faf916638ba31eceb722be0eb40c487130876130c21a851b0672018c7d78ecd15f6334c31e85b71a7a0694034808f22b6478231ec71306720eb40318673241e18f44ca8a819502186a907c1890876130c21a8063184219140d280df00d247827d7c0a517d208147d751e18c6208943be878d28153ade1d681890e2610d428d843b0672018c3a891e10f1a3adc76585b71e6e337a75bd1e1246a3ada8f0c51b1d9a2bfc66e914f8ea21f1a66fcd3d19bd3ade28d8ecd15f6334c261877d0f1a1ddc2d986d30ce6416c30d87eb00d202940cf8645044a037ca054cdf814a0692461c0e727951c4e136871313960ce40a580631af233ec2da88c31d952e2e26293928e270eb419c814b04da018c0c48eb70cea3b2c2d985b70b6a2e2c66f8713085e36148a78e0d248d453e7d0914e8e271b0428d9031264e1f2c0348b7f0c32340c38991bd898a162266fc189075a0ce41368b8b00c61df43c6878519be10bc8de914f8d82320c8ad914ea37b130c0a5807f2006065c75e91b51a16145c2858afd1f9f4d346d84cdf8a361b04818932700d21864389806b00ea4ca479b4b8b82962e2c3c28c3919be478275bc3ad0672052c13681890e7246f46dc87c900d22dfc6818b3d032a004c8f0915f1f9e10bc801806d248e0814641871302163c9c75b4fcf8a363d2c3da8fcea3c314749d78ecd085d46f639c83ad0672052c136806303121df43c687851716457c7e7842f20060814389914f052245de12f91559c2e3bba8a7c205047e4da49a5500380fe34427e7c739087e146c79b85c7040a1c4c6918dd385223bba691cc09269608fa5c5c51d1ba603e407380f3085e130c7668ebd15fe01b466e8a5f93fa4c42461c73904da018c0c488ef19f622f42da86730c8a00348a780691a210ce61d6826d187a0ce46bc89cb04da30f40318b8b11863b2c2d985b70d823f3c00748c3831210ec261843511861df431848c384da0624461915f0bce348c7c68667033e1852461c06304da30f45c5818911863e342f58777001e1b4c6518caa9187067c801433984da30f46bc89cb04da30f403183390cea3b2c619863b0b6616dc2da85bf0d82003c3f687b11252209402e8f8c867309b403183390f621b042d986d307e319cc34b8610867309b461e806311860ce47408bd90bce17ac8af800f22aa32aa19cc06304da30f446183ad031210fc52f915f0eda29642f38d231f1a199c31c81790c2a184400780290dfa0fc43f688250672114c2b6896113910fc6403891508a20fc252fc26d187a297c35586670eee1b4c30848c38c7612f452c8fb2875b062421e83ad0296230a87cce470e062702461c3ad031210f421c826d13a6018c6bc8cfb117a230c2da86730c8a3084005800d01be453c055806917d2184482d87090e0243e416a43ad84da274c84e426d83120eb4211884500c606241d691770f16109c611842304da130c3188ecb0b6a34846bc51b781ea314a8bbc3ad119a09b46bc516da2ee19122e4c15706320fb22d5c1af22ed0eb60c485ab087610d421e83ad04da172286fc1a51d9616dc69e45c98b9214ec3c58b4915ee3334771894313161e2c26186308b93130c29d88b50f16146c2c08aff19ba17227acc1391ce51726261883b277a3a422d5c3ad02961e2c0c485ab0b9240547ac901d108a3d2468780bf08b210bc256807900de314c670c507159517262d583ad02961e2c0c49319087116ae2d583ad02961e2c03181890b9214ec7ac861d0cea1ce486f8ce08b9316ac1d6814b116a1e2c1368063031210cc21c85c900fe45b28ced16312c545b68e890df1d9619d42da861d0d222d0459e819501f2456448b898ea1bf1ce43b887c901f2437a2e4c3ad029622d43c58063032e36e451a87391b4a40822d5c3ad031217242d590f1a65623da2d5c5ab087117261d6814b116a1e2c03185c90cea18743488bbf9b4a2dcc3e545c983120eb40a58063177e10e445a878b0b9137f66fe84548b931ce468787c900d201fc5bc8be91baa18642e68692875b0eb4136915121e217228a8c0631d96))) (q (q (ReplayFast.packedGroup 6 0x275c4e883310e420624605826d13ae1c84031836503123b2c2da85b70b6619d44e883310b86308c07c88771fa21c6c0a483c500d2186481886c090ef03e428e93fe8ed714747668afb19a6130c9318227036a06c4748875b98a614dc9bd45c38a3a3b3457e8d0b15f6334c57b8ccd19ee130c0a5853b116a1dac26f85c91fa201fc0c780e701e634a4527883b044a49841efc6ef03fd0cc61ef872106ca21dc1989151031210bc28d826d0846345c8b88f4b15fa342c57d8cd315ee33dc6b68af9198e14e40a380631d9624d484e8d79098a0204113840f044a22540c781e703d20fac07a80e904de0eac69482bb1d422da43ca86c90eb50f7e390836510ee0cc48a88189085e146c13684231a2e45c47a58afd1a16051c07c818f01023db2198c36510ee345c0c4842f08461c84136806313a2275c33a8ecb0a76146c30e8331028e3dec57c8afb15fa25dc6698d0b1d3624d470c8081044a20e40c781e701ea03a4629927e866309b40318365031219d46198ecb0c7616fc30e872110ee108c4e8853b13ae23bc68b842f13c2508c84686b31c3202045b1800f0272161c0d78011232a170c57c8afb15fa1fb44bb8cd31a16202419882251072063c3f280f901d209bc1ef82991dce098422b84549a2f09b403191a6926b305c3eb87a51f621b0243bc36500c609b443b884523b121de136806306ca062433a863b18663b2c47788450b7e463c4ed919318ee014c61643658e4209b40c4876706ca24d40a48877084610bc29c8e9a90ef0d9449a814904da383c37487210ece1d9428e873903123b3457c8af715fa31146638ccd1a16345c61180f927a641ec1e28eed05120a340368077048e1c4c5218c53130614f43ce88772505345e1b2893502921c8429c89f904da383c0c487210eca1d9c1b289350ed61e9c6c14a43998e31147768289051a0924123871318a6260c4bf8be11aa124d61b2826d0e421d9c3b2851d0312345c211842f028e14e449a43f784da0fdc707436586ca1c8413687670eca147470781890f52290c81184c50b122bf46858dd9084610bc0a580f9031e02046f04dd983121c8413687650ece14747078365204613142c48afd1a1637647ad8c22a0471ea490d4f5b81f2431a758c70b05b9376639084c3148609b43b387650a3a40bc1368e0f0f52360e1b28de094870d9484e83651a2e3ac41368767031210bc2118e0f0f521c843b2851d0e723dec57c8cc727a62dec28e80f91ef62be4556902515fa342c57d8cd315ee3334622853b1592290c90d4d1784da383c1b2884507ed29666c9862d82f2455a1fbc26d13b6179ca188d7886cb1c8413687670eca147439c818913a21f4c1b280a915f22bdc57e8c451ada342c1fb8d171df205240f2876b184603e43168ef08ed710fc81143f7831209b43b389d10e420d9429e87cf11de383c3b5814707ee3a6c217476b84da1f4c0c488ef1c1e018c3b585e7232644742fb91c10c210fde4228a5886cb1c8413687670eca14740c483651a2e130c1fb80831d7a4de46114d1784da27443b387650e420624605c423085e03e47ad43f786ca09b43e787d313a2062439087670eca147470787391d9a2be46228c0b184603e4144824507ee083410287091d6e18642db80aa87ef08fc1fb82d498171d9c3b2851d1d9a2bf46858af719ee2be466387390a7622d40a583eb07da50d468b807f235e063c0738c0a9a2f383c3b3820516da01a470b818f016e03cc605c83b1df52db63e987671956513a1b2c26d0f9e1f4c4e887210ece1d9428e8e0f03122db43b5853b181616142178af915fa03e46228d0b06ca02040c7813928350d963b38739051a06bc3e98e0f040a50841b28eee981709b470787d30f9e21145b6c18911de09b4a0185e7185a1842390c18908721c84422826d12620d1245ec7ab0fb11c86390826d1262018c45e8b6d1d961f743ec9211196d2db6390826d1262018ca0c87d9181641b245ec721031210e442288bc95331d1447bc7951b0522f6136893100c64762390c189087209b44988721108a0d12390c189086609b42138439126222f4422814b116a1d9470786e90ece03e439c9377243e1e742a58721031e437441d882f146a31746b68cf714a20af471d85c903f922f613687651c1e1ba40c484330ece1ce4213843912624514390884526ed1c8603f80f90a4a152c0a391af20f628dc51a8c45155a331c67b828d27a606d473988b10e411c4e36784691b550cde00f8d2a84db0cdc0c4826d26bd1b863bf873f0f89137e299831707d90ce62898e0a84db137c13689cb1af20cdc13684df139642740318189119633ec19c8845085e4c943b8898f10023b2a26fc4df031210ec422833689bf0cdc0c484df067223dc19b8189065e4cac211424d9b56093469544df866e1b841368063031235e44e988bd0a36211426f84230102131438985890cea3b2c6198afd15fe18ec2df8d0b16d922f619b88f70311137e13686e11af2274c19b80630312146c422842309be1edc38986751d9630cc31d8e350b7e3e340bc800f0b86170401a87ed0d8224a4102882506b2326a389c26d13a60cdc39c8a990f9a14b42998b7f1a062cf42c490f50972488c70580f501d234a2370c33704da018c0c488bd187a1c4c21e84350876146c37080850982423c2c487390ea22bec57f867519a6) (ReplayFast.packedGroup 6 0xeb40b98e1726c9335e47f8b4a99a303f43bc8739027204f40a18be91bb20b643be92f90d861b6c36f861b0c220a5c70b85e90d2e034c3f6886d1092250c15084e1107633444588c5d18a60b8c66b4cd1911a1f0c5b98cd1199a4f6448f89a69bb30a4412f8e1704850b5e03180fd13b21de41a4873911b2163c2c68be91bb20b5c3be92f90b7230b630d806920a10b5e3f482d7185a08040b9800f1c2e16f430d4dd98fd21fbc07e87790e7204e4616877d25f21b0c2dc86dd100e0b7c66bc88d19ae0f749ef83b699af22343e18cd196ea2dcc5568ccd076e0f647424c2d85b21ac412f86428693018c4ec87790e72225447788bf0c8e1fbc1a4878f028e152c3e48b7f16e6283c6fd8b3d199a0aec15e89ad1d0a26bc4d18945128e1adc48d891f16b62d3c5318a4b151e096c00280eb018e07f40c883ef00fe0c921a4c779190e1ce41a487cd16ea2dfc5968b3d12ee2d8c47c82fd1c7e3f84605c5eb012a186247cc7cd16fe028c263807f044e44040d780e5052e23e484483cc96c7223407e904b0cca01a42ce861a92ef1b4c38f43498ef21bc41a4897702f205cc7f08e3f0612003a4bbcbe90ed60b6416a8b0104020734390cfe1052d0d26390834901fa1bc43bc87ef0e722fa43b58977032601a430d8619205a200435393fd16020b624bbc88d112a28dc51a8aad165a33dc82e90610cca38ec6d8859d0c221a9c16c852b07da0fac18d83790fc912c62588317123e2b1a1a4c6f1112a0d24390c4d50b8e0dc45f4902c8de34be43518be90b7218421a4c1390ef22fa43b582d505b20794295858b1602073414b82431ca603546c985cd0e4201a409c82d91602115c29582d503ca050c09e80fd0fde1ce41a486f10d724ee23b5c2930522098498d84cb0586395a1a4c7870f02050c09e813901fa0b5416c81e50a562c0422b834909620c5c48f904b1d522b42390c91d0f0e1bdc5fe89ae8de30d242588317123e28945638bc717f220bc7924349911a0d242878acb1c164f646298b4b0b4e199459a8ab5076e0de444843499d422fc455a83bd20c24f62198c0f3222d09b63be87d88313305c3ed406383120cc421d884504da018c1a4911a87ef067c38a87dc8693018c0c48331087a10ec214843504da1ce43b287670ebe48ec1fb819f0a7248940ac8af915ee31146638cf727a60d249488b7b1ce503b6076824705110d2639c923b0eca1d9c3af819f244a2be466393d315ee33dc0ac8539243a378445a834901fe39ca0cfd06d1bc1018e0c48331087a10ec2618429086a09b403188ef13a2275c29d851b0b022be457b8cf71b4a33340cf87670cea3b2c30e943f0b6e25dc41d8721116a33443ce85c9135e49f434a891d1bed067e0c48331087a10a413689d10a7610ec261843513ae146c2c08af719ee23bc031819f1d9616dc3788721116a20ec3b5806900f63d640d2476b83120cc4214826d13a2018c477819f1d9616dc39088b50de2275c21e853b0876130c21a851b0b0216cc2ce8afb19a62bdc6b68aff0ed61f5c3be834920da03fc6688cd7252d1dae0c48331085209b44e8806311de067c76585b70e4222d4378843d0a7610ec261843513ae146c2c08afb19a62bdc67b860f044e20ec0d281b11eb11c868ed91928de309b40318ecb0b6e16cc33a80a50e363fb40d2419f84da0cc40c486f11c1e1f4c7aa86e9087a10d44eb851b0852274429d843b0986160457c8cc70e724f4c3e7875f15f6334c57b8cf7188a23bc031819f0b6e003c05b8365116a17249488e73027205640d280690ed61e4495d46f18fa6383c0528b6d0b871c2430c43658bce30b20cfc67315023adc30880a51946067c2f39291203e22d406f8e7302b20b52198c26d06ca1bc42e18331240a2d8a198c189181610bc21185c304da1c84378833106ca3db445a853b029613140408d5b1cf60e9c6bf4d5194a207fa605c8450b870624390833104da1bc42e18423085e302c1b28d1527f2360c6a84a15a04a41841dc83771429360e2628539029622d43ce858715ee35b467b8ccd1df20aec71c83ed07d63b8c93e81e703d20ddc39a8d17864a096c6b98a9498171bc41b28063181606242e1842f01f21c8428c83310846052c13686f106ca3dec57e8d0b031e01a44ee45c38e420cc413686f106ca170c68a93f91a2e35469018b629a2f01fc0a484c30a7a1e745a48af715f62bf46b68cd31a160aec83d826f044d345683787d910ef1c5483645c38de209b434281890e42170c611826d0de20d9443b93f896c70d940318eca8b8709b439086f106620d9403181891d9619d430e8d150a76170c5a4943f16c62bdc3ce898b199a250c7714d1580c6302e1368935a4063b2a2e1c5b50b66170c4c58867131e450c48b46f186620d94390826d00c606244e889d70cea18743788935084610bc28d88b5029634547bd8af71b4a180c3474935908a1bc6136806306ca062433a861d1d96275c4e883310e4224d4211842f029614ec45a851b287e3d2c3ce8af71ada33dc6d28ccd1df20fb434a927d135e012c24483250de240aa5b4c05b001d24d649a826d00c60d940c48ecb0cea18744eb89d106621c845b18c23287e1e740a4853d0a36483c7664b63829614ec45a943f248e1e7457b8d6d19ee36946668e710b920fac34a89af1dc6268c93e80c70de2251c80d493584da)) (q (ReplayFast.packedGroup 6 0x20fc30b4d6982d6085c02a81aa9727084c16d4555908235a420c855d1726155420c855d081645cc6b2832d0656003c84487ed10c23d346fe508985fa0f222aac41905f60f242ae82fb202e00948448d65200a00b41c58cc307fa11543f6890b0aa9422620c8fdf0815405e20c8e3e9ad305dc0b8800f108235a2802c32d08320daa743c06906d535a617d84191c7e0f2401283fb1fbd320e41f8f228ef327547334555a722312c2aa476b8a7a2d222c6d2f917d21b6c36f861b0c2216343528591045e401214ac76b05ae018c39c842713b2321c3bc829501021f345ba8b7f165a028c59e84a113c620b46418d69029221140c880e5255535a6040855d0b22129c11281e51c4e21146254c83911a03f40c8814521050a5616b806313b2321c3de87790ed6109c6418d691fb6211414a4d698e721e2c3e18b791baa2dfc59e8b75165a223407e86650b42167c6b190170292064476d806f115e420a6b1c84509a9320e3b584a0852b135495582951ca51dae16b80630e721dac3dc853b0f9a30a45bf8a0f1a0637ec59e8b490b0e4d342c290f5094e12e4616842f111e1dbc7df86c10dd2358c641814b116a40541f580e52711320e64180691a31358e3c78147156e0af42738e869a334be41028f551936003c148817905a9320e39c8e291a224be410281391eaa0b5471a92be911f43d407d8509111e0662616d0f501fa412c283888f832a01e44478e0a8ed70b5c03187390ed602043e68b7f16f22cf46ea8c2d0f16052c45a86910d2620b40c886210c46174c07b88391bb530b639c806305ae1dac3e68b791bd62dfc59e80a31bf60204616878f028e152c6b18ab7057a0644899826f03ce03dc07582271a5227f425f8b171c1635a46a94c2d8e72018c16b89d90ef2320c219876b108a1f345bf8b3d0146020446c843300c622fc32382fd1c820f2471f819101a63f841498139073e4bc42a98d188ed7018c4ec8779190610cc16b8c870f7a1ce4844878b029622d43e18b7f16f22dcc5078dfb167a375466686930ba2211426a85910ed64fec9a080911fc11dae3b58c2ca113320c21982d711b2018c4ec87790866321c3de8739112a22fc32387ef21121e3c0a3854b1e3e2dd45bf8b731bf62cf46668ab7057a3a140f2859f12e606bc13791251ddd42263b58c2d0b16132c7b292f912ba1b7436d86df0a0a201c1e182969ecb08fc1d6822b0e41320e4ec82d700c61ce444680fd1eca320c82bc08122013d963c5814b116a1f0c5ba8b7f16f22cb459e8dd50cca064c300869299070b5c0ee82d7190623627adc7810f0e2d2a641c06313b21de439c9057190e1ef44778647118a211426a8591160215641808c09130b3d941b447bd8da61c7216bc0630e720b5c7ad87b9130a1ef43e68b7f1a062cf46418c23205e233469090890ede462c36086e922860bf474090e6a2871f345bf80a31a06131403f90031692089c1128f37028a1184744508981f6422417e83c91c7e201c1c68031025d320e03187cd16fe2cf407e90c71e6e30a488084230a0e144c29b806b00ea236456588cd261e314a3decf5b0f720b5c39c87bd1846450c3b7918b17d21b0470b88d90c36320c69085bd001d45466118f9aa287308c03180fb205e2334690878b0f922dfc6818b3d2112171c878c2fd21cf0f24846c3fd06d542262618b490b1206540cc85370a62145409f814500ee3802817cc2311b1407e017812e8f7b018c39c80fd203e1e2c3e4905516ea2dfc0348c451a062cf40ca930f027205240a2902f0ede2fa436082051dde0a443de502f8a324b3c14680151a5140ae1028f26a03f2334031873911b2108c7d8876f17d21b042f3892f0c323fb603490549f63130c7bec5191e693d6e16b8063084e27646438f5b12ee3e6c21388d9118e0d0c82d4f5b80c627643bc8c8705ae3df42138f9b0f163f6c70b873911b222544638d211eb605243e48b791baa1a4c2e68615100a0f241c5840118b13df64ec82d70942018c07e8779190e109c46c88c71a4243dc7adcbe90aba1dac82d936d0b7a3d660b8916a8943109c7cd42d780c61ce416b87b90a7630a42508f590f16052c45a87c91b722dfc0348a0f1a060fb45a48587062a10bc81c4f5980c61ce429d8c29094234d47924f5582e638b2792cb490b0e10bc2e384a7255d30a62628d36894303f480a873920ae14ec5f48a6d0ede1b0497c85e7040a1c348b48ac10c321f9c402806911c212846148e7a94db14ec1a4c5191b110b5e031873913b21de416b8b83116a052c3c58c87069210cc46c92d714da25dc3e58b791baa1a4c2e68ac10db618425c1c8b502961e2c2a587c916fe2de45b98dfb1baa333477b82bb1f4a1a4c4d189af0de6013430f86231236406a536c77917d21dac616858b09aa2e0c9b68fe1024a3974100805f14d90d2603189d906920b5a72ac0cf1b76002409843498f161ce40a588b5111a03f41a487c29bb33a147be8bff00ee39521a4cb7516fe2de45968b3d1baa19940c986930b3a4e0216bc06313b21ce41a48dd905ae415c6684dd980c6321c39c89770f9a2dd45bf8b2d167a018c46c8b6308650b5e1a482d719a310cc46c4c2d8b222c040e682970226394a2c6c58b05a2395a16bc2d700c603f44ec83490e7223642c784390b1a33446ec877d25f22fa436d8c2c9bb31de45f48dd905b2) (q (ReplayFast.packedGroup 6 0xf1c47e88870a4625044bd88d9123a247c3fa899720223484323897302b209c415d458b998e311403186250b16259c4a0891f11b222544d68e85129236c429181c125d60a3432c897292cf23fc27b8e848c4b331c03193b90fca25144bd88ff0c4a1af448e88f789ee269a312c62511ed162e2a485431b62148c480848f92fe0f864cb89408377018c21e93c527964ef44ec874d0f862dcc66683e10a56259c4d689450b1625242478b7f01462dd49e093df11b243f474287e51b6206ec113897300d216742cf81ad0356185402f8f4ea1fb018c3a687c316e633345bc8dd516ea2cb43f788391076191ca0380a721fa06b22c5c93d0b1537b6663845d08b20f1ca088e8492cf225421e88d88b174f2c9de89d9278a018c21e874d0f862dcc66683e10a564a9227bc89511b1123e9de83e10b1614ac031843d278a4f2c4ec874d0f862dfc0518cdd2782247c9ef84b303d22b44112831500d20d2c1b743e180c64f149e593bd13b21d3421e87c316e633345bf8dfb0b22129c9fd84f703d2247c2a4848f057a26bc18a813907c2225476344f7a7f610f403193c527824f2c9de89d90e9a1f0c5ba8cc70b22129c5bb89bf16e633345bf8ded078e4bac44688752772047c71f83cd05be0dcc27b8949128e259c6d88941144606ec74144f792fe24046d8854309ee26ac12a8f049bdb10f49fe811f1c7e37b41e654118b3e25ca5aac94510ea2d52a05d3b90fca25145aac62111522d526f6c1ad0352014c0148deca7fb10f403193c527824f2c9de89d90e9a1f0c5ba8b73199a2de46ea8b2d0a1e14846d893fd2806501c09c90fd035a029c651883b12661f942a590dca80f06ac0d4808f1e9d500e8df8f4f011e05a40d553fda78a4f049e593bd13b2018c3a6843d0f862dcc5ba8b2d198e22346668b7910721f944a2897b11fe4ff4a01854b280b22ac742540382de23340d581a91d8e015c7a753fd8c4222a433083a716a94fee21e8063278a4f049e593bd13b24f7e3a687c316e633345bc8dd516ea2cb49f493df21fa06b49f9cc81108a029287ec1390e9a03947a7811f0076059c44690830a9622d433086651b7a1a4c30f8621123a43f29f4c1a9021a441a9efc16323b6046492952eb878e26049758982a7bb2dd45b98cc7199a48e44c18f05135d4f6e48f92e8a77712fc259821d27754f3e49f8226a79710f491053c5887a4cde3c792db266d4f0e3a787c6a7831f8c3ef843d00c64ef44ec89d30e9a1e3c3e38b7916e637549e088af105e20b486a80a70d2604e40d553c1999a246c46c889527e223329dec43d1af54eee5018286a773221c43a87e48a1b1434144539d85124e7414653b5828e065a9d9cc870f7938ae2a18aca81df10cc4e98e2a818333147058a411a52188c077865d0b3e18040e3868d01820a2a9d8c8b51346382c69481510c461a429d2c88d27494ebe3c7878b275b05b40d54fcb889e126c7e553a78c3a038a9d2d12b076a0edc28780f11c014e8e2ca91590ab54e862b08594a73b11745015393887a166a840c42521014e2e3a98c50a713173c9c0c91d15c54b5e101820125ad4dee007826704014db610286c0a6d34a7c1de536596662ec29b0d19f040a383a9afc53d0a7605aa9a0c41b034542de08790b6a6670804160800f0236069a995cc45165a0a3432e859f038d4ca60b581a31326043c08d92faa64f1e2c682cd050f914c961848e3ea0533d3c08c9028a2570dd4895532189e2031c700531b823e0a7298cc7cd18d61972988c53902b20aea83cd079076d4c164c092fd95622fb24a7c84d129d4bde3c487caa5e316145398afe9887310c3e452db8f1e1e3461e52d788aa003c27080b71c014b4e39186c50d794b3e42e863724160e228f9c9cb23e54b367bb8e52a57f272c67d898f12121b0295dcb3d1a0606640ca932d00de01e494ec13b1a514a5e44288eca50714f44fb52739aba1622936c93308523b1a935cba9155a0ee24e0c9c121f224da930c55f083e164a92ec8a5114605f2920c37301a603841dc88850ce148de1028233246b30d43ea5223985e263a90fc2610536486e0e5822b1eb2264a907c171001d15562aa8841083d48165f48242a35f01a412051958272064a8b8c17d05b545b644b887311d945ae3a587cc9d63278416c47038e063ac28b4c7030e160b6a8adc77d0f91455e0da85aea28706540cc803d02ba01d45ac8a2e98bf1e2c45187cb16fe2de44198827167a2eb40ca8199261e23b401e807518a6317a892c82718bd1f0626387c0a1cf17ac0074f5f8dba245a72cc7090425076e48681db08f135a6035807518a51f0603f8199044a334c51c45c380fe0ffa2aac8410aba399c4e785910aaa35a43bc8c4b0b8604e40be878b0f962dfc59e819501f209843e045c38aba1de42c884d51ad2132462585551ebe170c16c821705a61df472c87050012015420587cb112a14045bc8bad11da0dac8968885100635244c645c389aa1324625855d09fe102c195835d107e084c37f85c29ebf312c2ae899305b613fc13282610efa102c8b980f90f960cac44a883f16fe2de40078b3d175a0044419882703320654476803d110a21cc3f289fd261e3d7c33c4d698aba05ac2c88841189635a44c9826519ea06aa6b4c4c909aa312c0b5855d1ad213fc132840b19ea0cac0d38213001e00c437f87091bfb) (ReplayFast.packedGroup 6 0x130ca0d87c716fe2ddc0518d03137e2d2429a8acb148e511474c8941105e4922a22c6b7081e07ac915c07b2455506e67681b72782146c21a851d023e018c3a693c38f922dfc681924722094f0603181b709863ea42c45371885223629a2c249266f2d2c5f08954a627018c4d68981112a223421a88d8a44303940d2512795964f6462981030779438e28d90a9886a42b2676c1b7098633b44e590a58a7a161c7efcaff1d17337478f4ced836e130c0318ced1d160acc2c38fa995fe33748674e8b80c63a2c788cb7f219d3a7e28b8aca9d17018c0db8b3d1a061eec0ca819716923b34075806d0a6a14bc28b8e0099db018c3a681b70f922dfc59e8d0316923b3429a852f0a2e2b2c70587bb253a36e40ca806d174303ac62947bb80ee03dc0cc4407967a431a0dbc1bb288a06dc3dd8407170727648bc4407836e1eec21384071ff24c4c0db87bb1706274c6b54b83836e101c7fc80630e9a06ec9e087bb140e109c3c78e4b16ea2dfc5bc8b2d167a37540c8806901022e0c44686650b3a185446c85cd112a1a4c4664b83884e4d147f0832b1fbe3f52503c42700c6039407e9344880f018c3a687bb036e109c0dd84cf080e164c4e9878f140e01a46dc4a078f76133c0db8427080e164c4e9878f00c606ec5c190cf16fe37ec59e845717420af47158ced140e0642676c06b00ea314c1b78371016e3a7a5d0c7bb099e06dc21384070b26274c3c7806303762e0c8678b75198e115c3a681e903ce07ac6dc807506de0dc419582f905fe22340078ea1016e143c700440780c606ec0db84270f76133c3a6855f0f1e36e4034836f080e23625c1c1b7084e1eec9e084cf00c6073447b85910f1e392c2958b7f1bf60aec15e824503ca0a6c7a38e572766171a3ddc1b7084e4f040dd80630f762e0c4ec8e4b16fe37ec5d0806900fe438c07280fd079a0e2c26585910a56155c7d44ba18e9a36e25c1c1b7102b109c6bd47bb884e4cda0dbc1bb00c606dc07e945b0f7620540408d10902b06ec03181b701fa10cc91087bb0376018c0db80fd278203942198e3f28b62e8440a88b50a961e3c78f8b8316e6086c66690a89743152c3c793c1086638fc0dd8d7b052a3c7c5bf8b731bf6333455b8245053211cc01981e10d8651525b4c07f27692426733859b0922506a40ad3c10376018c5c189d88f7706ec03181b701fa4f04077878f28b61f145bf8b3d21222764072878f0f8a2dfc6fd8ab7048a095614e8297039e1dca0dbc255036e515c031874713a606ec9e1903a84ab515c3c4944f0dd2274c03187390e9a262c4c791f3257e255c3608909121a1fb42ad84551256271c3dd909c84a310e42c941b7a8ae06ec12a81b700fe23da0dbcb6904aa06ec0318191146e28d451c8d0b155a35b467b8cd316f2351c3e2873b28b623d435e8a93036e36c429f837505760af41f583e509ce09440f38815064a0ecc1718d28836f12fc1138461036e11941d983771db92da6a2b8b68916f12bc8524255a8ae274c9e081bb00c603bc47b903b146e28d46858aad1ada33dc5bc82551e221e0c35e8ba11b62151445b4ba191ee03bc4e9806308ae41742ad8e8b19d922dea2b806303764f044e980ef207628d46b68d0b16f23c443c188f517421e3467b88f7062e0fb41f28379101622da788c7c50e721d348938f1084ab112c224853f28be0aec15e825526e1517e29f837507ca0fac40a84490896018c3c1878d11ea4dc45d082b5116e139c43c83b89a7334e41a84d3b818e13c469d545d85ca222c1db545b886628eaa2cd0e90329515e874903b0375515646c9175112a191c3f78e84a89f43840dd54219a5227f45278b29284207f29e0d3c1037651160a3814909414f069e0878f0376018c07d943f8e9e4382a1cc1c7148e38ac522929d057a0aec12382491a5607d4a1c4e2b8a9238aa94ec141253950e60e38dab148229141258cc50a920ae415d81f3253950c635b859f1aa5508671d88b50c6d506e27c8578963b03ec3a78b1ca8330e341e45417828201bc0c8541388e6078a1c9c3930a0950464ec93fd887235ea9fdc06906e14b3e06592cea7bf092415a53cb8f1a1f229e2c7830f911436124850ca783274c6bd89d30376018c07d874f27824f0e6858b790f8a1e3484e53c1a076109a96ac0fb00f201bc7628b5914822c8c31b932aa54b10e48c25287850a0a9c1104f5f80c603ec3a7910096d34b6c4e98d78932f325c11148f788724b523baccc31bc91896039910c8b17261c4c586dd0ee9086e4c3898b08ea200c7af41bb837627649de41bba78a4f2c0dd862500c61d3c9e0858b27862dd45bf8c451bf6283c4cb84b3097e23dc9dc8db10492150c288828704360ae247bc063198e12cc6f684bf098e129c21e92eb0a2236c45b4928712f624ec47b5287928a43f641c87e496d3029c46c92af06de0dc444a831505fa34842a5815907d9265e9e293cb037618942c593c1087a129c03193c316ea2dfc6fd8b690e9e4a1c4cb4ded911a14949754997998e2cb425381ad035603940678139132e476c499800f0a963ab445a803b057a37b484184811b1b36c49dc4b69814a06b40d58be912cd265e004802d02364c7c446852508f64baa4b3c2430482033c0168b688c4b018c3a78d8c8b174f149e093cb037610f4031874f27862dd45bf8b77198e37ec4df858b0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x18c07e888d0e9a108c21c944f8a361f345ba8b7f155a2cf468183b9032a0f642c252778bce51ba8a0c43b1b292f2e0ef83c50056002c00481b717961e3c29e944f1d0245047a7843b034e1a9c46c5141878a06dc5e5853d0f1e513c03180fd22823b56466947c979700ac2f3800b1796385ca378ef297970f140db8063213a272c3a6851b1e6d29b629c927680a3079c038831902a601420efc3c5005617a40ef8ca3179629b42148ed508752f2e5e58c3d28f235e25e5c1df194600ac2f3946f0c360f145e5948d02da522c28c8063020a004438f84c50d8635ec214843b0b12521c57c8afb155a334ca38548d83be328c0b6948b0056179c5e583c50d821b0ca44548b887a06aaa44c0630f72521c9b8c8cd26e1521e2628519020a1d3c7bd8af915f62bfc6228aad137e3374144828d0f8e3e5c0d987871eb61af45dc8a692902222c43c890729073a0c4a05481a4e2417c12e5479878a2f2c0ef802b0bce00444e98c3d1396131492286c10c3a018c4468519020a1d3c36188d90852162457c8aff188a2ab45968cc719ba0a2483092710cc60f1c3e3872f28f12f2e0ef8ca3179635840188ef2a8c335cc12e4bcb83be2f2c21d8429078a3b56a34946097970f140ef8ca3005617a49d68a6d801206ac0d686a702de00bc6308085284d06ee0dd843d2759077e1e28a6d00c62234292800b03be385c09981050e9e00ac2f3946f1da929b61e280630e9e2f2c6bc88d913b2272c5368fb108452f2e0ef800b1c2e191c2de8ef283bf5204005806302660f14082874f2906191c2de94851d020c0c30d8bcb03bd521603f9100a907018c3a78d7913b2146479b54818056179c03183c50e9e0414446946f0a4a002c0998ed528ff01a48804ed59daa305601c81af18293b5616f8ed5077951f621188d893d714e40a38e9a9173200c4c743c5878a191c2de802b0d4e1a8c4668c3d0bce002403189eb194630040d281ab1e9e046c017843d0eb214944468f7b1172201a4f5c00b078a191c2de8ce500561a8c2f389eb28eb276c2b4c5690d81339670b871b0c3527ae01585e713d61b020efc8070072242c0ef4ba5923a25024f5c06301f60f1432385bd0fde00ac35188cd187a22542f3801100161b0c38a861b0f5a3a0404d84c10a3214ec2bf8af915ee2ab45968cc719ee39cc0a1813d1d8a2d645828b230b5e27ac4eb923493d714643ac888d204a198c9448636878b00ac2f380110016018c98c89db28ea1b042dd861b00d2027c7408027013603f41e289e10ad227cc6bc48b991f633922b4c7630fad0f16031861b013603f403486c328f6130428d88b913a216241e28af915f64a740a08c45198e334c207856911ea1d8c4f58e78917351ec28d84c100c603f444686c318c210fc3ed877d0f5614f42bf8af915ee2bf45568ccd1a160ee41de907b01860b940a08c53174a3a144178857117151ee4988d78a6df4dbc31b4cb399662602a3cc25d0b5e51de5838a62a8eb276c01585e7194651cea37861aa29b018c07e8223044e00fc03f8423204a0ddc62987f7229951c641d888d20ba40941dc9061077a0ddc417834f0fca3b9c112514d9512317417a891b229927ce4988e1900c614743ac946b15f22bec57e8c4519a6342c1448225031e091415181e502720b52015c02b13e6276a98cc9d71af13cf607e83c493e751cca3a802b00c627cc32385bd0c2a01a46518029263251c409c8f3d1a2151c6031800b1cbd51a60db853928a94c6637c8bcb0d8127ce01589f3194651a430a94710d6527cea39947500560044005806326322fa44f980691d023cf4a335473806a009c30a546982da23646bc808508754c66a3a801100164c6430a8069013e3a046bc806328ce1d343a7947713954c66a3a94730d5618740319469005616742de85bb0fda219c6bc8be90d821bf498c947713a6272c4e4874d0a5630a2a3bc2d71b9151d601280310c2951ce0158be902721df4015800b28e218546c28e80a8e31be4a37c5bb0d8151a601580630fd62314a3486150b763d5c36053198e9e03ec98c546d88460cb41b554698056002c034809f1d02328c013802528d2276aa35ce4513ad51a603194691e7b1d3c79e5469918a0044a33c0630f9a2dfc59e946520963342a32c7cd16fe340c0518b3d0982089c11285870b1234440cc8461090a138c0228e0181d63802015c61900561842a31c9cb21395186042909ca8bf14642c24fef90063fbaa2dc195032e03ac0368d28a8af1d1c3e454558f1e513e0db94459c1a2d22a0dc1cb0016002465a8f4f263e0a5c229826aa7873d3c0d253c19a06161a936c51d2493047c1e64fdf8d161a4402485e28ff3241c5a587fb0ff2187c32d4fa980c606940d0810d1e9e17ac4f94085836e02144e58b478a7a2b0e7ef8b4893e7185430c86d50e3e1be472f408580c63ea467680850f1a4b6c3be81b72782146c21a8063248e2d240b7852b1bca1ac40708cc30c85021667681b72782146c21a851d023e018c3a693c324921ae467681b72782147428585170f72018c3a684c30f8e2dd45bf80a31542340c9238b491076232c29585351596291c4f98085044e0724008801d158649b2042cb0b165a1ae4031874d010a01ec03885af18a6189c5a3896f0cb527ce12982a5044a088c03d89f2a49306dc9e0850b0a2e14743dc80630e9a) (ReplayFast.packedGroup 6 0x24c48ba88bf010a1d340b98ac1217a440407d88f882e7075c6bd819b12620214668864722ea00ac03190ad0de22fa493b827f02e601a45e582d505b20814114822f16021b04487830708f12f2e3a6824504be037406880fb235a066483f828884ff2f2c30c419b83ae35ec29d819b1e4a2bfc66e914b03ae23640cd827f00d2191c38d8f8c84ff066c0eb802b23821c6c93b827f215949de0078c159c2e17ac30c427f83ae470446c853b03363c9457e8d0b0c8e09fc07280d5019e063c0a389e1182a364a13fc71b0c8e305430888050b72329436080e101b209fa8e0c1d71af614ec0cd8f2515fe33748a5c085030e33b651d87cc8337075c46c853b00562b045a48af703362bea560c06900fe476c0d3810f2215066e67b81d71af6334c54d8ced0336021485e419b8056476c32387ef03ae35ec44a84c30a76018c4eb8d4b0a3a32a43ac8af9188a331c88580b7021e066c560840f062e3a8443a8efb0202445a885d1db203326540d54ced8a76075c0158063229633b44f09019001e17ac0bc8e5ea033075c29d8ced0c8e4dfc4ed8f8d982a1862676ca3b28f12b061f3835106e6406250bc0fb0a3a27da0ebc433158210d40318c3d03ae33b407d8a171a162bf49928d78942f30f40158195033204e40a38a17170201a43db800f0c7e3e345f485e70bd2186c36085b90fd933b661e843524ee442c6768d78a21710cc61e927700561edc8858b490a563cec0078f1d82f23c7279dc1731e75442e57f8cdd00c6433ca314ac18866130c0eb84350056018c29d8ac116922bf4685945528ca2fa429d91c10c3218448858e170b961b8c36d81131b6947062f5800f1fc2512412f91c10c360a5c37185caa8cb14ec3a79478a893044c5e591c180d24ed412f829d052e08a436f92f91ea9442e30c861100d2385c2dc8e7b276a4be407280fb04be3d547c9c229052d2b060eb871b1f2647042198ac12632075c93b851d086a018c07d8759098635e4a358af9188a0a3457e8d0b198e1c6c01587ed0b7617ac00780b7072a18fca15886d031e250c03b806d221549de38d802b238216ec2f585e7001e3f8436081cf01361d8c10a8db48b7716ec03151c180c61fa460a86192892307a60ac5e7288e30527c9c8ef227210d40eb871b11de2e940a38647086614ec03180fb1e4a2bf4685818f00d2305430c4ba593c21f6a0ebc433086a00ac031807f0982075c5d28c3d0c8e22fc477853b1f2644e407d858722962bf44f08d0b031e04e46c989db0c324dfc321514b8a764526260858715fa342c5b44f938bd602ac60a4ef3923a1bbc4d74c1593b62f2e613861a974b075c21984c1086a01fc01580631af2275c4e8853b0b0e2bf46858ac1174a17ac2f3800f0156276c360861b0dc61b6c2dc87ed072a18fc436942b0542063c28180e501f60a625d2c43503ae276c30c861126fe026c8e086c10f4a1aca560c0630fce17a44ed85bb8c32026c56041d783ae10d40318433098201fc5d285bb01ee44022ddc43500fe16ea5d2c43500c610cc3a687470e7635e44e5853b0b0e39ec57d8afd15fe03dc8a441d7886a018c21984c100fe30f4477853b0b0e39ec57d8afd01ee03ac4df8d0b032e050c69481d70e721d343a3873b131e23d447d8ba483af01fca32402b80c6004401585e9078a2f2c0eb874f22a230547798f93086a10cc07d807f098216ec73d853b18793e4e01585e9179645447798c1500c60f140eb874f22960394a42811a9de7002c0048e81085e0beca134c15805617a45e591510016002470b8ef3182a10bca134c158016385c60a80310c361c647798bcb22a249dc66891750866191c45f8807122a11447c9527797960f140eb80630e9e1f345bf8d0322a251e426185890a3a49da60ac02b0bce51bc60a53259d9e272a60ac1d700c62f2c8a5843501f60f14219842f18463bcc0058e170e9e305428e947924ef14eca314ef38016385c01b8ef283af00ac00581d71c2e49dc77941d7979600247f0914b085e308c1e29325213a51a40eb5325979600247f0914b085e0f1404281d6a29723649928646a29303ac6698d0b19ba08940cb87cb0dde452a36ec42f1f7d16ee46c9467085d075ea458bcb00560f142f3806322921d340eb86c1078a004400585bb0da61b7430d80691d0200a4403864728cd51ce260858883af2f2c0048fe103ae37228a5c14318a1075e01585e703ad45260048fe11ec6452a0ebc1d70d812f2e01585e703be2f2ca4594731ec6452401380251b91524e262807f0b861f049ff8e7b1eb61214670c51319c14f062628586a293077c5e5948b28e600ac03180fd001600248a481390d4e05f446c8d791396276429d843f032a342c57e8587094e13145f49366a2930f140ef8bcb291651cc01585e90bce3d8c03180fd28de186c8a4802f17d21b0436b88070c8e1fb446c8d7913962764262898d10ce1ac43be85c30f96108c5bf853b2781524624d8212a293186c5f4861b078a077c5e5948b28e600ac2f38f6322921c7aa47c43925c1522e0048ca31e9e3582a3ccd35169151cea3c806301fa0f143a6802b0bce002ca428e17291651caa46c2c1052d522e1e280630e9a51e407e948517d151e61e2802b0bd2002c0048e81291623343238303284e51e421d548b878a077c004948d29163d3aa46c3c517964504a45c8d928f3)) (q (ReplayFast.packedGroup 6 0x2e2c26653d1a006343a7eec4171e724c947ee8fc1276f3fe46f74fab81f63eac8e0c83300c53eae07d806320061d443e48b79175a2dfc6fd8b3d16ea331c07980e71f56051c7568197238223b445291f5113622846298e2f007e2f7c15b824b04ea25544c051c181f6039c07c80f300c6400c7d581470ea21f245bf8b3d032e37ec7568b75198e21bc8e088a523ea22846298e2f007e2f7c15b82bd049609d42a2895527cd4706031886f0ea21f245bf91c1273f209c3f2537f8ce64dc62da91e2a3832aa44fe804123813ef640780431bb53eae07d90030ea21f245bf8d03167a4aa407c84171f7a147465480a90b1214ac2538fab18fe236c17e93fb1ae13eae20b93251f553ef607d92a91f7a43340315201a402425c6255201882e3ce47fc932524020f32976c86f2839480620b8403071a4bb417d9201001d4bb620b8368a19b277c3734fbda55203e420b80fb01ca433463f82fd264a32941c58fbca19b157c95480f9082e03ec0728b971e724c948668a111986312c97693251422115462584170abe24ac8ff934ea64b105c195934ea5db4bb43f64b97882e2e5a918c2bb090a0ada425c84b24614c161fd8ca4a08f105c79c45f78d5e17dc82352a981f64a1e4208062a46705240a388daa4431a4c3ef8690a38337ec5078ead07d2452e42883868fbf213c90486bb1d8a001c5cc8b0f11261f7c2f1500381f6018c072878d0f1e452c2fa91e3028e470442185b50ce64edc31d869920062fa470b8616a3831e343c791e3119246462da86730c764e7a241c4830649179640c804f0bc9452e07280fb01f223242df50e788ba1622464c83f00c516fe3c6877d097a18e431d80630b7e21045ec45bf8f1a17ac2f385e90b7e003c36087ed1d960c2446444bd8d5617ac2f386730cea16dc25e800e9dc318ec31c8ee09f6310ac79c4fa983fa0ad21b2c22d0d82179c10383650c2d3e260da92869e53228c3ce86929b57229c1f68315107e50526bac42f230133464658c8f98463182606c6cd003e36aa5e5c289056a0a0c3aa8e95000236aa497c87f27a123e63d787d48d3b1744954463f823a46422fac78f0f1a236a2d5d36d05b5158e1618f630535143e4a4850f260a4182186c00b061a04cc01c430b8d621acc31f90e68597509c030836a85434be416881d31cad09fe18586c0815700ac042862d01560a8413f861d02e6018c07e82cb0e9a22343308b2d080f2dd43e642cb82e6018c07e89d9139610fc261853b11b239ec34c8f2885430a8401580850c5a02ac2fa817300c60b2c2d584c1080e158c08285191396162457c9487188a4a622d5c62d19be02949d680d511de1ac22b1c2cb0a36018c446874d010a13042c48af9188a2ab46638981080e041414487b920be409439a89551aea5202203c00d121e3d5479d88ef09361acc1ffc5e704250b2e006808500c610f44ec89d31582243c0d488f901aa034464793a929220b52150c02b010a18b405585f5001a05cc031877d05420b2c21e89d9158223e448742cb810a1edc3dc80850f6e02ac29d82a125f21b0c3be802b0c5a17d40b9806309862d2457d8aff19a633741658069014a1f1ca4382270e7216aa165c2a1010a4be436187b70efa00ac31680ab0bea05cc03186d50d461a5c46c82cb29123ea2165c6d50bd214ec5a48af7199a2be45568c4515f61b0c006862d19be4f0c910871901a61d3c28c861b0512309c37187ed19d6090c777884910da135c0f2894308ae12c44d689ab1162303469f42a1810a1df40558173005618b4031827f0d3a2f2c46c40ab805602143168063119a4dc47cd8c2301fa02ac7c4892f2032076603483fe81574dc47cd842700c6308c466802b010a17ac2f3800f03b201a405582a11f66037c06a86c106160b2c031430b839e0a5a150c77d25f2415439c874f19a1076601585eb001e17a49b88f9b00c6308c07e88cd010a18b40ec839b01c21fb43588f8505424be20ecc02b0bd6003c2f48f9b084e018c61180850c5a07641f9833d093e264c12f82cb8e9e3ec20ecc02b0bd6003c2f485e726e23e6c0318c2301fa2334042862d1f3e07647d9863f0fda1b04150c5b90616186c5bf840717d10766042802b0c5a233420a85631be63e7c2f5800f0bd24dc40318f9b184603f43be92f90d2e0b2c071813703b21fb443682a10b8608f20ecc1d90b72186c369829aa0331acc7fdc6d525f13e3600685eb1ff52d8e1dc929f0b1109fe031817316c62364358843f0efa09fa668c1cf1eed2d8e04293a900c605cc07e85f5001a00ac61e8647117e23bc6688b630b6214ec2618b491cf62bfc0348cdd06161b025b1cbe900c61d340b98f8d1a162cc45b14f8d80c62de48674cd1917e191c61e806302e603f401580ab218e28dc6858b2d15fa2de4185871f0c3616746688f258e9a22343324cd1987a276429d8b48861716e430d86d70da6433c18588068beb02140b9802b00c6003c2f585f50c8e23bc80c80fd19a2364c3be85c30de1334603185f5117e190a2fac0850056003c78e85eb02e6018c46c85f50d664be436a8995179710fc13fc27f13b11b5630c86d50c292b0605293ac921f3d3c0d448f98a4a04143a684c70f8e2dd45bf8c45155a028c948947084ff1d3482a8e4b00fe2dd45bf8be903372cb459e8b6282e7075c91981d71af600ac031819b19a2) (ReplayFast.packedGroup 6 0x1e54125863318a605040f382b68c67039407d80f9141200dca4889110646251c125879515ba2a6413a80f301ce0e140f381e916b22c8c31982bb0a8638ac751890114e62fbc4bf4633928e092c3ca806302923b441568bf7135a225c44e863318ba2d145f29382870b2824a48891104ea0ae415b85431c56063456881b31e010c8e56e8a9914125244488833f01ca03ec07c8037255209d403180f301ce27ec5a588f5253a34a4035941d06462fc453a80a3050e087c1248ad0864723d46948b4b154e2a244fd92ed070a2b54568821f14ba0c8c2a48e2b1d423a6443d82f31441507613781b31c560ad2568c4b3097e2b2a191ca5d25da367c75089831302247c2598ad111fa0c8c6e24d9f90f64f7a56eca991412524448880fb00c6039407c8037255209d407980e70e8a09dc13e89fb169623d4544929d1a5251bc15b806b0a9226742a18e2b1d3212fc10f8a57198e288c4be887b05e52a665049491122203ec03180e501f200dc19f827501e6039c53c8a7b198e334c56e8ed115321e546cf4ed1998e018c0a48141253a464c47a874525d92a6607d80e701e609d407280f9141200dc56e8a7b19a629e466394911222018c19f92a91532367e4fd88f51da234a4976806b04fa088256eca7b19a629e46638c451bf6018c3ab88ff036a49bc56e828710f616b411081e9201d16b6040806b1b3e16b2807c22124ca079c5014ed194f6334c4fd8b4b11ea2a9c694838500d62b547688acb097e5072768ca7b19a612cc8864a9994fe2ff453e8d0b14f2331c4888063006e4c9421586b9128e1d1454c92ed27063ce47fc900f1d0a1524768500f80c62254451840d032e0204a384ed19d0a269c7688543123601ac0f3900ea9234aa419f86e6a7bf209c62e538783ce0af2807c7e518ba36c45a584bf0366092c7804ad58a8609248078ad49d470a940f389fb0e8a3a8a76ec3eb07da0e1c5518b5b06422d6219fd38701f24aa48bf938701ca03ec07380f901e6282401b92a900c610ac2a588a51dba21ec437882716b61f9455189fd00764f7c26a833f0b25521e3cd81eb27cb26bc9f282bc9dbb03ec03188a50a963b7448e879b135e4516a458bfa9dbb03ec0318833104e22942a580e501f2282401b938701ce03cc13a948714ba29fc8a28edd24de2fb4a45cbad11d9451607d854b01ca03e45048037270e039c0798275028e2fdc66388f10e7251bc7b64edd80c620cc4138dc51d0a26a43ce8795127a451447a8edd291301ac694548797fa2fbc9378dc512fa24e44d4546f8e8a09dc3ab89fb056923c693788f0a70f4e1c07d806314122444452854b01ca039c07c80f3006e4aa4464814728de0dcc1f58abf1d522cfca388f291ae223b4419886f1f7951c68d3918f1c1e1f4c2f386110c32199c74080d91a3d51be07280f92552400aa33c8ed10de2d6c3f28aa313fa4f7e0a3806b03ce065c6bf8a35070e35b49ef538781f6018c5048911114a152c0a380f901ca4aa42158bb3141e4e1aa32c2fb007602b2a2ac86f11d93eae18a8366806f1d944ea8fab006d51260f3941d8366087a028c7e518ba27f458a85df00a150562db8670a3272d644fe8b2323261af28d5c5e71c1e46aa1dfc6190bce383c1df53fb8b6e027c30b51938c662a627f3ca8b0fc9386e0ba9192877f463c3eb434188320e2c652427581f64a1c13a40378682386c01b4275877e03ec07c8a0904ea4fec0f3806b028200ec13d842b282a065c51a8a391ada334c15a821f0a56152c2538fe6a82b10ac9a753fb80764a1c215934f085613542c8803b067d4f9e27c83cc867f018c41f8eff09320cfc4119350a01f29fc15a43bf81f603e407283bf201d4f4620c84d505f248c67fc8590a01f4a1c801c42b07993f7645388ec9c230f941f68857070d0efe07280fb01f2282407380f318a63f7413d82751c362e64031883f1c220dcc8018455071613e40a38545077e38fc215831707ca2afc53f82b5246207940f4877d0e36385c6f0858f04810efe1b98063077e1644253900f2403210426a500f8a8a018c0f482b514fa29ec55e8cd307d6087c44a88a700d24472801c06310823ec27f3c9110b2538461b980d9071a03841c881470a8a11547d8831707ca2afc7548a7f05761df47088de10cea2444707879d1a3d386e3b289d5131e262c280845508ea38fc70d84189fbb11ec5cc876513aa0d047d5c98b006e386e8078fe6806f27543b2898f079a0f3c01b842a973314442918aca868310643b289d51c7e263c57a8037868200dc7654a0981e603e407380fb01ca4aa45048b99082e425c9a78f39079a115401d847b18a6310c5b28fdc9887142428a8aca9733282413a828120062e646218e709413400c5048147173214e42c28af715fe35b466e82bb04ee1f225ccc14701f6018c07c8fab2552400c072842b079a0dcc8c288a50a960fac55f8a7f19ba4f9c15d4a0981f603e495480e5082e28249008a09112a3eac80180fb00c603cc07c80e71c3605240a092330cf23b1429e87ef1732161457b8afd199a2eb44d688ed109a224a70dd3d10a7a161457f8a7f19ba386c9f3c27723a94f4650492a901f2105c07290971e7211546b28c7f05fa3a1c9e84a0981ca03e495480fb082e3ce47ee8a0925423262504c0fb01ca03e49548fdd082e425c8018dc708aa04e46b28a0906de))) (q (q (ReplayFast.packedGroup 6 0x245e48b8841064a2a3c5a7885b135224f411349e584961e5415d49b7923a521a48bc47f0912087a1d2c8a50a96051c2528a351d5235b467b8bb107d60fb41d282b511da214448b495f837e1d5414249178912000440887f1169e2a3c2d6c84106490e962d687950f3622940a3854b094a28d467b83ed07d63aa45d88a37188a28e4001835309e223b440887f110a22d6c7178a63154623d412d838701e606fc44289eb07520e94441876513aa0a347b686c500ea27b2474c85d070e482c31b45ad914a051c2a584a5146a33dc1f683eb1d522ec46668d6d00060aec1afc4f1135a23b4408873510b61fc47178b5b17be2a8c4a98883070d0d4e1af835321d212960a3819500264ed21afc78f114a152c0a380b507d62afc7548a7f032a02ec55b40b5817a031c05a819486a7051c2a588a506be20441a9831913fa12941f5834b106e4ed43f28ea910a22ec447644a5957e3aa41a593b486bf22942a5814707da3a2c55f43538f1e22942a5814710220d4c959804100964ed46d982bc86a7122c24493e4842330fc13a80e5053a372423988030066263c4c685030b5a11541e688e904220784360820906a50846281826b001a11cc22a86bf039e08441a9c84108560d7c1a989e512be26dc25248e98a0609ac006847308aa00cc4ea89cd12c61fa43f5831106be105c1b083530aea245c35f81cf042223a4252491783c21b0460b8916987f03941e78c3f1a2713fc2d64c3f84ea2822617cb3f0d2511ae13a80e50ee230fc2358fad079d11ae3b88c2f08d62632617c77122c5200e4018c2e987f09d43b880e5187e09ac06f8674922f0824120447588ea245a61fc2750ee22826072829c8bb71fa495e45d581be09aa2d6c0dd04d511ae4018c2f1b910efe45185da875f32a413bccdb11d909d62ea818d00d2039407d80e701f203cc50482750b5a11ac57e8bad15ee3694464871b00c60efc1d785cd04ee225447686930d1e209c419879316db213c54cc5f30c6909de07280fb01f22824031827501ce03cc46485ad0e3611ac2ea8069077e2bdc6d2818d075e17347948af9198e35b44208cab0c362f442da803b007e01040078a990d0a147439c8e0f0cce1ba43d385ed0e0e1c243f68b6d072a21b44e389430a5625fc15a8939127e0924512827697a33b1450c8088972f326420645d581f609d407280e701f203cc50485ad08d62bf46858d71119217545f88af719ee2be438d8bd1172e00240069276972f2d64551918f0e36018c5cb87390eca383c28e86e90bce4fec007863b0d5a19cc355813902ea16d444a853923c60fac9769193070e23fc99d4bd181f6018c13a80e501ce03e40798a090b5a11ac57e8d0b1ae223248c785d517e22bdc67b8d6d0e3600ec0a08b970e721d94707851d0bce4fec007863b0d5a19cc35581750b6a225429c83ed23c6012c9768833056a092476e4b97a34a30ac88e446b919211ac694803b172e16242c3851d0a7a1d944e68934972f1c6c26185c7153232a429c8ae1882e4d3a56ec95b10d92b5617e87ec95331d94342c61b0cea16dc00780df01c2036c61f45d58e362cf46818d710baa130c2e383be8bab16242c3851d0a7a1d944e691d88b5b09d407980e7098a16b45d980a31a0611ac2c48d2904f601ac0f3821e8b5b09d407d8a0901ca039c07c80f31192018c2d68069031a01ac4fe8c531a5211ac57b8da50baa1a1453cc899113e297641987e48d0b27f403188ed0fe2209c3f2886f0d0a27343ce92208bab018c2ea911d112a23b48e0886f27bd16b613a84c501ca03ec50488c90b5a2cf46818d710b1214742ea45ad84ea039407d80e701e628242d649c5a31e1d164ed87d68c6714bc29a8e0a8bab463c3b291d30e1e1f5a2d6cb411192018c4208827106616b42ea88ed10de213c3b28685234e27342edc79d1f4917560318895112e226c44c87ab1c362f6474091aa8b5b31747178c5308d605046894385801e0bec1c2446ba6623c0c9964385882e3ce484b84551aca13341b3433f993231fc6e3841724be330c1c587ed08aa24ac26691fe84eb03ec07c80e525520cfc992827509aa10ac9e88ca526b60d9a191c83f1dfd09f63a28757169509de12582771d3225fa13aca092922244407d80e5255203cc07383230dd224743cd81eb1c1e09d4629814100d60e1453d82bd056e1524137900f14aa09f457143858dd2383c572827d8bb617548d34275864607ac504949112221e6c48e80fb00c6039407c803704ea03cc073838514f229ec53f8cc719a626fc5728bfd08d6088c207894104fa23f49768fbc88d712fc5688e2b13890e1619181eb14125244488879b01f6018c07280f925520cfc992842b070a09dc15b82b9027205242958551172e102c6258679071a0bf46414385864607ac504949112221e6c48e80fb00c6039407c803704ea0e14137824915a2088c52b8a5d198e2f44976894111fa4f7a191ca092922244407d806301ca03e401b833f255209d407980e706461d5c47f863315aa079c0f48a99036a2fc45f78a7501462b8414382491406403c568846b0ffe16b256ac1b50eae018c56a806b15ba2fc453a80a32776088a56ec8ff00c625fc4c1894910f62b442d693f704452b560da88ff0eae088452b8cc715334bb46cf89828c6710ac629803b269d0c8e54c8a092922244407980e70646) (ReplayFast.packedGroup 6 0x6dc2a581471aba171ca2c806301fa10bc46c8ed10c8e18544028e40957708440db80630f1e152c0a388b51e0640547d2869301ee03ac3288bcd1852010c5e843c584222aec77283c5116a1e74031854b028e3c0c7d286930c46187c2e693512782360c57b8afd1ada33346858f3d1892065a79ec8b50f3a08442a5814713ae3864721807513463a92781c8b50f3a0844031854b028e2d046ea8b3d1bf6283c6818bfb032e065415e83ed266249f407b80eb007e4aca772c93127f92aee1e288b50f3a0844031854b1dca01a47478abb12621f6c3df8f018e021862772c147276a35fc51a80b51ada33dc6d282bb057a17241f68fa50d2613c418d861f0de6406a55dc8b50f3a0844031854b028e2d24261914915ee390c6b68cf71b4a3334036807705760af41f58fa504fa031c42e861f28410f16108854b0e2a44e44eb8abb16922bf468589db0e2a018c0a383c502e603f479e907b00d249dc6cfc619001a367a55dc2112272275c38a854b028e39949e08af715fa33dc6858ee513b6018c30c8069031e2aec072842f0b76236417e8895270a3292772c54b04221c5489c8e651c320f144eb8063028e17ac2f3800f016e3b940348abb288d3b962f585e90a964f0457d89bf19a62bdc6b68af9155a084403181471da203f4446851b157641841dc83bd00ea01ac16f8b59284e298c2ef821922993b462f585e9085e236495694269ccb1c6c2e393510bd6367e2f385ac9abb018c9e08af715fa33dc6858197032a03f421788d9112a191c1f682fd062a3a1a55dc0fd0a363b9252acc8503ae35ea38ac93122710e961208243039e072c3608207001d0d4e26a93670482090c103916684fb24743cd89ae842320fc1a98211074a152c0a388a504fa0fac55f8ea90e2927163ab8972874b152c0a388a504fa0fac67b8ba7157e2cfc75483a5077e3ca447693b5032a20cc48bc0bf109e3ef238ac71500d2063c07282750ece271238ac3530e2a468240bc9d522711c561a982110bce383c8d9911c8b5b459c10a427d84220d4c0a3827d107e210438d85c726a2186c2e685b30b5a4ed451a8da51e524eaa2d6c83f04220d4c13e871b1082171c30d85b326a216b41d288a50a96051c5e88041007e0fb455f8a7f1dee4eaa23ac1cf04850d7e3b391a684fb16b413e837506f20d7c0a3854b074a209c4198f0118ba1f946b98c5300d60c746d8871514b629546858d6d08e91c5625f82248bbf0ad46cf82bc88eb063c15a82bd04ea367a1afc27d06f216b445281470a960fb455f8a7f157626dc1d2883f104e20cc5a78c5d161e314c03581e71dee177c500427d86e6084423a835f0e2a01fc215881719ee2e9c13e48178b5a0e941a98211028e152c45283ed122e3aa453f88170329245e1af871500fe10ac108847506e62ec413ec27d200d1c562d68211074a0d4c452854b028e1c5455f891707d91c567548a7f031e039413a876702160a740f38714922f245c51a93b4922f11d40a3854b114a26dc2d68211074a0d4c6b68ccd102e063c51b8a39188a334c48b824509e235743b3812b053935762a589e51aba0c74751900e9abb314c64b8ad1044d245e4db82b50576079c3ca89fd0d7a245c3ab8f88922f1d9c09591c11b9206bc4138916902f039413a876702160a740258715848a0ad21afc475028e152c45285ad04220e941a984c527822bdc57d8afd1ada33dc6668cd31a162eb41f6835f0e2a063c13a810b00960ad4137821e86bf16b4452854b0f3a0d7c98847158102234c4ed919688eb051c2a5821108d611d46ae93c088eb0844235883f06a61d942d6837313aa00dc4c58e630256250c01d871500d2205c7818474902f22942a58ed08e2b051c2a588a5136e0e940c78a35147235b467b8ccd19a627941f689a9192e205c2458227098e4aca23ac7651cca01a403f8fad223a10ac38a939b08ea0f222d6c8a50a96051c05e85ad07da2cde55f8ea9032916b605e81470b5a2cda7d6c06923f53c0e2f58e63235516b60638381000a152c0a38d6d056a16b44088e8b90662d3a732c9d5131d16b62448a8f102216b2108c3a5114a152c0a38211032a28d47548d6d19ee2ec41f583ed11da209c420883310e222145a787e5151e399400280c71d160c92108c3a506a622942a5814704ea03ac07e8f03042223b45d98ba7167a37ec5078ccd276a0fb40208c5316b2001c5538a6314960fac7d6844b09e613c44d489ad056a1bb40fe4fad870e216c4d489ad0dda122c3ca81fd04b60ad222cc5850b0e4cc427284591595084607e827511021da41084f0381d60e94452854b028e3eb478193c115fa342c5d693b511da01ac413883310e2376a7d6c3eb1afe33dc0358ba718a623b4413883310e23172781c37301fa03ac07283a5114a152c0a38fad1e0628d47548d6d19ee2ec415a88ed09e220cc4388edc9f5b03f407580e5028e3c0c51a8ea919ee2ec41f688ed10e23c02781cb6920053c0640881e703d2314c959883718b93b463ce920c9d4706d40d98acc9d17122415a4e6587da0fac4fe8edd009613c415a427d914a23b4441886f0fe20e942a5814704ea065451b8a35188a35b467b89e507d60fb44088c5d28ce02d464480c70f360ad413e84891cc9398635f87be9c3723b475a81929b6723b49b286649b3f1e5412d4c3f9cc20c924f5d0690fad)) (q (ReplayFast.packedGroup 6 0x2a4c1e281f30102152c0a3899921da1e7445a8e3d032a28d46b68cf7057630bc06383ea9c7b22d43ce8a93078a07cc037808100f20844031854b028e03ac07e8c2f14fa35b46858dd5157a2bdc848869307da15fc2e8847f256530be1e2806f00f234a45328a4f116a1e74040821100c6152c0a38ef7057630bc12d86bb0c3e07f47d284891e862d02617c44b09e207f41f585cf185e2afa4ccc3c500de020403c821100c6152c0a389d71262346c2c280eb01fa2be457b8d29198e35b467b8ccd1c7a1e6c3ca88f50ea623fc1e3898312fe21d44cc89491db938f66948a65149e314c553854b05760af46448e1104b6122435d81fc9913112c224935295270f140f9806f010201e4108854b028e09d455d8195146e28d46858c45165a35b467b8da515fa279464482bb057a091c6298a951db22a4c71e4ed9916a1a4c1f685d109120c9271ec211078a051c13a81951a162bf455d81f30102152c8a6821115760f140f9806f00f2051c0318275032a28d46b6854b010228dc6228b2d1a162bf44f28c890576091c6948a45057a2ab41468ed90d6e07dca1c8f0f273a43a42bf8c851c7a451a76cc2750422018c1e28147032a28dc622828d146a35b42a582bb048e2794596806f010201e48e78ed90382199432e884f25a93226031879b0f3a45345498289048e3b644fe86650cba2ca47c44a939a7602a428c845993ae32120f9c21100c60f142a5814708b209d455d8197146e28d451c8c451ada33dc6e689e503e6112c22482491d5a0ad43cd879d15262f2c2848d3a9527092403181e7054e09cc47a8b131aa6168464a8c890baf22ac99142738eaa06d414241f3828e152c22c821100c60f140cb8a351ada279451c8dcd19ee28dc596827520363c0c0f98a930f3609cc15a81e703d22b2c153cb151a2d09ce3cd877d19a6018c2a58247054e3ea45658273200e168476c831d14020fb42eb88ab18b9401e031913f0cc909ce139822095270aec15e824703d207ac7d48aca83e7084422c8abb1e06406c0a3854b00c60f140cb8a351ada27946858afd147233dc51b8b2d188a09d4549916305760af412381f703e612247d48c9507da0f9455388ab11620e1c62e90071116199439c8f6ca2c7018c549854b13ca1df43cd914d22c60a9c2448289050a0f9460686650cba0ea406588e8a2c7018c549854b13ca0ad412391630cc219942cf8ed911ea0c74592918f87da22ac31b516380c6091c7d48aa7227e3b64606831d051a0f941d48e10a27f018c32e884f227d4536031875913ae451ca2f8c84a27f187431b8b23229a0c741f68a01112a44fa8a6cb111b9a354a7d4cb2716961d542cf86650cba3e2642786369527152c4f28acb1b62382c5938a5115262a947c4879b16961d542cf86650cba213c31b8005048e3ea27c4c54b13ca0aec15e82471f120fb470888ab116218dc3f291238b42222c32f4f8980964662781c1470a96116410883c5032e28d46b68cf70f3a22d477b83ed1e0612247c4501b8a96084422c8abb028e065c6858afd21d2406c64250e9926212e42c3501b8422116455d8147032e342c57e854b200e35eca2f8438a00f3a6c4984f89878a051c0cb8a351b4a33dc6b6854b0f3a22d477b869307da01342e883250b9e48f269dc9310872448a53bcb1514ee345ea188b4a94ef094c394873318a6168c32e4459828e29dc22c88b11156345c10883c5028e065c6858afd0a9634ec0cb8d0b15fa275c49885870b0a4cc425c850b1b6243f269dd0ed27824ff222ccd170422018c1e28147032e342c57e8a391b9a28d46668cf71ada152c6bf83ed1a76001405a8377018e1e3c3cd8c85056a24c4244845927824d5269dcf890f361e5480382b5201e34ec531859f1622181c0278d52a00f012c4088489200d403e15a84f10bbd401e1928a8f152a2b6458a94309f130aec15e84f11f12298c12d873513593e2602584891522466279ec4f10e6621749b7825a9a2f084403183c5028e065c51a8da519ee35b42a5879d116a3bdc7d28693057635fc1f686230c3e174c2e884f10912345a781c06304ea064451a8da50d2617447d286211472334c0f4883924ca37c277dcc53154d3b4664b8ded802a2f426c1c759111a26026aec7591bd9169e03a900a8903147c1de43c5878a09d40a381951a162bf41088abb09021e742d38173190a3b9405489d68b4f12040a3854b078a09d40ca8a351ada27946858afd19ee28dc5968abb04224894498879d0f36018c2a58ee528f62dec32383eb07da1fbc1bb837906363bec62e8b27169618dc3aa85a70cb912060a3854b078a09d40ca8a351ada27946668cf7146e2ab451c82111576018c15d82bd1d5a091c24089311b0635747728b7b07d60de471d83ed135e012c18d93d92196222c77d8e8300ee06fc2d389ec9abb08441e28abb090235726c1c211078a2aec240893119f212041e2814704ea065451a8d6d0a963ab44f28ccd19ee2aec10885250a3e24c42a58ee516f638ec1f589ad1b620de45f189529abb24c467cc4331af512060a383c504ea065451a8d6d1d5a152c15e89e51a162bf46668cf7157608440548d1b0b0e275c28a848116f636c41f589ad17c6216c4a94abb84ea084403181470f1e50fa1e2cabb078a0844a344bcd80c6039407e842f14760f343e4837319f12aee1e28abb0422) (q (ReplayFast.packedGroup 6 0x4e7a7c4c8ed10163e243f087f7077a0edc27283889f131f9442b8f43876e0ee422f82f49e7b0a24781cc7907793bde33c8dc69db31d2c39f8e2891d723ac41389af1d2b1f94746c91f1b6138f61c48d7f95521f92617c009001a04ba5afc2470c6902d661780b511ee30bc0a380b51afe40ec7548bb11c7a3a3490b88ed107e22145af4e8d9222229c3d5883f0e361f6a71ecc2f028e02d46bf84d5036e40ec51a8d0b1d5235b45bc8bb125ee38f471487831b3a1f244e787390e7e40f271ec7cd09aa1ce43a58749139e1654295855b039a3de414d8e35048a4fb47a24e29a39623d45a58d9f10fe38064138e2e9b3f23b441991f49b3b1cf49e24d7f832a342c5bc917f1222273c21584d50b22156c61c90cf02563ec25e5c59109aa107c2ab8bcb1ff1345e0db8930985f30bc0db8d3a987f31141464c2f883e13546178590979743945e54c2f9ff2155c20f84d521ca2f2c60ac83f0b8d2f2e1b88473263d2cde20f8fc6956f107c2c84a93a2b248c253bc89718b9293620c84d527a216447fc8c09283238d24fcc73112f527b648891130fb9266607b8077032525ce20f84d5181248c24afc71b12be23a460a85ac92bf1c6c6cf48e98bce1862394c93110291b1640c804f1bed17ce20c85908bcb24c42efc8a311d90f163b186c087033ad447642a79a3e1b020f9d16d106e20ac62e41c58cbe198436285ae83871b2c2d74023828e152c10883c5016a020c0cb8e29146a33dc0f981c50bca070c01182a71c75070e1538e38804708441e280b5010638a42f281470a9607cc0e2802306ee0a9c6bf402384220f1405a80831c52018c0a3854b03e6071407e8197146a33dc51b8b2d00461df43cd87950386448c1c0865d0e721f620e1c0230f2a08441e280b5010638a40e185e5028e152c0f981c5107a20c4a3d88951afe0de42ebc5f30c6d0e062d1859f1ce62d2c2eb402384220f1405a80831c52179401182a7912a51ea011c54b028e0f1405a80830422018c0cb8a351ada0af415d81c31c5207cc0e280fd1472373467b8a37165a35fc1f6837906320c6c9ec8023224639cc62e85df054e0e02011cb2d0e663cf431b82a716462b2c62e8b590b4206f401141c38422018c0a3854b078a02d40418e2903e607143ce81c28bcb051c2a583c513f202d21c0c1470a9608441e280b5010638a40f981c500c6065c51a8da519ee35b4876879d116a3bdc2e48fa50d263c2415d8b371c76187c2e7825b05cf07f45268a6283e727e449841c5838a0f1405a80830422018c0a381971a162bf451c8dcd146a33dc6b68a37165a3114714854b03e643b413a89e5054e2a9c2f282e7000a357c18c83811c22112427284f117951796876854b0f360af475681f70e510b9e2a5806321da0a9c55389e505ce0e042f282490e532b2c3948cf9096a15fa394c5151732451a2f2c2b503fa3a54525895f000d0e0622583171c210b9e2a582a713ca091c15a82e715b23a545878e3b1aa622ac45885a118b90b9e2cf8755286219745878831107a18a45a742a793ca2c541538d170f360aec15e82470de63a32153c9e5000a3ea43cd913083e707141e280b5010608440318147032e28e46e68cd3146a33dc6b6854b03e61e6c3ca838105ce35cc1538b4b1abe079c80784bb836a0882173c38103e61e543cd8211078a02d404181c500c6051c0cb8a391b9a28d467b8a37165a152c25d8d7f07da0c6418d8c9505ce214442e865f01ee1794303438183e61e543cd81c5078a02d4041821100c6051c0cb8a391b9a28d467b854b000a0a9c25d8d7f07da0e0418d82e689770f1445588b107cb20e462e41f3838a0f1405a80830422018c0a381971472373451a8d6d146e2cb42a582bb057a079c0f581f3115622c42ef83e501d612ea2efc1eb03ce373404180f7097729dc17343e598a60b9e41e8c5c83e7152c0a383c5016a020c1088063032e28d46b682bd03d6079c0f482bb038a28e46e68cd3146e2cb46bf8b3709e207cc173872907ca29dc3308aa722950f9604180f704de4c8425d822685cf0aec0f984f1057a07ac0f382a7192a2a9c1c388510cbe09d407b8ea483e713c439988e8838b0f1405a80830422018c0a38197146a369467b8d6d1472152c3ce88b51dee17247d28693057635fc59b8e3b0c3e18842e784f1192a0e1c5518a4d15b611345ac81fd03720b9c07b89ec838722d404180fd032639a46b38a351472188c30f86210ba6173c2e88cf71b4a32547848e3b27b220f47398e7f0fca27b40e18db0816b02d410881b7254202d40e284e721de2ada0e2c0b50f1e08440db83c503e601bc03c80630a96051c78f8b7f167a37ec6818195057a161c07580fd0972367205aca93078a07cc037808100f20844031854b028e266469d80b50f361e543ce90ed13ae146c28585171c0207140ca80eb1a52367453285de838b28dc6858afd269a2b2c5238b4b038a167c3a98972816b08441e281f30102266469d8a9300de01e4031854b028e30bc87689d70a36142c28b8e01057a367405a80eb166e06544588a351a1633dc57e83e5269a30fa6cecc53154e2b2c244934d1b3a3842700ca7d1ada342c57b8195269a3802617c3c500de01e410880630a96051c45a8b3718a630bc5538a7d1a16375455e81951f4a0fac07e862109ca0e1a59bc147016a03ac59b83ea9333) (ReplayFast.packedGroup 6 0x336c9e050db8036445a024c04f00920fb27cac53b195137c621881a89947092c393828897cf09dc0544b8782de106c0d349e78a7232a2193c32713fe1f92353c42503511a8e210836a8c17018c39c8d4907e31f344418d98811f023c1f8860b0bd61a9c35191e70cea0a9c339466b8b6e16d400787ed10ca038a333c85b12a9182e1f8866723b6182c36a90410da62e1a333cca321b5182e36083f11b261be430c9287014d0fc604786390d4218ec34c89950c2a31dc36a85b70b6a46a4360408fa596023c30583f10cd618e431d8667132a1acc63b86d5218519ae1f8860b0d5e17ac8f386748ccf17ac8f385e90c72279c3f643f18c16023c965866b17ce199c6f883f0999f260466789a69be31be44bb4be78c161acc35885e70c7218ec36089950da631da305d1db194604742db86150d4a1a6c25e408fa23a328c047899523b6479c31d86af0bce182c5f3466b823a479c33591db1f29249e44d88a11be1049e093892681ff0b8c07f8f0325214cee1259344a647179c30b53218e92260c4bd84e912a94b56125873f0511248e56d892316b54b2e0528be9259623a62d988e90d814b2e052861a8ccf16cc33386c10bce1aba153c5b30cce0a9a963d3d31ce5127e64d931f093e0d9a95ec82918b94ab621092a99902069a950c42d034d4a6e21681aca4ef1cd414452739b32392a91ec0e502720692918c4990675488642e83770c69453e3a488f4997f23b465f914ea41b0564348500b839e07349a585aa9017241c5a58bb88cff146c3a6929a868f04141a3828d14e231145988ab1175a2be43328661077a0ee447685850b121ffc42e845b09d6202c29a8df0868f04141a3844b0a6a19fc2c28af915fa31145568b2d175a0a241de83b90cca1984476824b048e215c3ff92cf069b18dc59391f4868f04141a38b35165a29d455a8ba90a1a0ef41dc88ed08ca215c3fb880b1be10d1e08286650cc21b3400f83470b0a1624297845d1b624f842608b6b077a2ab45d488ed10aa1fd440587e4868f2be457d8c45155a2a6c28683bd07722dac42e8347069e20ac1a68d388cff041422385350b0a2be457b8afd188a2ab45968d6d175a0a241de86650cc223b4123801d0d9a19fc341900b1a4a34aa5b5c01f08ca1ffc5b54c6f8e9e48343668c6ea41b0a3462293cca4171cec30f8660a3ff18844568690a3f712a48f5c5330afd36263a78d88a39f0e3408b8ca4a26b44d420651a59b321f2a2fcd1a5010201a42fc870da332238460b86c1048609040e8820326f6099422a45f9a34a1c344f080810106133422a8261182e20fc03185f90fae2e9436f877b13ad469641f89e1010201a48d291cf040a1c4416a91d99e4e18b28e7d1a5010227848e0cc170ad146ae59a8b311a062fb42c084ad25d54696040870d234a305c2fc5159926213545808250a29727f49dc45f980c603ec8a589e1010201bc03c80691dde090c3d687d7174a081410084a70e72275ca35915915f204e409e942b165a1acc4fe861d0bf2198440493b8a34b018c07d89e10102020c8d284d5045608e411f82d5174a14ac09c943313ad46960408c1700d2020447091a50d811c3604080690e1a238460b86c10486469636f8e1ea0ff41fc0ca51a1903a17e28ccc8e108eb305c23a86c0a2c72754710514d8fce237a447c515111d2386102871104811c364f08083010201a425384cd09aa11548a681390d4e18b48ac9163035e08e40e58e1f174a1ce48cc851d186a2734386881b11c146662c48af9188a0a3407d88c8a2c7305c7775159894e278410282331c3e15a461a8e0f0a3a03ec939514d93c2020496282330456452c040808309aa27840348eef040a456416c85672326458c8a65193878a0a6a8b1c4d5040a129c28e8e4515f22ab470f8ba51c1e234c07d8647118a23bc16582df05fa22341de5159840a129c4f0824504c2453428e858915f2311470f87391c1e03ec144514da46e20fc4eb514b93c20204041806902fa452c6f992ff05b60b64101820108aa165c27f800f182e1b040e88243229a20fc466514d9bca0d6420a514b8102020c03484d328020204102808309a601a48a58baf0485452e0408c16a28f37cc16d82d904064b2a89fc4ad271d44c687f80f51a5143fe0ca8199007a4efa877c1cd039e37cc875d2f90b5517d63c7802316fe2de459e8bad22da209c4198c5d0bea050443f81970a5614f4036806b11d7135455b45f58bea03d4963487f9bf62cf40a08197007e0af22fac5f510fe06540cc80b5007a04ec03b8c5290ff1e3c011853d21d63c7c5ba8b7f16f22dcc5568b3d1a062eb46668195266216148b6813b0a0e144c7058aa5253a0e2400b83b710fe23aa2fac78f004647ac3e585f516fe14f4874cd032781403e5ec86b10bd63d8480750918292228c764cec9242d40f64a0883327c51ca60db8728a0371c943998284a00f269c48d891d0bc53e260a0806b03213bde17c82fd1ff23bda2facf891e3e17d27e3c195033201d494e45f58abe3e247e3841f0f96445461c877d0bea1f3486791e50e723d8441f8bd90bd2179c80389371392403c3588de50c7618e487f500f82ea1a6ca0a800ea00f157c20f8d651d8e1a6c54f4fc79e3e3ea620f91849f132dfc59e8195028204ec05a819900ea314c5448b59154627f45bc8bad16ea2ab47c4887310fe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c16c92ff25f23d8c2c5c1cf05350d2e18880fd111a154c3a7858b0696155482c8f6b032a04e416c877d297a1eda1a5c3110b1603f4446855306964c240ca813905b21df46368f6b0f6e22948b04c6d89aa154c55b458b8e9e0c4407e85530b1631b4188888d0b62154c21384390016002442281df1ed6060c68582d916f2456a2c5c74f062203f444685531ac616c421c858b18de222c43c901f027218b40ca878b1b6d407e3a782d913261df41009055001e01b403b80b728a5162e6b189590b1531be2a98d63062204cc3a780fd111a407c0ca813918de14042c5501f8e9e41626b1c55318db31b426a84390b2131be16c89930efa08043e4800f16ea038c596912098db0c44446855306970d2c984852501fa220c1de82e505c60ee43a78199032a01b4041813901860b644fe877d161a1f2c63785af18d90d2ea618ab2862322342a98d630b22399c26a94d500c62764077874d069603ec80f8311079a0e2c422839101550c466178310a03f018c07d800b203e0e2c422802b07231e2c6db8f6a8623114400783910a0a0f241888f658fd225721a5c88d29aa018c2a98d631cce27642c88f6504aa3f84100899302724bbc072877d0e9a03bc26a8845107602ac45a94dd1332064c1a587c316fe2de45078dd507d21a4c34891ff01963ef2a6ec74d1b6d536e6d28b2aa9b3187c3118c50a9af1d3466054d58aa6358ca68d2010b21530e66e8c389ea73d4c14e5273840a457ca615161910249ca79ecfe12129358e219884108552236228824504c2140c1328d6322c23cf444684d4a06b22544528e46911b210403184330e9e223279ecbe91c2e481481a82410d8207449bd488d911a53442c5c06313b2162a446c0f90a4a0a245388d0b03320d3c79e8883911a220c031516184ca358c13084ff048a154c2c88e6709aa5354420806313a6276480f80ab0e9e2234292878b1e7a0d3c82a501f80c60f3480f83c89ac7154c8b08d630b21535607280f9079945868b094d3907e10e28b0c2610106534c8b08843085502be71a8e1726f602bc02982daa9a7018c219874f01fa44028b0d16129a3110c2aa52059c2e4812a67c053030540d635f82052069533684f94cb908210ca38bc7170ec21f52a64c9d520da305c3b087dca97f263ca5f859493df27bc5d954c79262531c498902300c601a411f899320da1ebc60b813901361f748378c350dbe22342928e5709aa064c51b8a35155a33dc4228e1702e222d441790ca982b210460a54c7845e165277dcefb071109464988250a98b10ac2c854218d82305ca10470d88aa099471a870ca98708049be536f8a4a31145568b2d05164094938866126de52029d3c021248318dc17a8a8516454566446820120da1ebc16282cf03a6073c37181d122b214940998759001e228c4768ba9155a2cb492093a70cc1530636f86c0a8ef51dc12e54bf921a2c02a5ec555110a229467e54bb847e0b6c06b82689d471434144828d04963a8aa5cc29b1ef209aaa5bc65d0762196aa5ac223044e00fc0ff54b386ea14b41f554b1840a08047b18f4f22b939fe43c86210cc112d673f87990f262d2a240c51f096a162494f8480a95f10d485e41d783ae10baa56c5171e6539b60a584b71d7a065c2308e6ca95733ac22a54a9922623d2a53c8b51b794f7e13081cf1dde0a5c973c2011fc123966b2845491c7308c7ea836b071a3a0209bc3fd0656329407293df1fc104ce099800b026d15de47287eb11c515d62ba84530aed2b2628e8ac893e727cc4eb4b3788564b9a1b2c4c9166d08a61148364985b144c616545180125142990c6b92641182e3058e0ea7af1e5c9eb4ebb9d761152a2dc99928b5346635f8d1897eb014c5fa52af885e4aba8feccab23f917962f28910a29314e48a450a187e642821e0c3c126b95136006944ca4231b6c9084b6f96de018a6c1c5251b0552960a48f289eaf1bec7ab4dcb81f6372a0ebc1d7184549b628d926c8647210419153898f2e4e22258c54709613a1e03f8e869f9712447e54c839082320a136c78b04d9490e3f492429703052c5c0542b829650aa9cac14b2729528e28d8ecca43b48747b64f0b84ea3c2a877c17d21dd51ee0db947a92cf39744b3525592224952927c8db249d154620c8550a45b108491654a1836e3b924b1c50312c5504e019941284d7140c135549f9dce1f92673c51719cd527612f8f931325526e44a88a729330e346f2549786e63292a4ad1a11b25524620d9104a90f34f44c954718a7634caa37c41b220a3cb679681aaa39321c48e4546b8a72161aa34c95528cf38bc5ef544790de212c476543f8a72056415e5439886a06b2a10c1d3048502ee146828701760972a0ec2770b094ff629c8159114e1e341f68abf19ee29fc66e8af726221f2413c8584a7f70be419f53f7851a0a240648c96a7db05bc33c84251d8d4516452914527e126267b1898898f3417c63c850c868f22143a78519068d4f9628f93df83660a32240c2e109014f464418554a79b1d245a553c5836a089a444c87b11114efe36b898ea7770bd41de538582de10840d5538391fa4f4c4be872712a94d6e0f38224a6ab05b429c816ea69f27343b287d8a57b20cc9344835906a4af2411c82306d54d163968980811f232404752cb9eb63172950c123254146ee21b91baa353018c74e8ecaa22f) (ReplayFast.packedGroup 6 0x41b4361877d0b2a13542e082c9075a13840a588b503e6018c21980fb0eb214941168bf1167a29d455a8a0f13320a2c82e8e3b27c108b6292875901f622d40a593d31bb2151c4178d5c83e7154c900859483a304a404b81c713c2154c2ca84d50b820b2405783ad03ca0804117822b058a07cca6588b50296154c27080f90a4a220c943822d03a20dcc1dc8aab155e2ac467b84b117da0fa44088d5c83a311442828f6503a107ce2a9859509aa3d4c2e041c78aa6165426a82c90b8204a405783ad012e138416d82d90a9a0794102822f0456091413287391c1e53349bd86c101f604cc292888300221b0c36d803905be0ef45578ab3155a2ac45398ba917da0a2c4c1890127c2071c2588a4703e6109a164c0af012e154c3d7891105b60b6428189c283a3220c3ac81d0845b03e459a8b2f167a2ad42588193077a49c403693d883a304cc07c86610cca18742ce80e3061a003a0c1ce17108a38d2094c0af02524fcc0d54129812e04a425089308253355484f40af812e074416482c1182e02bc69e900909aa21043d640af812e074460b82c1059209941d68553030624c490080ae806704a40198ca4815f402405782408307154c2ca84d5108207441648097182e1f5484f82c104ca0eb42288ba5084e533c0c18eef00121b7c0f141d1812e154c116906d13c2305c167858b03a2165426a858d1dde176442094c68bb3014c1d6809701f203ec8c193771bce060a2c6c097045a41b460b81d10dbe1f720e8c097045a27848368c17059e162c3d7877d075a154c49889d50f9e49742c681d10dc6176400780cf01b6036433885050eb203ec4408fa3128625745d48ba710922cb46638ccd0cc225ec4d3861f1e091766029805f1bf916369008e568b17057c69e8cb503a23bba116c22d012e1f5c04b8c168a9b165411987d4845b08b42a9823f040a0eb404b8e0f0b1a03ec2e0858b1c1e30d409c893112221534440925d00d2386a2e0c0970aa617022c6c0970aa6057c65a858d0b83164473384d50b632104498458d8a9a162e2ca82330fb515362c787d3048508b62a9823f040a530404b8553047e08b43eb43ad812e154c13082351c4e0b6410283c523260a74115822d12cd08d683687a9039e464a04bc553046a025c13083ad290e0804a588f4f04aa49ca1d6c1192129025e11a8553075a10f42c884d5012e06ee42294ae812f0eb411a843d0b62154c2c880630e9e399c4e980970f161f0c5ba8aad09aa20ec66384e10a4a220c1a58982812f154c11a83ad087a16440dd809704ca05b4883434b9106018c082852507720dcc4e9874f0f161f0c5ba8b7916e62cb46638dd5199a19942ce834a875b08d41d684a1908210da221c3b9076a039488143ad8aa6534204bc097045e521a1a5c8fb13a6018c082843d11060ef416f834b02d645cc4038d208697041444183b924de4a2445a92690a8e0f6474c8d5d0bb21a4a11ac34b046909fe6d6915f0b161b0211ac235111a154c26a827f24e608fc4c98311039e0eb43b8829d196e259a1d6c27f111a135411a92730aa6264c18881cf047e0eb465b8240875b13542ca8e3501b2141480f89b486230a5c72e8c9a84ff0c4407c84d504fe0eb47b58c6c875b342c9848b791c42306c4e7427f846a018c446855308a209fc1a584d5107e171c5f482430c3632ac2d981e2869708d4943427fa4e608fc4c987b325f21a7c0bc862d22be17047b08670846b22342a9834b09420b6411f83ad040a08d479d862d03960a6c13f8841052b2114015427f89aa362c9b34235911a154c250823f040a0b641a58311046a13542c8841f1caa09fa11ac88d0aa612841d6823f05b20d2c1888235039608ac116800f0b2216544b381710886274c14a829c846b0d2c44682970622154c25082d9019e04c400883ad1b7604e411a874d01fa21042a6878b20a203f4036878b0e9a220c3e1883b16ea2cb441790aa894308d41a58311111a154c3be8255130e459c14d8cb90d821b6c250858d13c639544c9820118de3fb426a4c6f8b2a394c4da8c6e9fdb052c3a6888301fa3fb4034806d00ee020c30b85cd0bf6202497e86210c46314c41d8c5ca5fb19848add4db0d193fb60a5874d01fa41422c6c3110aa622341a58235130e459c14d87b7203e3fb4422858d213d3fb62a98311069608d43a6877d111a09544c39167053632e425087b7203e3fb42c7844322b604c482a808300554bbe97e8982a2b7034c282895d10c235e2890cb2d198e19944bd88fd0b5d3fb67f68242a03f13542c8859513be10e2250d01f09422104636501f869622342a98311046a09544c39167053632e44f1901f1ca61354420854d884e153280fc553111a0c441a58235130e09544f180d30a0a26d484f86e71ea721042134c6f81a614124c3c255040a1be43d98c8713260a6c72a921b12cd08d61a5831101fa22342a98d630efa3d4ca4785b113b2109c2ca8c6f2242073c0e58239046a4be480f829d0e723d8c3748dad0e0236dc0c9806d0106185c2e587ef1002261c4a1915b16e61f0a8adc8b51b4a33348ff8693134e246c6fb5121a242358a7a9c553111a0c441a58d630aaa3d4c890c29705363d8c10287b31caa264a7a9c8851ac61df40e792f9114e23b45d88cdd1ea6407e72a936d1325358e16c823f040a3d8c14d829d0396033c0984c6f8272)) (q (ReplayFast.packedGroup 6 0x11c07784d5016a039413a82e3004624448bf80fd0ece4e8a171c04701de02d413a80e509aa107c37382e30fa62a4a171c04701de02d413a80e512e638d4171855704c61d9c07e8a4c85c723ac077c5d7108a24441a280470bca09d42658759108203bc39488830a4a40ec9098a37188a2ab4596877b051a0ef433286c31e1e0b8c1728e050b5d132e2eb88450e3616542658841122247cc3ed869f8f4e30d22cac5d71222211438d8595108235e44de87da8bcb21142eb871b13d917662d986708baf011c01188410e5111e616f84788b830a14288825c8b1715742f9428b885614ac58083eb05f2525a04bcfb11601011e14580970996011c1208243040a080c5d78454808f305402345638aba2ada1b0c00713fa314c51687e523ea227c0ae433782e20e3420542cda7060bd2163c0e727190a2e1168046833723fc4c141298e7a4d143e140539cae0b6c11f896700a60a448ae40af840a08041b0404780c602bc04b84cb033610cc2cd8931008e04a407d828b0b22157403190cf16fe2cf40cc8f6b010605ca145c0970996066c21980470252018c2c88b010aba15647d882f9185e0f24069839f03161fac8c64129812e132c0cd84330b222c040e6812905423d1472b828b04be38d40cd8433012e132c2c88b01039a0a842c58e5685430804161872082530b34094419b812e132c0cd855d084e16420cdc0970996066c2b089d30b29071e09c82da8337066c69d804700c603f405788830e9a071c292930920ee06540a1823716ea433a11bcc45165a331c146866524de260c2348336838f018c057819b0542071c11b8e350b8e097c9d9829a838f066c21c80970996071c7a29098838f10e404b84cb040611540e385908543066c21c804700c602bc07e88830e9a143c04b84cb0b4a01a471a809d0b8e02dc12f90530c5a0b1c2958b010542115c0e682970b8203543c085d70b3e199459685630b9a364a2ebc7870f023d6c56d8ad915962c8c58785d702860c740c98a37146a2cb467b918f0cc1175e64a86651dae354a2e0c74d01fa220c3e18b7516fe2dcc5968b3d199a199476f81930b46167c0a18c530b1b5014a1442d1832a1eec489419b815e011c031858d05a221142c590cf16ea066c5bf45a5848609040e6858f84061152168c58b12621f6c4988ba500c6011c07e8097099641b43ee86df1cae090c16882c5298d16362c58063015e1d343ac893120dd162e4228be88ac728dc58d8b750326181c3e18143027a421a2a6cb2d198e198476f897b10b2175a239cc9b039e072c3608d3d075b1ed42d54361878a4572023c3ad058e0eb4023434b9de612c2023c09709962c041a583610ac202bc02389df213d0eb6250804686c32384a10434b982a011e1a585610aba011c04b84cb12624e4a1a5c097099610f42c84047812e132c21e9303008d0aae64083711936090436c9412808f02bc023888321521e2c45a80630e9a1f0c5b98ccd134610f46de891b123e4ee46d882c708ae2c02023c43d00c602bc1a582ab058e14ac5808457008e05b49f440478e9a1e2c45a87c316ea2dfc5bc8b73165a331c5078dd5199a268c6de89ad008e247448d891f128a199470590110b4a38ba023c103116a1e2c3a68dbd123a247c7508521074e4ec41f5804707cd0d2e05780630e9a025c265843d295e42a43c587c316ea2de4596834b01ca164471f8b01108a0be21a5cdd5116a1e2c3a686651dbe167c2d18edb02ae0c4641690aa855702bc031874d087a13dc84f80970556080c22a845704020814188877d275e1e2c0528cb502da2e2406a94951ea10c4605789df020a143c29287c316ea2dcc5568b2d198e33341de866524de4a249e989831d0a00841a5854727c24dba155c0970996164408280af0a4a14ac05783110f862dd415593dc86231df49d7878b196a05b416a80d117110c3e0628e36861b1e0439889ac859f21644a942c7812e3162057c097058e08141018455175e02ba164c78b02963dac51a822f9b4a1a42057c097015e2764265822f182a090a163c0af13b2025c265822f182a0902145c2d519720a6a094c2c7025108be05789d9045b20fc5f440af812e132c057859483e7395c12081af00d234720eec74f110a366a057cb01012e132c05781cd03e6395c0ee8be883e708142b141dda13e20fc0ee4025804a04c20e9c14b0325071e0e68f45048608141618be90f7a0a6a057d09f1aaa02bc0e38be903a6020ca6941d3907e3d7a0e3d09f1602025c26581c70d82074c486824308f200a41b094cb0ab2158418787e91d75071e057909f1aaa071c2ae8b010ac2025c26582051cae0904804847708e601a44c7873903a218b460182d501a203745d183ce83a31e2c0a58db8838f427c2ae8b011aaa02bc04b84cb038e1be465c94bf0d81071e168877d1cae0904150847700d2052c980898e815f275404b84cb015e41b43b094be8253073418840af93aa1c5c81186c0812f154c04b80af025227548b194c9246e0b6a094c097038e24c442085c1038e163c04b8931059204a405783ad0aa6114c22894c5083e1c3407c85251106229475882d91326052c3be8c170f9e17945d48bb3174e2ab46638b3d1b4a49c41de90252512064c349869100d2005c021824322b248220e3c5c10aa6165426a8f530aa602bc0e88993048a04a404b81c713c2) (ReplayFast.packedGroup 6 0x4fc712874119292ebe2198e6696d3011c5b4872896cf41bc68a870f07892cfe310894516aa2d5c5f68b3f25d625ec348850b0f223a62583c14503251d76037807929b1192603186490c461a743ae8607171249fa3aec0471d06018c3288623160e1d745b38ba3905a2d6a583cdeb179e2c649c48ccd16422cf43cb8b070d0622bc62e8193171301bc73a4b079de63ee42988537097243fc7054ab1a7123afa557c68b16722cec596865f15ca3252555c621128a2aac2e7891d15ca2fe44d34aab928a220c28d8c950cbe2cac5988ccd16a62fb4742837b12fa14dc74c4a939ace39a4310869c94eb1d641468b6b0cc929360a58081032e342c57e8a3519ee22d429d83ed0b0e0c5423f8811094e0dbc1b4946525650aae1558988945b040c0788c5293db22943c7916093871edc79d49bda80610f44208989814e10dc4c49218936b06c480d4989931200bc8dd49898012029c21b91bf270a00c4a1385e90c29261e05382fd06e123ae8df90b50236442a414c82b106e1f92407c3ed09d60fa22abc261147e44ea05ac0b5036e21042ab47179baa2eb434888ed0c3a3a7433a46e38f9646945bc8e9d1baa40822abc4370dc6029c2d480b5036e229c2ab80468b5304840d645578aae152c3c681590f9626dc5ba8b7f16f22dcc6fd8dd5199a0af415d86930d2247fc25089ad27e2079c27a80c912363a4c7528df70e8e240c2d481b90da1155e0db88a7008e1e340ac91850f9622045ba8b7f16f2331c6fd8dd50d2247fc25088330c46209c3f28b5b1c5e29a45ee870d11ea07ac2ab91328e1b23fc99046e392ba02d605a86e28beb035c06c829d052e32943b185e585f2078205ac0b5108220fc053453f92220d1226ac53f18b5128630f87930d210afe0f08296816b02d4155c8410dc508a61e2870f1e021f6a05ac437035a3d3c01d8121023e48542a588b50f3a056405a94a1110a23b48a28bb3174e247448d891f141e36941f690d91e5102d641f8d17086e35ea023c047016a1b8c1558047057e08a444184a10a4a13542f288a70bea244490e8759020a3e8c5d48aad165a331c1de905f204a1984332926f1b060f1c010861f12aa2f745838b5b105216ba2fac78d197d15e66638b2d155a14944418759020a0ee43308e7f1b06032c279861f12aa13be38b838889ab210402380b509aa10dc64091bb0356476c0b4857889430afc250855f108223aa250c4a1016a210441f84372805128605a84a109dd17ce42c87311c9913be27780b5182a06b2277c0b5008e0afc277878d114e08a4155888311da535c09044ef93da484c38883c48453305405a8431057e210426a837105f208a2191c9831302240447e8e2f1c16092427782ba857f02d42f982bf08620c4e882946f021e32d215fc3131146011c3ce854b02b2210415f89ad17f6375434985cd064620fc9a84323855602d42f9884109aa10c42fa42bf808e02d4155831311460afc5fd88330f3a05646ea86910d262ffc50789451292152c2f984310e1a1c84191470d9546203c5ad42bf855625144a48047062617cc42081590a96228c3ce93f104fa246c48f870d168237ec50788331c5e1f9452789ff1552261c0fe8325057e0fbc0638386930f0aac4a28047016a0c4c451879d27e2246c38688330fca2aa45a08a0f129217cc0ac854b086200141c3832387de0c54191470d808e0c4c451879d05564fc448d854b04fa25140ac86930e1a20cc41f8df692e727fc554872107de013c192472181960e1a386c0b50be621046408431007642dc0d645f593be166a2f9c3131146011c3ce82ab110617942a5815911da451486e8bb3174e246c48f8a0f1b4a0fb4349804910820c947458a8e8bcb011c05a8425220a210426a8c810356059c4998579805e00b424f4313816a21046409385016a2104640843709aa0aac0478881008e152c45288ed1766283c8dd81ab0272476c1f6802f1f550aae15580b50bea0aac38680470be6166a155c70d016a10dc2c8898712e602d4640870d05562fa412042ab85561c3405a8047283610dc4c3897319021c842f2849b0af20dc422884f924920c4c77f87e71ee90aae39085e5008e261c4b980b5190210dc38682ab093615e427e8371111a4c7c0308efe930f02d421b870d13aa166a4b9c04712bb20fc0db488d9006504c36f898c893312641b74721816a1c8464084250e1a2f2c0234721808e02d42f9908082b70ae415e824702b51c5e5548be28e1b13544208047016a1b8e68b93bc8beb210421e45f39082345a2f2c0b51aaa461a268ce5d0c2d11e643386aa86a70de444d83ea84c72ab4622828d077a06bc23c422d832a066403b929c8413179c2f58e6323a503be0a0813b18a502d602380ef041206dc13a88410169082610484d1008e03bc0db8841016a039426a842b1f6208a62ad85908413011c07781b71082011c07781b7045208b41044229808e03bc60a81b68413011c05a80fd01ca135407781b709a225cc12183530482073c36082090e0a1c2413187391d3a175c41f82288baf1e344538cfc845308a49b8861689a303bc02381b709a216562fa8f1e89a31344023802301de06dc90085f289a3011c01180ef036e3fe426885d70bea10642ca45d781de3c7c0234595839a008c7ed883f2409155e29f825b056d132ea5c898885c73b1c06c840c81df))) (q (q (ReplayFast.packedGroup 6 0x3bb493a81bf11ea2d2c41a82a9253a00544fb4835832a346c685853515fa439c56541bf8ece1d9439c827505124c0466380631dda0a3494f8e0f0dd207040da86cf037e260c4bf886f106a290c4aa814117ba113429a8d1a906b1d9403187390ece09d41449301198e0a34367898310de06d460b82471c1e02a46fa8afd1a160664031806926062e2441a53038bce447430b85b50cf14c0613a8a3715f232a41548194a4eb106413a8289048e3bb4146929f008e29740da814100d623d45a58aa517c2405c0c78a37155a331c44183b913020e24a1a866694bb0a241468eed24e91066292851d08323bf24b0d16d113b209c52e4415912e22747174207840e0244033433d889e11444e4896110d21fac20a8057067937fe3a88f349687119400e8dfe8d9b41943668b42a5fb14e469b52a180fe09d40c7449d939a255c626849d126d40d645b8db091cf1eac04787db0fb2239c61a8f570dfa255c62648e78da61dec04744a3914a229c3db8895206a271c28184a3001a05e447382d88a0708fc28194baa53f144494bc249051149ce8fa889b01de04f40a1836099ab31145568283077a06c417a457f8a2a06cc25b822319aa15fa659c51d0eb232a44408cb2a4971e643484a61910604143ac8c45155a331c1468289077a360c4c187350d9e52045308f0ea46f220c82f929f189d487e4eb9023186a3db2613cacb19e2291c311932a964b13c40638cf0932314eca53430d80c60c343e68b7f1a0603f40cc8195027a2e242568c2d25690c36186806301fa06647b587cd16fe340c4c884ab096e316c705852d0a0e16124c8c06917d22642186c06301fa065409e8199007a3dac90e89cb0f9a131426184ad097214ec5ba8b7f16e62cb46818ccd1ef630b42838bd11c16006459286650cba21e44458e2f0c6e22c418649918c32186c6138990a43b018c07e88830e9a513a90ccad501fa220c3a69159008e48644e987cd0966143c5bf8e0b167a31ba90cc0471af6131c21c4ad595aa486490e84330e9a129c3e68b7916e63754666923700fe01d4035921f1c6645644e984b30f164ec291bc74d15aa1f345bf8b3d2432487491b8198930b26141b852378866129c07285911602131c7d8521f80d201fc957521d8e9a456425587cd16fe2cf46818c4f1596382c62d80f71742244c0358d10a4332b5426281b6a42718b48054c4f8a164e5a56acad5189e011a907d0f5174248360ca8199027a2e22627c4c319092b56023874d241e313c3e6804722b2129c5ba8b7f16f2331c59e8d031baa1614295852d0a6614ec5658e0b09860f1c2178ad5032e065403480e501ee03ac07d8c530076010c1b882fb001e270c906877d23fe3ebc349520d84be3fa416c4ad5885e129c09c814b027a244c3db8c3d002203dc87f85c720320c2c1b885e915a9313e023920f0a3a15f4285874d22b21ee42568acb1c163dfc5528b3d241a04e40a5813d12261edc00880f7201643fc78e8fe1189e003a907c74d22b214e40a384ad2402142c5658e0b154a1f345bf920d967a283c0cb819501ee03ac62980411c21480669a8f4aa3e7105c8729338a3731e74906518f92664ab2649c8a50842324a83ac88301fa41d28acc4b922b146363ac828ca30f02441008240a307451c8b3c17702e24d9a8b1c2fb001d45860be88cd2721456625f8046a0eb0ef483a8194a27705f44f09146a21744fc7b291078b0a16242988e69897236c2391c06301fa064c51a8da5146e2cb430f8e690d1e17fc391510386ee284a391c61f0e46197286ecdf3243d427e6228b2d05121974399825c9e23220c28d80fd032a3c443adc03d156a340c1de83b90b12161422d801701861d6a84cc139032a05ba697c53b1b79208e29d8d2f1ed5002600482fb1046509a84ac121034939d66f38ce11ce9421e4519296a10310a4a034ba181ee2e82829c32b012a0dba828c89928a9408625b84ab1b61407e45383eaa01312ac9974fed958a2bbc2a74fe39932371a7ebc70905b93f0e85b8b6106560f0c2054ed790f63b5a7d5cdc10332065403a8f75827e314a7b2c50b0a2e36c2515c0110026065c0538d3d2541042651581091b8227f27afcf5111d93d4e17d920e9b8301ac6e04f51913e22647174f01965a198432d8f01165a331c32d87fb12f53c0607b85ae9dff1fd43f989f90cb53b5e5ba8cc70fe625ea75fcde71cea3a7e2858e9e9d773d343f64ea5889614dc745c953135139d66f3858526c61622729c4171fc5393620b8c250cf135166628d449c97113c19e8f4c98db316c07b80eb18d936e63e48db916fe01ac03a8b3d1a5203ac0ca4e37879a38fc1ca8ad49c431864402c61b0bd2201446c4a598efa1e3c52c4e1b81ee27f2702c41b1f8537f66228aad165a0a2494883bd0cca19843ff85af0e663f5a402c647119a2014a134de789564e3a6ecc103249536ee57c8afd165a342c332865f032a1cec0628c509b3714ec45282770b0d362e1228504936b2c2c5a589b50b5d3576006815f042d33fe3a78cfe9aab1ce482a87709a7702fc31a4d1d91da33f644f889918b932fe4518149237223b24c3c42b130e029c1b7832d06561fb485b8fe4996f045431d915f0ce132d63bf873d0f9131be62d80e901ea31b64898d2900d6065a62dc199032a01d44894c59a076471425280e92911300e3c58e4a9797) (ReplayFast.packedGroup 6 0x186400785b30c5a17a412f92f90cd612f2770c8c91dc128860d98a20a29f01d4035920898b3220c47691a517662ec43c18789167a337462c914ea89f220c6cccd99187150a67608584a84309d428e8a6ca6ff4dfc25e48d5919217a446a8bd8a0931adc0ff47f182961e2c452804720921fdc80a8c1b00ea1fc45bc8dd50d26245e48b869096a3018c6858b510e2d507628d88832839504e0778196945323240478063034e04e40b08f29148643422d4c4251192501c51485a8a80b25241c451ed945206b28dac51b0e79409e8f68f60986323243eb902720d92f5e2fd8bd6866f0cdc74047f791461e2c8d2473d91064c3c6e08b951a52314c4fe940517be504c39e91b50f0a46943e5889919fa2dd44aa87f7155a30c2a09c7cd16ea2de46638bad130623b43f98cfc972b01d45ca540598c6314c4fe91b50f0a46943e58cfd16ea1fcc663897c98c7318c3e651b798362dfc59e8d03261e370473a91b71f553c0e9878195028a2f42533c015002e3c0c146473f988a2ab4146828307661cfc2788a66a7e7232472851d39e4e072ca46508ba752474a7e4c8c90b8e3f2430d85b321152d7e5af8282a6e727949b953e998a633f29eec4370b2125ce756854b13ca26b415e82cf10b207a44b98be2a7b724448bf4adf93aa1b9a502ca0515bd4f668f28e529f8310b47e081231c0a24cc67a81a6a78f14f445189af135a49f441993daa54709dc9125137824248b225dc4bb226d47162838513167a340c9988e0b159647149518b88a77b03bc0ca534989a64d229d9c4c5167a028c6818197044a0ab49e053a39eca1f929c9c52f0b092b7663f841719320cfc0c0838d01b60b8c1968d650fda2b7422a44ef90b613ba0cdd1b503361af29c7cc17230d48f644194b3247a41828f5c4ad23d5408e8118e0f1ed9483687a82c724194dee9bd88eca71b04f44fe537d9e72236c0be8fe2a6f74dc45d94f53882e4e447a98e3ea6e32cf43ad81949a771cac69d536f8f5e1334101856d182e014c8cc5363882e0dba8b4d37d065605dc048820100ce3d1c8b4914704c21c048b885a50d821b6464d534f982e1ebc96f8d229e2b3c544765345a30e09047b0915d040a457a83fd07f0fc94c0e14e825f1c6a4c0a99ccb011abb34f42c88363034d158e023855d0ac6355c62584c919ea09846ae532f8ac64c94625855102ee05c4731800f05f60d022a9c55304c2389c14e82d900b63d82995c42b008e164459b8c4b19a609845bb8df905394c862ae855502fa3ac416c89df0f6d453e8a787cc882705dc195841708264392981d197099a4662980c201170a45a460b92df851e3bba209c4d322e237cc20952b1890a3fb293ac417247f4b247295197853a372413092b0a2e313342698454a2d337cc0bb8992a26304ac873c17d1c9a439a6e1cdc3261e44c288ec89b11421f92873c4171e724e4283fc86f25be225c6cc50178f5e4d3a797c9cd11f13c5691f8bb28e63260c4c087311d313bc63a88f2e9caf106c0d681a9004e24ca5c2cdc922ba073c0e6817720da451a449cb85112502e606180b9077132b605f80cb0771230675693c709a920a62e88e2e8d4f140c65e44fb93c245c223bc0e9027e064a20cc26105a6104a19ec9110dcd083e44a88a324ba1ac20dfc51d098a391457c8cc7130623f410740df91460e0478540bb8ebe1d943b38e0f0e7206fc83680bb00c60cf420c883f02ee05c4007817d01be15742db8673184221ac1e780f91d6e2c9219ec04701be157420c86e900c60b641229017110603e41448a7114e6342c5f78f150a7e4f4c107c82711e1037e0b586a681771ce470787670eca10640df875f20da02ec414847700c6037c19e84fb0dfe2304107433d8e72383c3b38765083206fc3af906d017620a423b80f927fd037e07c86e9027205f406f833d1d3606542c4847d146e12dc2cb420f9c1e083c10687390ece1d943af906d08ee03e410b82450512311457c91bc9183383c39c87670eca1d7c836847700c61ba4295856f0b0a0cf4469919689f711dc07c86e9164a14ac2c28afd067a342c0be84fb1e2a179a23bc0f91106305c10288c108ee2c9611f82db048a04e483f828888ef14ac6f9858509a62be472b847704c523061028c1700c6037c5d288d31b7d20a694384171c7d07ce3b28e0f0ece1ce40f94597910631145568cc705120ee44c08735164907ce07c80630dd2037c0f991bd067b03e44418af915fa31146638d0b05120a344c0930f1b82066478a87351da107ce60b9023040a07cc25384d30b12234c6f98af9118236b206fc0f911064ffc60b820503e6129c2c483cb15f22bf4034806d00ee31145568cc71a162eb4778892f288e4c3c1b088ec8177018c3b2875f037e41b43b384191c1e1ce40b5922d0352069420d888321ce165c05d856f05b245a416d80df040a083c33985fd08aa16d463f833c81771ba405d8ca928e6081465640bb95f2311466392ed1302260c9448949105220ac41b8a691b8a1b3c05d50e7908626520dfd287037d290e4ca85b71266069a0dfc1bf245920d6054853d0f3a228c5f98af6837f1d9c3b28419037e29c46858c4515f220d402382751c1e3c544ed827503323c2c0349302906b1d9c13a8765015206540cc8f0b027648cc034911d21fe4cb20dfc76704ea1d9420c8e0f0dd21ce494f8289051a)) (q (ReplayFast.packedGroup 6 0x82403188c901b60e14453814b017a10ac3f885530e421e143bf82811a163aa45bc8bb10eef1f3447688271066013c47a8749139e38ca140c2090aa61c843bf878500c602f43f885610856052c45388c91b823dac515828116f22eb447688271066013c6fb8fb111ea41443618c2519d11c860a58063114e1f2c8d28d0f10662dfc5bc8075167a375448b8f6a8aa708240a58063114e1ddc3c2877f0aa628d46858ea91b4a2de45d8868f0f9a23b4427882710661c822a9c20900c61ddc3bf80bd0fe215840a588a7119237047b58a2b05022de46ea8bad157e1a3a140c2090f0a1df421587cd11861ce42a98b90817b08240a58063114e23242628f4905021f7c3c2877f017a2dfc5d98bd30f9a23b441388331b02013c5e088f50d8e319a05ec20905021f7c3c284c50296018c45388c9167a028c5078d031b823dac9a693c10b1228ac296880f162634a42f180bd10320fa2407ca4f1c161184a5a47df8412052c03188a711921f2c8d28d0f104e20cc5bf8b7900ea01ac59e8d031baa3dac6198691017e1f7a140c4c50412052c03188a711921ddc3bf880f172e1f345df88ed17662cf46818dc11ed6162405f82811456042a5dfc06304122e5c3e684c5109e2efc6858afd0b1225e4413883311252efe0a58f6b032e02fc8a74b9780c6229c5bf8b79167a2eb47b58abf817e1a82407c20900c61ddc3c284c51e92052c453868f104e20cc5a08b3b1b4a2cf40518d03137e2e9c5b98f6b269a4f042c488ed0f9a0a042968c331a8a118423194b523be319a3bbcbbf0d310e1606d8209101e0e143c58776901f105c46493250aba28441718c4b1d020dba3bbc417098a34c42958f8e870b105c2b792c911922e5c740800f208e0bec7d6939081b7082403188c9070a229c0a58827106601045468b4116fe2ecc476867b0d220b24392877d0f0a1dfc02788f50d861f343a485ab1126036c42486448cf7082433d87ca8e4b08240208a8d16fe1f3439c8674809f2c4c71785e310a2010c02781971afa0fa2020c0631066209c10488a71b2e1c943c2877f0eee01045d988ed109e1c8644993cd18b901060318833104e08240a588a711922cf45078f6b032e28ac05f8bd100820fa4407885d1afe1c82392c063114e1a645a08da5167a2e9c5b98f6b0f9202fc39286a0859308245468b4100c6229c0a586910f0a0b240238bb311da2dfc41988271192171c295934b0ada36bc18a83ed157e33dc7548af71ed6065c5158c330086230c3b89196a17f402c6e44d8191924d342998af719ee01241f588511bed2a3603188a7008e2324681934d1433052c59e8a0f1ed628640cb42c98296018c453804711921e2c164869116822cf45078d03032e4d3450cc01300862f4404480bd14320fa45468d80870b23242e39047272205c40bb8384a14310c49f94fb7871a47da7d6d30506d53e3e9648ae09b2f018c02382091192229c0a5868f1682369459e8a0f1a062e9c7b58197269a23b40098827106630cc449885107d201040448325151a2862619d34d00c621bc62787e51b623d943b6c4b90b110eb68af876d07592db620b838d1e622db25cbc00d15c12db620b8b968eef052c3bb80bf20b206523bbcd970d43018c476882710662db234cc8a702961a4a25ec4bd1fc517de053929a897b134c8f9420980c621044648209097a039473180950bd619ac2ec8bdb23c5176646485eb011e2f64357877d0f6e4c1c0bd44bd8412232425e919123c512f610488c90d3212f431d8ee11d0217dc86144bd919212f43d88cb90bb11a6610488c9185612f43d886c1089f16cc33942099192023c1048e63012a17ac227866b1b261a6437c86c111921b5234cc8c9181519ae4648f8e889f05ec01181788413232410482a70c7218ec7708c2b0d321a8474086d50c2a1c7c2db85b506671bfc00787ed0666019a153c8c9011e19d433985b30b6e16d433c802325f218b415342098cd623241048ee11856113c2fb90bf17b117de46485e70c1225dc765444f919219ac104863b1d0218e46158ee1089e3eb42158e3f05fa0bec3f6862d2411113e0be8417272211442278f3104d2428416942099192023c25e86730cea16cc2db877725f2082455d85f68cd72324095866b1866478c2da939b0ce6457c31d9452986719ac09588c9186618ec7708c2b1d023edc861c8c917b21b543d8871e986704ac46484bd153f1ec48af85d98bb21b02335c66b011e018c10891cf26fe023c031866b042204ac61988c9153e18ec7408fb70daa430c5ec4fb79192179c3048fb6986730ac619537f811e018c33582111dc230ce09591cf153f232433a8a9f0ee119ae09588c90cd61edc46a8c330c7218ec3f68e810b6a44c65408fb7a2be3b2a619c8c926fd30ae46494548cd7018c898866b025623246158fb7098a14ec7d68d370e7219d46198ecb0c761a6435088df0b6616dc307881f0e3e003c37f80669f6f04ac4648063085638cc4ef87711e7247447df8fb69f5b2324262853b1a6e34c439c877d17b218247654c2ba26219ac095808f1192018c615842b1c663ec44ef8b0104123eb49954c2b9192131429d8d370e72302c61586848f671ecc5ec54558c7218ec7408c76a39f19e417e88c90b6a105c9cd91cf22be514e7408a80a41317a480c466b91922fa477088c90b8e04ac605861b1956) (q (ReplayFast.packedGroup 6 0x46945d98bb10f0a2cf466e8b95261e370452f448389060fa20c2c32b02ee061224ac4c50929003646486310b6602f40f186710d0a00348fe4631817a078c33888c90c62185a338c06300821ce474e87cd10662dfc5bc8b3d175a2e549878dc127d223b2318c5cd03c602f431886e10c3a19c2370c14b00c6229c020868f104e20cc5a08da5167a2e9c5ca930f1b82472c6ed463180c601040f180bd0ce218bc2b786310f6a1c2438386ad0c1f1914610860e8d5b234443389c88c6318c431f86ad103a17ec00686448d5b15bc650463f86560cb42fd46318fd6234443585fb065605dc7cf462fa36e4f443fb460f84be0b7224ad1b50a36341a0f1c8c903c612540508e810c1e18b431d93a9196d125605f8333919202f42d985b70b6a182497c871f0c5a3874356833283c7232461581e3014218b49d4827fa2be19d20f1c8c911d2186a05fc8c9226102f646480bf04fe02f408e91e717d2080446485c7230e3bbc2698e7703c502f605e8063017e023c45388c90082171c66f85b70c5e0fc6464863e84ff232405f85c70242435c66f40bf817a018c02080bf07e2039413f8631017e0fc413f80bd008223242e38ee10f6e12543368553112a18ba24acee100820fc405f827f23d2018c05e8047088a23242e384952736478a24ac7b711aa3e14316802f284d09fe46485c71ec208047a3934b17d23bbc147827e87e302f40318041092a0fc407c86319ed6342c7548b7917621f2c3e687851db10fc605e8063092a229c02086310e720fc43b8463191922fa446485c7232e13349a24495817e02f402088c90b8e3b843db84950cea154c44a91e30b6a18be540860a8b7f40b460594268aa7010407c88c917b22e042f381952612352224ac7b71dc2232424a867523c64ae48af449591922f6435885e70c5a457ca0a40bf817a018c0208047119214ec452941d0b7e3b8424a80e50aa61464a2f8e9b13ee2bfc09c803d027a2f4466e93a9017e00443e58d49236629622a9c0630082011c05e85bf092a23245f485528b7f405480e83b10fed154e4648c0b1ec1125603180bd114a0104023853b283a232477084951d3604e484544959dc2018c05e88a50082011c29d941d075b1dc433a40bd808218bc03180471192171c05e8631075a03942a984950b7e12b425c87cb0f9a1b843c2874b23e223d46d88827106638bc7a8887306f649ac47645bf9192171c33d8631075a154c07280bd008218bc2df80468e43005478145538ade23247b0820102ee3f621d6c67b017a010431780631192209c41983ad01f212543e587cd0dc21e143a588f51ea238bc43988ed17522ecc5568b3d077a066400b8f02892b010433d80f90c6202f4317804711922dd45bf8c45167a340c0cc8f030b12161400a84ad0972154c7f643ad8c6215bc46485c70e420eb424a877d15fe11ac66e8df9089d1c864648be88cf723242108e508c6301043178063008e02f441388330fee306c4398b7f0fca340c315462f808e146491d91688c5744fc88345f78a6236c22dfd3790b122be457e8aad1a164c3c7818015002e0ecc1de88510e7d154e2768282892b15bc46485c7008e01041d6877d08d6129c227923b0b1111ae6049182889f45c4130921b05310f4e00b83bc875b010402388c90b8e30241d6817102ee003c9b38f270396129c160863105310eb62b783ad228e507c7d04209858a3bba05ec063008223242e38ee102fa02f410480bf0cf216d430a85eb1736513c7b040bf919202fa104c8c9112a02fe5f48fc8817b2324927817d054e1ac422792f88083018c42080bf02460394104930d0082011c05f812302560394104806311920b24453814b1ed6154c6858ea90e422de45d887850efe45ac47688f5104e20cc0274041817e048c0728209261a018c05f81231cc600ec072820911920b24453814b1ed602f451a8d0b1d52010467b8da515fa2de45d8882710664d344768c330cf6224c34888510f0a43641f442c99cc6232404a832b082e05dc7988281882e37cc9ae840a817f018c42083d30592011c05f88950412232421582810f1a05643e58b791baa1a4c39085be85030b2421580bf0412018c1e98577008e225446490a10502154c0a58d0b1d521c845bc8bb10f0a1dfc3bb43d380c6210424a42c980c6210416488c90bed0b26031884104120b243c6846a859302fc1048063092a15dc0a58895119202f40208a8d104e20cc5a08b7f17662f4c476867b05921a4439287850efe218c6c0804f07a62f0447a881b103e1f3439c874b0d8e319c8cb84a722c9125620b80bf119238fc1e68fc51fca2b8417c82fd07fa100c1c58e8120a61fb422a881d092a019a25dc8c9097e12cc5688db1162a1f942f1862b0c5e079c02184ba82170014021910c817f018c420810b017e10c446485bf814e06b2085c20902161e3405f80630b7e1314698853910823f022dfc063108202fc46480a52535042e05f806301b7210485d40bf8412232406d85bf029202fc6c287f0817f232406d85bf1186018c104911516f237545bf8b3d08d610ac0a4930d1a1e3c2c6e08013021602fc34888a7264a28446258de89187036c46485bf0fe3011c235c7cb08d62dfa3efcadd1fc511ae031820902922cf4681819508d60e143e58b79175a414444e4385a6623d943b68f65272636c206dc0631082) (ReplayFast.packedGroup 6 0x2f646485c7001a1c6c3b387d726a2186c380913c801b018c420800c80832dfc3e5400d801a010403188c9017a023c053878d022205644538115008e02d488a91a511822dfc5bc8827106621cc0518dd50d221a4c2e686d50c321c7c3748df70976042a08ac08f00c6229c0ac80410f1a14e408a92252546146457c8af715fa50a46228da5175a0ddc1d5869125aa1a8208ac08f00c6229c0ac80410f1a04843714111801a02f4047878d1192029c210811502f20614134827f023a04448f3893306563fcc90388d10b6a31dc540897724861c7a13fc8c9017a108400680a7034a05845218139011e1e3488a8b791baa19cc30e90d10d1909a600680bd011e44545bc8dd504d2047446480a708423ae2134c421001a23240538a28830b010428c8b8a82f3018c047911516f22dfc681878d008204842d481a717164cc409c88330a26141c7058f510e2d045605e80bf8842442205ec00d008202f40a380bf0f1a1ab402385391d36045205fc0bd001a01040318185017e09d481d8d0b1d522de45d892f71db21f3205fc8c9001a008c0bc82690c763a0413f80bf0c2909fe464863b1d0230ac2da860923c6430a134c77111920cca0bcc00d00460104464806318b22254187800d004609a4464802302f22f642f3827e830b003405e81470046010446480471dc214e474d81850ee20cce1d680e51ec217648f791e2830b0104031851b1e962bf457f8bad19ba4bdc6ce87cd0e9238a205ec00d017a06143c686ac830b018c0068041017a16540c2827506663ea426285190b122e2c57c8afd0f121e0c6228d0b25323f1c47a43338082018ca2788830a4a1d4463188271066214c5cf418591b623240c2830f8c7630ac74090c30c1202fe05f85eb1ec1061646d88c9030a05e4134c0e50bb23d8205ec00d017a09a413a930c84d3003405e878d022b1f2c00681490f1a011c031804111922dfc5bc8b3d1bf637549878195032e20cc07a8bd1008600fc43f86930d1a0adc2978cfd20c635cc12d40bd808e0104006811504ea146405e82690272426474d8d0b0a6a14bc57e8b790b124bdc25c8db1279109a646d8ee11192171c35887b117d239dc36041159dc2232408a88db030a409c0bc4185a01e2f642f3915e82f3232454f4115801a02f6020859500c5003605e804100c60034047811502f213140c28519171616243c2877f15fa2bfc5d68cdd22d638a20c2c0bd001a05e4262808f00c6045445380411192029c09090951a7a16dc8d488ed1766340c2c4923b07e105e621b93f2822b19ec006c0bd0082003407c8269030a02f40068269061e045446487b702f246c4199869b17b105e6464804101f205e409c862d032a16dc6858b79254e1f320bcc7b7119201040318f851b2622540bc91e2861f010407c8063061e2dfc5bc8b3d175a2e540ca819912c200f49c6430f8f9645ac7cb87870d9109a6020800d01f2018c05e8269022a00340be8333061e493a199c8c9017a010431c863b236219a4615812d1d024064540871f005e17a436b8f16861f05f44648041001a03e403180bd27520c3c3be92f90f9616cc5ba8b7f16f22ab459e8bad172a450c0ca89611066030c5458f4311064fba187c17d1192010403186b11b26083c33c8179a89e2e6a08ac041001a03e405e811502f206163568f6b0f0a1dfc68586c916f245aa0bcc1150082003407c88c9030a0c3c3db86750e72154c88091e300d216d40bc861a861f061408a8063114a0c3a0c2c8c903090c3e02088c9054e19d430585e70f650456020800d01f2018c05e811504d31ab43c2877f04d21554262851926f2162403a806b15f22bf46228d0b25324c3c6284269808203e40318c5f0a4a4c2439e41e384d21c0a08ac041001a03e446481150efa4be40ec85b302f2232430d4115919204540c2c63b18563a040bc411582fa04549274179919202f41998ecb150225da08ac2a70d6100360318041017a232400680e51ec200ec08a81790d5a229c0a58f6b0f0a1dfc51a8ea9104e20cc67b8bb1239631746fb8b4f164e1b8454786352442120c1874179919202542f5817903c50456464800d1ec2025408a80e5017a0104031832b02ee0ec433886ad18be1df42b7818505b6082c2ed860f0e3e1b5c24a9375131a25644d9839d1f3d12563188495112a107c7f9460f919231da2edc56f0fd6234449b8f9f10d227220c2c0950bde06121d8c177119202542f581e38cd63fec6c9400d80c602f40f1867107620034356877d0f0a1dfc30788a70c6219d436486c30e3e1bfc2ed8645184238b22edc5db1b911b26031804111ea38a475a8c6e8c1f02f40f186ad0efa19c430786748d5b018c02087cb16fe2cf45ca930f1b8220cc6298cfd224a4692307c063008202f40f1862f0ade0ec400686710d5a1b2438f86ff0c1d1b2636c8db50c891ab62b780bd0d5a1bf479f871e892b018c24a80408763018c02081e3017a23240348e81016e0ec4453814b1a1e065c68887850efe28e475488271066334c5d88e2923961a8436486e104421a160268df687632324740825f00d202f4031804103c619c434288830aaa13141d89317044d0ec652d8cd31a162bec0cc83b10b111a164648e8102e2018c02080bd0c5e15bc12f80b700d20b643be81d91a1e469407a88271066051444c8dda8c63018c0208883242e))))) (q (q (q (ReplayFast.packedGroup 6 0x196032810b098602fa032c00d00ca02ec80b410b806603a401b814b00c6229c28e85891d7a2bdc57e8da51a162eb47b5883320a203cc07388271f7a317434c868f164e34ea05fc00d00ca02ec3d788c9094e131438d85c7048609043eb86df26c101960318841006603a401b814b0a763a6c01188c9001a01940728e6310460254262945120450196019806301d200dc0a5853b00ca00343b28023114e232476586751fa2187426293c110462bdc57e80f301ce209c4198cf71b4a342c5d683ed0d1e1a446e088ed25661bac6c04065806e008c1d6835e806f003446480370a7e003403288c9006e27341a24087801a27343b288c913b6480c30d4065a50e00cc28e8087006e03a4464800d014e108405f88830216235c63f85b50c362a0430a871b0bf60194262816706d616240d382df15f2039496c410b817e220c04384210066147408580e523ce059c19592851d6613141b98b628217021c91640bf9f82021e01b88c9001a021c29f80bb801a03a401982751e1628dc6228cc71a162bf47548bb10176273435440bb80c603a4019851d1dda0e14654905117c614bc4aa8889273d021e01b800d1192021c4889376810f003401b87af1192021c3b283aa810f0eb4019800d006e1ebc2b780e911921c6c81189cd0fae147439c8e0f03e608144cf8b2505b652ec0728f5908a2114c05d84d705f500de464803709764a1c03180e91146042c29e879d0066045ca2f8af7199a26b44a18037001a0a9c3b288c9014e108404381a723ce047419586a31ffa2632043c03301d2042c3ce80bf0a7a045ca2f8af71ada4a5457d8cd3098a00dc46481391266323415e80110492079c0038a1b010e443208bc037001a0a9c3b288c90246106c33a8ecb249a290a05fc0bf006f03a4085879d001a0a9c3b28063006623240a48275022e011c420803701be3c2c413883310e628dc51a8c5d1c5e31146b68da5164e0efc30e93730cde19d42a185490b6e382c09681b3016e406c54c4037801a27543b288c9006e0b26731809513b9045e074879d00c6228c019853d1e1628d46858ccd15fa26bc49e85868217003415387651192042c9f981850fae41b48e881a1119200343eb8e7720d9042e15380630aaa03a4019810b098a045c28c93790b1201d40358afd1a162eb498789fd12c1045e153806310820b2400687650cea03a420b8fb70799042e153800d0eca232438d919f1fa2045c085448391da0ec69bd89ee822f1afc006876501d200cc46491d10cde47a4a0680d50fd6385c5eb410b801a1d94464871b0fae3f4481180630aaa042c08b8ce4854f232415383b1090612540df84bb884a3c6c4649256837f00cc074879d0a4a220c03188a30a7a131441a891d106606fc3ab8e90892b0ec405fd287017d120e1d8806327e6210421043b180660a9c292888301d2018c45180f9242e037c5d48bb3174e0d7c5568cc7167a33341d68dc110820ee4944926f261e2e540ca8fab0aba107c1b98d2902722a9c47a91f90f2e24744249405134d0a9e0748063114600cc1538123083644149f9879d076214f428e84c50b062be457b8afb188a35b46668cd3135a251400988331591004e4a4803301d24fcc3ce9295221a00cc07493f3252a048c0348013034e368c09c93868763106c09188c923da37c2153c2a707610fc648d8e94854f0a9c02380e90f3a00cc13a814900c6037c785887b10de28dc51a8c451ada36941df882718ba38bc59393730a861524705852303663bb45af43b180c60d7c1d68841265d0eb601980e900c61474262858915fa342c5d68dc120a2209c4198c5d058e3eaa1afc00d00c6011c469902286672844625841706de0da405082f9276d0a9e019827501d2052429e943281d34a1c464800d13b603a2134c8271bb505e64418aad198e0ee44be8901225504ae17a88271fcd03a6464800d185603a470787a50bce347c5ec812b054e503c8f1412b919219b426840e99856232400680e9234641a2090c2b7134a0ad208aceed18ca4a2207ac13b252503a600687d68067018c4208032817b00540e4408f91921d12019c00d1192018c0bc808f0a7e00cc072812102563d8401180950dce27548488269075900ce031808f001a232429f8179017a0ccc3ce88a3061e44dc373814913aa00cc90b909111062d4465f8ba701ea03a45fd806b1b4a27f4a5283bf162e401c4a38945229d00ce047800d119214fc1998179061e0454730841f017a1d9c14e8dc91a26329401985e4861f008c05a408f82f202f400687671192045404780e5024204ac7b0809504d205241af81951a162bf49e0853d139a2772134c8c9001a41a42f589db0b66185a047c1150efa02f40bc800d0ece09a429c93c115ee35b404791e12621023e006808f00461eaa134c00d0ece0454134913711920c3c3d3909a875b232404a85eb02f619ac6c943ab939a475a1afc063098a146c2c48afd1a162eb45ca8dc1261e20cc9f4921686670034464835e861f05e40a48063017a23243ce853d11464f044db882710662bdc57e8da5199a342ca5283bf135a370442c8df684ff209c4198e2e84d3003446491a682f300343b388c916ce04543e8906d0b6605e40068c30830b232400689da82f33d8404a861a822b232400687670e89044666981af0445042e464800d00c61ebc83688d323a1) (ReplayFast.packedGroup 6 0x168c32f40ad801a01a428d80fd015a363c4fb4275801a13840568e3504db099432080e2815b0034034851b110603f405681f324ce27dc0088a3722b211f45568cc5251a0ef2118c12d0417003407e851b094e082c27088830b120f2c57c8afd00f22ab46638d0b07720ef49878b8915122a9c17a8389120208c2105c4a724ce45c20f7c1ef0416348418183011eb24d5a105c40d1d6637cc17f8f5883df0da41b584a700d20f2a0cfc00d025a146c44180fd06e60ee45598aad1d522be40f78d6506560cb40f9820b22e211540cf837106020bfc3f6839b001d067e0cf800c84170e641cb87ed037e50ba0f9c00d0102412a0f7c00d025a220c07e851b06e60ee45598ea9155a2be40df819f06dd06fe2538588833f01a48254123882e0be417d81231be63d649ac41239aca37cc20b82fd05f63d649c8840b18fe19e41c68cc3024623720c2cfb1082e06149c883cd1c7e0e345b29162830b105c7ac82fb0682329462583fb06d104b60099047082e37cc1e68e3f1fca0e341c583fd08060bf417d84550fda048e007881d04163e9c1b180668027105c79c8012823b105c955408f9f763182031c839082e018c09c813f028a3b1c047852b0b05045e4a0896b1351042e0068621128a2d4a079c00d11521a2434393eb0b3e181a047c00d15f22bf4596940b1c36301a031c00d1072018c285808f0a6e247c07c80f701e62d54454894502132fec4d440f981d20642079c00d18ba03ac5d085d3001a1f94773822514b637546f586070c9a167c34687912501023e0318f6521fa023c0064063801a018c29b858315f2331c4c08983078e4302031c00d25d6018c5f885d30146340c1128e890b05023e4548b3e80c70034975808f00c62fb42c1883900ca502a074c00d146e28e45968cd3180e07bc84140e792621b9a05fc2fd100d02ee7b9800c811f00340478191146e28d451c8b2d1b4a37346038fff0d1d023e006808f0c0e2c6c58c8cc71b4a4bac328868e811f003432686570d1e3a846638b3880c72bf403180879a160642032c5311342266c6d88901128226fc5f5897c80c7003457c8afb198e373497586570c0d00de82380130067105c69082fd211a3292009cdf3082e4b247a9400d8026003401989d50d5100ce031884100c6004c02380e9006e229c01988c9010e10ac0328739017e023c0ac80bb04ea3c2c51b8a3514723aa44138833188a33dc6698bb1253e41443f28e2f13fe2aa407980691d0202dc073901f07d215147058325097e5122079c013119200340438065017e383c387842b0c3232ac2f685ef1c6e003a05fc00d1192383c3878e630cda02542bd408f81d200dc04380132142052c031800d11924ddc48880650ebe383c39c842b008e00cc4538827106602fc0ca8a37146a28e47548c4519ee334c5d8828b20a21f947178fb113fe2aa448a8f67011e01a474080b701ce407c1f485470a82382c19284bf0366012c10f40e786e60e1c8d684f10511023e00688c90e1e18642f7808e817f018c01b808700264284074800d11924ddc48880650e72011c01988a701e6039c05f886f128a41445d48bb3174e331c59e8ccd25da25ec6e085230a2224e46948e0b0a8e26a205fc0870026428401980e701e6018c4198827006e03a400688c926ee244402387e51c5e2a2c08482f3146a3aa467b8da5199a02fc2a385411c16240425f8523144102fe00990a10066018c413883318ba0b1c07380f301d200dc0a5800d11924ddc48888a71dba01244d1868f0f222a62047c03701d2018c006801311924ddc48885770f521c3c0198619195617b43849031001e1fb4281839510d9021e00988c9010e029c21b81ad0356479c08e805f00ba2f6c896408780c600dc07488a70066052c07c8ec880cb02ec01b806500262324006806304222444164800d00262444464893480cb232400689db001a03a446487d70f5241b42d990411d96416c2f88e628027018c4208013011e232403280a7010d023e0478063006600dc4f38af71ada02fc6d28cf715f2331c07488a702b2147429c942911920194053810b11060d4c1bb883324de209c71781850c32173454c88f50f321a5205fc033006e03a412587932621023e4648065014e004c0068345011e383c3e98613163e0692047c00d00261ebc0474013a50e00dc29d806301d2229c019800d00261d9405f810b0a32160457b8d6d19ee333441981170f3a05644f284d51dc63c641a9946712a5045e00680130eca23243a2811701ca00cc009803700c614ec0068765017e042c28c858115ee333457c8aad188a03a4453877d20da3b8c36192bd0e4e49da08bc065002600343b288c9014e437a085c065017502fe4648065014e003425384c50e3609043eb81e50efa02eca25803701d200cca1f8d6f244902ee46480a702464a6a009c8c900ca029c01b853b00c603a44538033001a147446980bb0b022be457b8cc71ada33dc66680130e721d7c976819f0f3a056441a943f1e320fb448f804b064a0c8c547887b169d004e01b80630a7600cc28e88c900ca029c46980bb0b022bec6698af7199a33dc6b68af9188a03a4453800d07ee4fe41368159037e20d4a1f89e504fa268c94a8ee31e320fb4216891f03ce3a6464b89452566004c6458ac905de288a05dc8c9001a129c262871b27f21f6c12087051c1d)) (q (ReplayFast.packedGroup 6 0x2b5425c9013184a14a436e83cd09c24b5c22a85a519363ed496886fb1a32081c8ae4523801a02b41cd804501fa114c3e68b7f167a283c681920f21ea161c9a68a9515da2b5425c852909ca148c0c68c568a47003407e842f184a02b402284530f9a2dfc59e81970296191c00680fd0a2310bc46c439b815a01141cd84bb801a14b429983fb16422dfc3e687cb0e761d1c22980fd0976144443c888b0c9e148c51b8d0b15fa4ad46b98b8904b204f48814523801a483c93f4511801a01e403780fd07f62f4c83b8b8913fa4ad456586bd15f212e43768aad1282134623383bc8977003407e8199079628dc25c8aad1596382c5a58a870dd6181c41c85a30caa4eea24ac4c524cd0e6e006839b015a01141fd847d16fe01e43e687cb0e721cec3a3877d08a603f468d8139122623d43c390be873702b41cd804488fb00344fb858501fa2bfc2178cdd19d90e6e614839b08a710bc51d4403801a28d46d28a37165a1f9431091ff0cbe198434786eb25a502b641f80ac854f0a2c8b882a687f700346818b3d241e4ad21efc26122e10f6e5c48aca854f4dbc05782a726064d2c1e281cd19750f569eb8302837f36c47058e2f165218dc89140ad815a275c02281bf13c232141808519243e0e6c29d83ad987a4c621cdc1f3098a3562180c7690fb106fe00680ad13ae011418080fd037e14647b58a371a16311457e8f7b0f5e0eb429585330a5a0e6c7b88739186a0a241228dac873713141cd43ad82963a6a0dfc301015a1da40df808103e6131451c8cd322a50d8e0408e6e8603003405689d7008a10bc18080fb06c60eae98e83968737003451c8cd3146a369451b8c4501f6052c0409265278a08946d88ac514960e6435e81ff0c3e1d0c2e9943b0d190e66006882d146a3694377883923fe1f921cbcc25079a38fc3f6886904350d8e7b58a3519ee052c29d943686031da461292231b9102b60568275060227441b18c1717490d8e00682750a3603f4022836314c228dc7b5436384ea01141b1852b04660bbc1cac06923310bbe006852d0a66052c28d888301fa074c51b8a3514722ab46638da51b9a0ee41ed83d5072a0bbc35d85cf105a181c2d18a1485df003444180fd155a0ef4596814b1c4a0bbc3a0875305da1e845494395801a174c5008d670d1e1bbc39587310ea61e82119c7af22e209846d6823f078a08cc47c4363801a09d407e8045068a01a4037807906be129c47083c5182e23e21afc51b1106160457c8aad198e0bbc35d882d14290d16006851b110603f40e98a371a162ab46638afd20c240942c091eb22b236c45f19383105a1f92180c00d015a09d428d80fd008a14ec17f830114c22be47ca430193c20c0416484a722e2134c2c092c50bf22bf46859194860308148e042ff801a14ec28d80fd029622d49eb82c700de01e41778ab915f20fac2c091eb22b244aa177c00d11062ab459683b91c4a0ddc3a0938a858f14ec0e983011a162bf48f540ad885e0bbc05680e7001a1474022853b142e346c0a58f390bf1014e0578053190a27841648f5522e244a471a92c50fa64762056c0ad00a602bc21782c705fd0c8e55c8abd198e2fec1814301829622d49eb81d3146e28d46858cc719ee36946668afd07da16048ac830106062044188c00d064a27fc9dc4303801a3a843a99011135224ec4be4301801a22d49eb85d306421a3c180911928490c0600687531072393a177c00d015a03ec05782ef085e0bfe9818763078a41b460b8cbb230e4d9c1488fe905a90bce00686510ca63a82177c00d01f60b1c02942c993c23d5471a919880a70a2c8b882a70406305c2d28053013641b2163c42f27ce45c2153c28b08aa02bc60b904e851709840578235047d02b60068045051603ac07b80fb054e14ac05642a7801a0204262883927822bdc57d8afd199a334c6e68d0b044a089c90790f5032e34a44fe814b149e291458b8c85286227440e4858d088e0f7a145c4c50102011473d853b01cd071e2488f3909b102b621780ad01cf274464240ad801a03dc07584c5010214ec52693c113c22bec57e8cd31a1608940cb81e5038d011609680ad107e107c970800d1106011c04080fd01ce1d34867883916ea2dfc5968cc7167a028c79286610322168c062828b028a0114112882d127e27e42a6428b801a19840628b59145e0c440ae4275801a131407e851b24cd07663be8f631972355410291ae837f1da4981419f8ec641b42d58c1722cd02b6056883f084502b641f800d015a27d40cf812d01fa06fc90f88d9119623343c581d90f960dbc5bf8d65167a340c22a8dc3227e1384705826d8a261db20dfc19f015a04b4253917109c2487c46c88cb119a1e2c69887cb0a6e2dfc59e8d031b860ce40df4231a0da0b620cfc83f015a04b40f98d0b16f22bf40cf88cb119a26c426281f31a162de404093791836275c3b4919d131507be3b4829c833f003463089d713961f343e58e750e8e3d6a056c83f001a04b428d888301fa067c0f78d65065602b416f8355077a2acc75481f311b2348446689b108120c04a17826d08a902b6006812d01fa146c0cf81ef0656359446c88cb1a4223344d884090fde08c41b8806904ea115422b80ad1c6a02dc0068d210fde233428d888301fa0f2c82589f708fa28dc6c78e0b155a2cb45528a8707720ef41c482f50c42) (ReplayFast.packedGroup 6 0xd8c39c942281e70034441851b146e342c5568b2d15fa41841dc858123d60ddc8ac81be80cb0114072853b06c604947f0803b040201944f082c90c5a021e962917080cb003429d804501ca052c45a81d3058e153451b8a350a16145c5968ccd00c63b7c712887512de0fc44d44063801a1d043a989710d7a3a344d44055808a108c02a88cb0ade27443d792c9138e3f8413a936f0466067c07987d51eb23974388802f28da24da02ac05504ea018c6f984d3010e0e5403240879be6073426982c9040a0b0c8c94065801a018c6f984570a560154441851b04ea01140728065022e446404386b7123a1e5c2a68ccf1d22051409f8949095a082c5654087810e12b417883d5160d021e2c0836915fa05140434117801a045c48e85cf0f2e26bc5fc8bfb1b9a37548004117801a1d4c3a088830a36011407286bd169629a408b8581095a40446d883d508ee095c41c927f06f62d5456943d5946e28d46638ccd0605045e00687410ea61af4441851b15f22bf45568b2d1a160ef40c98477028a2f2c4fe865f05da2a5a032c00d00c637cc22b852b00aa220c28d804501ca22bc454806522321f9454580bb210600040a282f5147a064a05dd1ab0019019645488af00aa09d402280e50176173c3cb8065095a045c0a2813f07ca082e00685cf14a2314c0fc85a31561045e0068193146a28e46d28dcd02133ffc3464065801a011402a827500c614ac6f9845701761d4c3a088a9115e220c28d80e50b0220e457c87e50c922ab45968a8b077a197c2d182f480c7015413a806300d24664006806300aa146c13a804501ca129c8b884d309c2098489d921b022e0194084911904150da60068e2505e22cd429b904c8213003402a82752276108c3a08753021224742e7879706d21a4c34593950c424dac3244369967637544df8bfb1f71042600687530e8201e4037851b008a0394a6c86bd14d227f412c813f06d2160429b8e99107200343a9874111060f544be8bf117da03346ea810887ab00343a9882d1b890da60068af915ee2cb45098da5224604261be80f98d3a1a3a032c00d00aa09d4269913b094e01bc441851b008a0394457806521062cd45988d0317da160429b92ea80cb015413a84d3227622a445784a71106146c05d80f90a6e019487e40f9801a1d4c3a0805504ea134c89d84a71106146c02280e50b022be441c8605165a192432f40bb801a1d4c3a088a9115e2d2c1f2406380aa09d4211804500c602ec0be88cd01e502ee211805504ea018c08488830a36011407290e50a8a28dc51a8d0b155a331c6668afd077a0ee41b980f90272051409f80f30816348418a87ef285e034416c89930efa41b40f286c3271202ec1b440f99106146c1ea85370a9a03e4750454d8b9e1e5c6b343d58b02456425683d481f300343a987410a3614c429b80f88a8b0034211806300aa09d48728109033e220c28d804501ca064c23b8139028a03cc69087ef285e034c068840b05b2264c18a877d20da305c0f286c3039e02ec1b486bb271224742e78ab117ca192c5574369801a38941788b31095a14dc48f8ace817700344418275008a03943a080ba8213011444a80f3182e259a079d2c91bca034c60b936680c7003402a88830a3609d4211804501ca129c8b884d309c2098489d921b0212446408b806306d2064c3918a371a162cb46638afd0cca26042c0859f01e50da6006913b027205148a389930efa41b40f286c31d2214dc1789389165620b484142f1801a3a847748e24822f003413080d3004a04c460b902b2325042602a827509a645c439c90dc81f3003444186bd1d3236c44be82eb01e7267454940bb95563a0c34e8aaf0c922a5a031c895115e22a49ca8193146e342c6638afd0b0214dc4cd897d11fa4f8a02ac00d084601140928fe102263d6401d832b071e15146f9845705f23cc4753836900d2026c71a80bb00aa0164253906d05aa091432186c10dd20f2400688390a5603941b98401017e1ad43f68809104a2464084806310ea4ee47178a8b05e203cc0c8813f13fa168c73588f511fe06e450240f39472342c4df8afd128225d42c14063801a20e4084806301f238942858b2b165e33346e689bf01e6045a084c00d0e821d4c47a8dc51c5e22a45aa81088a8b0cac21192c9081634841e0809b0176510c05f453f8366520417a8a8514c5011641f800d008a011c04085450a7e03ec3a790568a7f0034a4790cf16fe2cf4051904b0a7e011a2a2c045107e081a29fc097166d081e21c89311c6502b60a5901e808b20fc00680ad040e1d3c022853f0f9a2dfc59e8d03269a223a29fc00d015a081c3a780450a470fec7bf41ff844e08941cd906503fe0134303439b844e089483286f30c0d081e006839b015a0114103853b0a6614b42be85230a36144c6168db1159628e46858bbb137e2de43e687cb0e761d1c5a586ed128220e461b4523801a10bc22987cd16fe2cf49078acb0a2e272c1d54207815a0e6c022852306c6081c28985070a7e01bc03c854108f64d348cb92b715fd150600685070a2630b45628e0b225628d4547891319ee315a29fc00d015a0d8c73d9101094e12b439c873b0e8e2b2c8ae8dc91696461c37492d0840f003402280ad0a460d8c1cd842f08a644043e6806900de01e45bf8b3d1a06483c7b581950b0e4d345768139094e))) (q (q (ReplayFast.packedGroup 6 0x32313d3b10019188e9dc800c8c43223c006461fa74a003230ace550019184e616800c8c1f410c006460ba0ba0032304d04b0019181e712800c8bf3419c00645f1a15600322f7cedb001917b6841800c8bcb415400645dba23200322ecd0f700191746321800c8b973b0c006412f825e003209ac135001917167ce800c8b6f190400645b58ee600322d9c77b001916a6643800c8b47301c0064131826200322d0ce5f0019167e727800c8af7390400643c7878e00321e8c3d1001915de326800c8aa7196400640fb81f6003207ec0fd00191536328800c8a8b195c00644958eaa0032247c753001911de2cf800c88b31d1c00644138ca600321f2c61f00190f6e3a1800c87ab1d0400643a58e760032078c0f100190e6e313800c8733188c00640eb81d600321cac5a100190dfe314800c86f71884006410382060032080c101001903de07b800c86d3168c0064105820a00321afc74d00190d163a7800c8647222c006431190fa003217fc87500190bc643c800c85df21c400642c7910a0032161c66300190a4e32d800c84eb1974006424f8cbe0032119c6650019082e3ac800c83e7307c00641d38cc200320e0cc95001906fe2e2800c837b172c006419f910e0032060c88100190156006804500aa04cc060845883170034099842f18c2045e0068133085e3484844838d07fa062c1e04109801a173c3cb8108818300340228055026610bc06080e7001a0114072851d092a04cc29d819f142e01a42fc80e985f2134c1b840c181d20304079c9d11ad503a60068055008a04cc8a840c180aa147402280e5033e14c429b80e9018229c46228d0b15f206542c4813f22b20f6a060c00d00f201bc02280e5033e14dc298851d092a1d6414480f3032a28dc51a8d0b165a369457e858922b203043c88c2681e714dc298813f022e0f6a074c00d008a039402a819f0a56147424a8759026610bc0748199094e28dc622918d051206bc12280f2833f003428e84950eb2285c6548d1b00de01e457c8af715fa04fc6228ccd1a1643fc4fe8237051229949dc88af123649f44d4879112920972074c00d0a6e14c4295851d008a03943ac9119026603a409c8145027e067c5658db1089a314c5518011070604bc1c68de5112a06f4538882d281506f60068d730eb2314c2d1909f16720a24198825d0416187c3c882f10d1617449dc419f801a14743ac8901022e29bc53989bf17de123a08bc00d008a04fc0a285370a6214743ac80e5231a0a240de8d2913fa299412e86bb05e220b49dc40e9801a14dc298851d008a03943ac9119032228dc51a8a39188a331c4df918d051203a40df819f159629440fc9389105a045a0cfc00d0a3a1d6488c819e837f00343ac851d188a0a246638001033e309c35c93e0833f003428e875919ce070423488751cf2520a074c00d1472334c3ac9265105a36340744065801a01e403780650a3a1d6488c858315f22bdc57d8c45165a331c66689bf231a067c9eb8e2510ea2b243c887131f31067e0068759115e22a43f289fd0c46181432e4193999a3bcc9c44117801a1d647508875277231746d88949049e335c4bf40f9885e4e446f284d3071a47ca079c0f320da305c04d824281e70b6406791f280cb003428e8759010213142c18af915fa31145968d0b066220b40c88145027e452c841405580aa275c03287af0601019602a876913ae011407280650a760d8c079406580aa275c022842313ea37cc07c81170102019208bc17d119a13ec4f08c010e121aca032c04500aa275c21189f51be603e426280e500ca0d8c24a81f309c614dc2898a391596334c6e68a47044a089c1cd90651c063a2207cc76901e73dc405dc76920da305c0e7823507be4b32032c4230ed2275c7f0898f13160cac2098fd312c628fa02ac04501ca015403289d101f202ec034808100de01e40798fe1022e14ac1199198822f0d7c253919881e703cc10092c281f343b413a8c8481770114072814b03a628e466980bb0a5614cc29682ef1fc200ec0798495098a39b41128f6515960e646a840f384664e3a05dc04501ca0d8c1a28fe1012208049a7406580aa0114072853b06c6019403480bb0bf2305c60440bb801a019402a853b008a039445a80bb01e6142c28b80f9110e21d44b783f113523e045ff40f9801a14ec45a814b27ae01bc7128f81166903ce006804501ca02ec17f8113116a01a429d8363223203cc35c8791182e0e942538e9081e7003402280e500de14ec45a814b27ae02ec079911906c60bfc7f080f9094e4e3a07cc00d10ea14ec45a814b27ae01bc2c08af715f633dc6d289bf07da03e447f8941105a247c18840f9801a1d7407c40f385e212b41b440bb801a14ec45a814b27ae01e403787410ea61af43ae89fd022e03cc285851700c62fdc5fd8b2d1baa02ea08bc00d0ea61d04443887512da3a0c34e89a9266a1a3a079c53b116a4f5c079858123d645641918db106fe0faa079c00d15f22bdc5968da50177197c300868e80cb011407280550a760d8c032851b11060bfc05d80f3022e04e460b812593c2387c2b482932451045e006853b032628dc51a8d0b198e33dc57e83ed23d6204497540f381ca14ec08b40bb801a019417f88830a3614ec02280e5112a22ac45881250176198430e942b032628dc0798cc71f15049602280e5022f) (ReplayFast.packedGroup 6 0x2dfc61484ad188a2cb46fd8d0310fe03d42c28bd11886005400c8b27050a08cc13a824b05de18da0f1c0df068a03ec0238555083e1f345bf8b7916e6461459e8dd5199a16543c78f890e8e16442538c4b09c2078c0a488a3294a0efc2508743073201d44fe8be3162e0b3c80341e3883e1d1c2c88c4b0716422433c841f0b224794625835b1421037e07d850101be078c3428497066e27348f183fd0fde1314381870b15fa342c5d68199032a19c403a806b027a09a2385d34d0a06161c2968e0a8e071c8c7548bb10ce2380219bc497112a14ec7c1833715fa342c5d68199032a19c441388ed027a050c1888c5d18a601d438d8e1f26a2179c61a468581f6052c7b58381104e20cc68582ef1c5e2bf49a685031c1614242968d1a8a0712e428a8588892f278424b89cd03e60ff429593c115fa342c0ca81390ea21aca24bc9e1114a14ec7c1833715fa342c5d68199032a19c441388ed027204f40a183110d6631742f38c53186a01d4241c71b1c3d0ff638d8ba4866f4f042c3871b1c3e129c4708c3483e727340f941e381be140407d81e3082e0fd41b6839302460cdc1b54393882e3594195832d07fa1d4c3f683c910c2392c17d8455001e09941c943f5882e14ac3aa8df286db105c964835b02461d221adc4170eae0d6c17c94191d010d6e19684170eae1d6472582f91e7211c41e4838d1de9078e241850101f6146416381e3112a23b45d48bb3155a2cf468183bd033206549878589002e05142628bd083c703ec280851905d2037c24183b10ade27343d782c7138e39244ac895706b6078c34242e980d20ba42e3435b92ae25643d7835b08aa0db43f3850286db255c4e687ed1c0e263c494890d0d810d6e4e68497125a24ac1b68c3511721fb20f1c51901f60d6c1fa8d65065a0d6422a89370fda115c470870303c61fbc2628245016e4de42c4806b00ea2be46298a8919a91a1689a8d65065a140e49b870b0a050ec6163867b11460ec2241c0df13c2120c20b86850cf20bf43a9836b1d020e348444753882e1d72342c41702fa4e4435886b305f217a48738f4d01aa1fb474086851e61120e280848311b61d4a241c2c70a02146407d875f112a120a3afc0df13c205f435985e7186a0f4e4ed8e1e81bf140407d80df207629b46858ea90a2a142457e8bb126620c2e3388db11139037e28080fb06163c2c6858ea915fa2ec499883d301be27343b2875f112a31fc47687ef104e0bbc3f28e2f19224cb23b2c4170a5632647c193c10ec70be41fc93488ebf105c3af840d1d8e0b8c661838b03023a04332905300be3cc461284551dd61fb23afc4171aca0cb43ab89c105f2255c79c83c90fda0e34342c90b1de9037e7858a35199a36946b6853d01be228c77c94a5104e0c44177827d0d090f4e28c82c710663d7c996430b8a0203ec1e98417061619e446d82fd0a7a3e0c1b5875d87fa4222185c41701f60c2c4e681f30a5632643aacf830d2f0be41b583f9882e0fe41e4430b81f614f47c1853d0eaa105c07d875d26c63594196840507f215cc84484fd07921fb443682fb06161a5c32b475d8a7a105c25384910b0e15cc57e838b1a164264759835507911d5620b80fb23ca1d543ac82e322c60d9a3acc417065a1d5c6088eba8eaf359420b84550e9e425a3aac417094e161c57e8d0b2132371c7638de505f211c41c68cc31dea3ce23a7c41708aa371c1c580cf07920bec09743d381f614643a783d30ea727343d581f30a563a6c09c90b30ea3179c4ed923483e71eac0f943d3858e146407d853d25064dc474d945f1766050409d8af912c22ab41e989fc8e9f0b1c44a88db26f64a0a280c0fb13aa14042aa917d058e1d341c0c8a707023daa3a6c9d513c237823a5c85d07111d261718ff48a03140456f47479ff20be420f83c907f210041994743829203ec0c88a351472369466983bf073244322adcaf5083e157c9308c4b071625648448c7f210a2702280c04713aa03ec1088147207628dc51a8a391d522ab46b689bf176219c43a182c71066367c82f88ed223a2d7441388a71c5e2edc280852b0ab6115c6d881e909660af415a872f0f3e1adc4908eae8a03229c3d5889503e730644ed81f30bce48d210dc42b1e7238fc1e6855b043614047fb474393aa45fa006d07500191d06530800c8e7f3bfc006473d9b76003239dcdb300191cae58e800c8e4b2b54006472398da003238bcf1100191c4e6dc800c8e2327b40064707a4320032380ccb300191bce5d0800c8dc728b400646e194ea0032364cc2700191ab684f800c8d5337f400646a19e4a003234dd20f00191a6667f800c8d2b3c040064687a8ae003233fcc03001919ee843800c8af315e400644a18942003233ad073001919ce6ec800c83bb07740064671a3920032012c02500190b46168800c8cdf52dc006466da2420032335d4d9001912d625a800c846f08dc00646699cfe0032332cc2f001904ce099800c8cc73e8c00646619ac6003212ac25500190d1e1a3800c8cbf5174006465d9332003232dd20b001909ce139800c8cb347fc00646579f22003232acd89001907160e2800c8ca7360c00646518cfe0032327cf8d001919367ab800c8c972d5400646498ff20032322d1270019190ea05800c8c831eec006463ba19e003231ccdcb001918d676f800c8c63516c0064629a5d6)) (q (ReplayFast.packedGroup 6 0x3c7c5bc8dd5077e104c3fb40df883e39343a393d8811f3ea40238adf0aaa4c3420f85951e3e2dfc59e819921323bdc729832b1d0d013e047804f068a0eb406f82d11efd037e0478391009e0eb426180df1396232c1a28f7d191d0b4626180fb167a340c168870a875b03ec047804f068a0fd2027c391011e03ec2d383ad09861bc4420921f00fe17940a58f6b146a33dc4178703112a33ec26f87ef1d7a03ec7b58a351b4a052c28a85091c1636c4717840306f6196434786eb009d1c0e0478391139a21046bc45e58f5e27342f246f1811e0eb42d380fb0a72336481d43ad8722023c42083ad0cfb1ebc26ac9db0f590eb604785a7108245d4023807f098e0e4407d814720f628d451c8ea919ee3694669840f105e0eb4a3d889519f6135425087ef278a2d2c2cf8be118ba2544178837916ad1796600870f1825169e1c880df11964c621fbcf511c150b8e42082e283e7236c0f94391811e03ec1c883f7068a5214023851f8a7651e21fbc08f07220fdc07d84c3104621040b9843f1e550fde1c88023011e011c4ea874d108245d4213873907ed109e07d8f6b146a33dc784807f098e28e454d882f029622d471d8a37165a311433484271a720a3441d81b321a5109e03f84c701f63dac51c8a9b105e052c45a8a3519ee38ec51b8b2d0cd23c2428f8d391076434a1c8c08f01f60e441a28841084e130c2f285a70f161f243958d3316fe01dc0368537167a310c7ba81948bcb130c1a28f348b4f233428c902e8aff1e3c29e8d32884f023c1c8834501f60fd6a4280468723023c06f89d705c6130c1c8921f00fe4de48bd439181be0b8c047853d16922bf46858f0b01be233498c42e393ae20520c5c4271b4d037e420808f81f6037c04782e3068a062ca3190591ed5075e62192b483170b8c1a2808f01f60e4406f808f03160b8c1fa842f068a14ec6148abb01f651fc015862d03ae231432386f105fa4abc165808687eb14ec1a280fb0a32388ca2f8e9b13ee1e043c38af9027a0fd20ebc08f05c62aec06f802b0c5a062c29d80fb068a51fc80c85eb001e236405b81d70a32388ca2f8e9b13ee1e043c38af907eb050c7688c3e85c7037c047818b01f60b8c6ba8519075a3dac5368d0b243e2bf48de42e3811e062c07d80df0046487c26288232632191c3f7889513ae321428c853b27822bf46858afb137e2bdc6668af9155a346c4fb8c6f172a04f40a18d6914ca2edc7628a89160a0b8c1ed849524d223d448e86ef128215fc61b42e3955a311414681b3036a0bd42d783b306ea1ab20c5c0df2821023e06f8685068a108c33e89f501f6023c4e58ed50f161f245ba8c4505c637cc1fa828d0bca062a171c9cb0d0a0d143c587c916fe340c6fd8b3d16ea2cb4622842301f6052429e8ef903223a6c94a803f00d2327428a85a717a2004400c82750c3a1c0c69082e28e073094844838d025d0b8e4e5842313ea0b8c7e5857309f213f484b886d025e1fb4067832d1cf90b8e2118dc70eae3f541718cc3071636840c0418b8e5e062a1fac42313ea14640c583f51a41062e6f993910eae3d6417d88e2811f037c6b580df084641f434283450cfa27d407d878b0f922dd45bf8b7916e6311459e8dfb1baa33340c58c61112a34843f787431be6023c14687030bcb1f245bf8b3d0bca2e2c3904743829214f477c8fa503221a4c93e827d007e213c6fb418b81be1a141a2867d084641f43c587c916fe2cf44fa80fb1e1637cc047818b18c21cbe69087038ea60bf4471418b8f922dfc9b885e4811f108c28c818b011d1a164eb91788cfb037c5c143f5822e30921d8c345188a0cc407d92990f160ec486a8692876303ec1a28c450512051409f8c5316b23b1462e8a63160a246c2d78dbd09da1ab21b6c345066203ec1448399028a1a0c9fb8b59123a298c9718dbc84331e2c1a280fb0f9a2dd459681d30732196c5bf8b3d16e644040ca8dc104323b4433e938081eb1fcc48340df81be0d1407a836d1a6a0ec4177831101f60d14134934d0a06161429683f4876303ec1a2826920b206640ca813d02860ec457c8afd188a2cb45d6828d0466367c00f8c5287634ad42c28c5307c6006439d436d81f60d1413483b106220bbc342853306d91a1607d834504d2142428a83f59c02382a1d8c0fb068a09a482c8199032a04f40a183b1269a14cc57c8c29165a2f4400c82328763142428a8c431b62314c00c873b106644721b6c4ad1a6d09a602391010f9a01d40358b7f16f22cf45d681950ce204f462981e3904e20cc62e40f581be0d1407d81e301ea51fc13483b1082e0fd41b685018726125e091836a876303ec28c82c707620d6c57c8afd165a342c5d681d3032a1a0c476426981ea078c06f834501f609a428c82c7050a0d6c57c8aff188a2ab45968cdd05120ee40e987c90e5e13c4967435b8a32140c2c28589095a3fb427684eb18f60a22134c0fb01be0d14a3f841704d243c433c4269882e03d40be81e301be0db413493910b8e1d8a142c519058e0a146228aad165a0a241dc81d309e21ccc967428595f22ea4315896081eb037c1a280f50f1a36dc78540f583c6037c1a3841701ea236c13485c7050a1d8c64c4285882e47941ad82e3001e0bec3a44269882e0d1407d8c290f9a14ac5bf91e5167a0d6c84c8ec681eb0d1407d878f23aa14f4699872b16ea) (q (ReplayFast.packedGroup 6 0x44407e853d0a560394420844f889e411c23a42b191da20cc67e41118082016c047804f022206540cc8139029201a4158855b0b5a161c5a48595094e138424c83f787ee170a24cc4170cf21d4c1b743f7882e0fdc24c85728b5b023c02d8041022206540cc82b10ab601a40a48139009e2bfc66e92f70b5a48cc2e1822d07231f341d283908b87105c22787631fc516b657f8cdd25ee2bf45d6878f23aa086c2d3c687074a2d2a2cad3310b0e161425c8d448ab704ec0a082c710822f4400c80170ab6141c9b485848ab70b1c0a4855b06722be45568b2d076e093c11983a5259d0ce6998833926590ac6047805b022206540a48199009e14ac29e923305620acc297855b09ba2bfc66e92f70f921a1c1d288f48ab704ec94e84978032005c24b44dd8c66144c9964497858e2a940c68ba9155a2cb41db874b049d0636163883311da209c717885510ae41e4127411180b6023c0278a37146a342c7548aad165a35b457e8b7917624cc497b818d0b0e2d242c284b9022235142738f1f0eca113c0a48dd0889f236c1fb4111858e20cc28388ed104e382c0888e2e831b016c047804f0a5614f40c6930d089d11d620b8475289a394a23acc7f0fbd113e46d82b190820fda0c6c52f0a7a342c5bc92f715fa4cc47548bb1146e2cb455682c7106623b441381111c5e2e7c091932c8223215442b81d307720e9422c85131599010602d808f009e131419b80eb01ee010469b93c10e720e9422c8afb0c7227ec088404181fa03ac07282b1031a0acc9d98040856314bc29a852b056213148528841032e105c6b48c2517862b2c63f83f70f1a44545c58b7f16ee118423180a3137e250463386f504450fde20b93d8866f0ac426290a5261a210446d8fc721320cdc7f184570c6634dc69883a508b2471a19bc2b1032a04ec0cc80751f1227f47e384c5058e0cdc69b8d31278211643c492d30e790cde29a852f0566382c2898b8a8563131451c8d0b19a62bf45bc93c1201216243e592f70f9a14bc3c182b108b22d2c111846115950676289912a8177073c9b6405b80b6013c3b4808f0176067438d84831e5e0cdc072884126050cde29d814b10460e0468d84a7095a12e460a82c70b4a13846a2419d809e02ec02d8769011e067407589db1e5e14ec9e08afd1a162eb410d86f31ad243ca0cec04f0176016c047819d15fa342c7b58199227201fc19b89cc833b023c02780bb00b61da49e0853b139a067205dc05b009e1da40478211139a02ec1fac53927822bf46858bad20764ed407583d39ad20b466cf8209904e07820f7d06d046a073c10440bb8e361f5488881cf2972262a02dc841009e1da405d89cd07a6016c0f7871b0c721f540e7911083df02ec02783d300b603f43b489cd075a0b440cb81ef082e326417c83f91d0d0f4e4e687690339016e05d89cd009e1da404783ad032a342c75482d115fa2ec438d85c7266244e43ea87a7222216b423a81cf0656129c8b88eef0b0e1624270805b0246105c26e43ad829222f2168c08f098a02ec4e6804f0ed2342c7548afd17624f0480485890a5614bc0f9812303df105c7298fdb1f7e263c4c5832b012a1b94135829906d60bf41e18c7f0819048e16388330a260fdc47640bb809e1da404780bb01ca03f420b82d1260607bc6e484c5075a09840d783d31b821bcc10d8bb30146340c89f93c1044e14c40918acb1eb2115c17d84551aca3a1a168c04f01ee03ac0728769011e14f4171871b0b8e0b4431c829d039e09144f581490f3a35c415d8bd114fa010c6ea8f2885c714f49e08afd1a162eb410d8d692825086e413821a8177013c3b482e307ea1c6c2e38483181237cc24b8bb3167a065409c91470f5202ec2278474892f1da433d93011ca50fd6171804f0ed20eb40cc819502720f4c4518fab02462bf45d6882703c223b2091c08f227e4f0473a852b0a62105c56584571b8e0e4c0918e8687a71da41e943ad9d522ec41e9867b061f105c729832b012a125a171c04f0ed2023c29e8f83052a1c6c1688195029227ac35f8c0b0b590b4638d853d146a342c6b68afd0b0e129c1218241039e079477c89ea852b14f426293c11cf62bf403a8d0b175a065441380ef04370784476883314ed078618882ef18b906763d791d6811f013c0f0808f043606dc02389d9033a01fc26382950ac22ebc07e90c7290a170c3e08a390e720e9422c877d0dde07946698a0d05b6089c30a8dde852b07844ec829501fa33e214ac04f03c2086c023819d00fe131ca4281990e7228e46858cd316f2089c3e581af0f1637247bc9175052a04c210dc9d90ed2446a0f0c841033b023c17182d1043607844e793a122fe312c07e8959033a09a20f0c04f011e0b8c168821b008e0c3c07280fd0856025c2c88c4b099e098414b8a090dbe3efc0f0430f914a011c13483a508b20eb40358075061e316c0ca88f5027a1e1c4fe91a5104e20cc17787e4875b0664187c8271066342c7548b7917621f2c33892ca843708444e7830f01ca03f410d439188b223d2187c211139e051c0ca82691a163aa41d2845916f22ec497b8e2922fd0b8e047804f102e2754772830f05c645fa187c30f22fa0b8e07e82c70701023e04782e31082062e0db89d903150b8e171808f95be023c168c1b7291d023e0278adf0aaa023c07280fd01be0b444e7855a85a3) (ReplayFast.packedGroup 6 0x1da44eb93f900fe023c261805b1cf603f48bd405b80821a14027876913ae4fe403f808f1a2a130c295853d0a6a14bc0f983ad19a235c44ed8d0901fa28dc51a8a390faa144c5968da519a61df48888e0b1596103c41d86c316122c4c5a584a107ca1a3440985e31c5e000417881c48083023c027805b00820fdc0448ba917662ab45968b3d1bf6283c681934d061e4f042c38b490b0a129c25c85c70dca351427284e7015a05740a382b520764ed4252803f01d62f42187c08f00b601040448bb31a064d345d88cdd175626fc0518b3d17522cb455683f7009e14ac29c852d076e0f64381862f256a15f43178bc315da1f2c3c2830e87b314b429c934d098a1c8c3e58589101e382c377846104450ede07e82c7032a0f641dc85130dc902261fb804100b6023c02782d107c61c842098af915fa2bfc5568d0b19ba18bc39787b70dd6022438182a11eaa2fa48aa408985a2287c07e82c70c1206544768841007a02241ee8017076d104e027808f00b6010416883e30e420fdc9a685871692161420984a70972171c2e18d4509ce1cf40aec6eb02ba1c0a39ec1470e5e2dfc59e8dfb20764ed415a803f0de51cbe97b862b8f961f343c1862a8b870b1c28388330b851c8652384c5278230a46988afb074a116466989bf16961bbc3768223044a250403a840588d207221f1c3f70082016c047804f0a5614e4299840508261c0c07e82c70e4223b457e83e31ed11c862968533058e20cc36f88ed0b1239a488e441385a2052c453862f11da21045bf8b79167a28646ea8f6b08261a3a381c9c31c2e1bac2808f6317d21bc61028eee8dd71edc0e59212880b14b4299853905a22d7426284051716162457d8afd15fe334c4df8d0b19ba1c8c31787cd1c160e943d186ef0dda088c2348940880b131429685330a720b4436f8d4508c2118c202862f1cda2dfc0358b3d0de63daa202ca5116ba10145bf8b77014626fc11194b50dea2502202c7cb0f9a0e943d186ef0dda101236fc52d0a660b1c41985130b87249c47643f780b60fdc02780410046023c02d853b0cf24d342c38b490b0a129c25c85c70dbe2ea45d98aad165a2cf42e186e581fa0b1c28386091ed606545658e0b027a2c9c4898019002e08cc12783b7074a40da36fc8a50ce2209c4768311058e24f43f28d4513fe139427489a917fe283c1f583e702860c9233cc3f727810ac657e8aff175a3374317820984120ac231cc3a5261518be3e587cd0efe1e14315c459169514a65e18c67296a11a4565430f8a52111c2318c668083210402040b9888e121c4a08833120d0106027804101720c3a2e1cd4509c22fa42d2457382fa451a280cf771b92385c7f08be92731125e20b850127210fde57e8aff175a33741fb447594f223b21fbc111043505761508c9a82231f2c3e684591eb502e6020804f01fa0b1c0888af915fa2cb46858bad032a0664476803d108205742b78497011e010407e811115f22cb457e8bad00b6342c0ca8199007a05741fb882710820b1c476883315fe3374556804f172a1f2c6148689074a11645cf9143141a215405c415d90660b1c4b0867b043628cc0ae8b0b000603140e243f7811e044457e8bad10820b1c47680fd1a1606640ca8af9165a2ab4020804f0a560fdc23a84978ae63c0c3418019049d11d64208833058e14c429b8961043645b45548a8b1b622c2c2ca851318f90fde047811115fa2eb442082c711da03f402d8d0b032a2bfc66e8af9155a01040278b950f961f344d28689074a11648a18a0d018a02e605c86ef0dda144c23a411181fa0104047804f02224f0442085870b0a12b425c85071c1636c450e83f717662cf40ca8199007a125c04443f78a0e2584091856f0ae5044607e8041011e013c29581110b8606540cc813900d20fdc2f287190ede08f40e78eef228e0b1414d45e59f4216aa1fbc03d058e44fc29883f717522ecc5568b2d0eb6144c7058acb143a2c2424b808918a6030c062865f0389125e00184968b8714ac1638a3714723aa45568b2d137e2ec441988ed1082209c1fb85731ea233f444c8af1176e2c2c2e1850709d60ee22e1c7e515162aa42a78447095a121c2ca80031c7a0edc01082330b5b30dc4a045959e86071406583888ae71edc0be855b8b5608f48a343f7a27e14c44b0862b0a2636c2088c2c701fa010402d808f009e13142c485130a0e04440ca90c7172a0fdc7f68487090a11d406291430d021a0c8d24475898a0b1c24c8459031a2ea45d58b2d137e093c4a087fb0b5e2c2423a418d88b213144198475150e2c2417a85af031912663e68c6b03a511d65db8a4508b230dc0e48405928235dc11143f7972a03f48638195098a16242838513058e18bc89f91431b62331406180c512c22a0c5d48aad165a0edc7a187ff049d04461638a391a163aa466989bf16f22ec43e587cd106623b44d284591fda121c24289410446089448380151c2a2ee2020c05b022203dc202929d00822bfc66e8391a5ee0e42020c405029204e423a804f022203f40728041011e161c5a48595094e171c72684e107ed101608880fd01ee03ac020804f080a065c4208bd1089f00ec729440588ea013c08880fd01ca010402d808f146a342c6b68afd16f22d242c285950b8e105c2738c251e3e0aec63f844f0f1a32642e18405269111d6027808f0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac07b80ad011d00260ec861b0c324f7c00481bc815b0d7c6b487cd295a2b2a047cbd100763efc1e6800f01ba0952044c58715fe337431d405b938e20842da8be90db6185a027c35f28f2052c1af85330a5a0104685863117be382c28b89011d9a2be457f8cc719ba32d46e7404196f218ea01ec03d0082023c0278089139602b402d81f90ed24fe48a48d7483f3023c01e805b0a7208bc3c6944505ad016e11780ad008200f4047804f00b607e4299852d05ae130c11c807f1cda351475e4239809e01040fc852b015a022411c8fa10bca0b8470b8e5d04be3e4c11f42e185c23d8c5f482051ba636b2170c9cb1af233ec4c792bf10022a0216bc03d045e052c05680410112272c2178453263a0e5c6308f4101ca225417e908928fe06541b58373146a0c5467b83e883f3013c020805b007a08bc0a5808f03f2130c5a48afd15fe342c66e8631047a18e447a87851a6107e6027804100b602b404489cb011e00f4217901308a64c741cb8f41269630a47f082fd0b8e08e41b5805d0bc902b602080891396023c01e804f01fa07e429c822f1ed629b4685850715fa4d3405693c10ed24fe2117c0410112518a0fcc0fd0112023c01e8041009e016ca318f6b1a162bf45bc934d0c5e338495a4089811e00f4020804f004614ec02d808903f2052c45a878b05ae130c5a4947110462bdc2a6822e85af114c5e690e083f30224020803d02e607e211cc76f039e14020fcc041009e00f4011805b011e14ec21784531af6236461482d7118a22fc2e385010b7e08e49574089809e010401e802300b6023c0fc8089087e02ac6bd41f981fa14ec0a58f6b1046346c68584ad19c22de43174089811e00f402780410046016c04484ad097207e40fd8459047a343418641fb8f0e1e0407e853b1eb623d46708acb1ef611f468d837515f2244c5568017076507e604784ad098a03f40278041007a008c02d853b0f962dfc5b98b3d1a0633340ca830d1ef6050c1d2845919c2294458a8b4b03f2247457189af11621782044c041009e00f4011805b011e14ec07e85871cf62be457b8afb15fa2bfc5568ccd1a1633740ca823d027a050c0448bd1002e34c43c087871eb607ec1de83b306460f7417041fb971e26fc29d8ce1123e07ec3f9894085c314ec3c08f5b17c22e3c1708ce1123e1e1c0fdcad9149607ec563831f108d0b861de83b305e20dd47418e8a847b11643e6422d8c5a0b6c79d92fa811301d461487cb13fa0e9422c92dc80b71da44eb8d14807b01040448c231e260224020803d00b6023c11684c322a21e2c698422d809e0224020918b18463a04729832b06d60bf47834089807a016c020808f009e03f4044822d0ade0edc2c38e7b15fa342c0ca8139180a01fc2ad877d1a6108b60208089139603f401e805b011e45e40aecb4915fa2bfc6858cdd045a0e42044c03d00b6023c0ae878b288a016c0ae878b011203f401e8041011e013c7c1842313ea383405d41d9a2e2169205dcdf301fa161c9e0826d0b0a44fc253850706de2b2c6b2862f08aa2dfc1308b3d0cc206540ec8139053602ec4c9415d811203f401e805b0082023c02788cd1daa130c0ae8e7b21de01a41fb87190ede08f417090dd04850fde0be92f927561aca170c719047a52aa044c0fd00b601040478b47261a3b5201ec041007a0224061c9cb19a10226020803d22a2013c8c5805b011e1e2c60d8b7f0112340c0614089809e023c02d852b011200f4020918b22a214c429b8c1b16ee26fc5bc8dd516fe2a8459e878b0afa3514231845f08ae07cc32082e100da104c07586f307ed104e320878b032a04fc62983f793fa2c5c4a0891d1236268441d85e318ba0f8e1bd868a85c319040cc819706a203ac0a2882f267d0a0603f822683e7308c7408e53065605dc96482810065030e2c48b8b094e130c8f9403d8112016c020808f009e03f40f98af915f62bf457f8aad137e342c66e8609032a04e401e83b728c618bc5448af30186153c223848707c5030e03480fd0a561384224850709d60ee41d98323002e0bd49ff85e50e3208f40e794aa807b016c0f98afd1a162bfc66e8af9165a2ab4020808f0a6214dc01e8c1b1da900f630480fd032a00f4047864107ee144c17083bd07660bc40618efa87ef382c5848d290186031432f81c505e222420f9c0fd011214ac02d8041011e013c13681f3061e272c46583b70b12138c7f6847b07ee18240ca80690272104c60285e50e3208f40e784d70485104e07e8041218e0eb21fbc08f00b607cc187826d011201041db858909c63fb42438a391a1626fc5bc83e3980a0f6631c87cb12821f343c2883b0d8e202a1dbc8cb1396130c1d6c42318c10c3e13680fd0a6214dc7058db115962a943178b7516fe2ab459e8609032a4c3c01e8c53002a006400b830f0afa1d6c1d982f107110c3e3178b77137e2dcc6668b7504da1624596830f17c61e2c07a84590da219a4337890307e2254c34189a681eb2eec35e891d01ea2502187c3a507ca19ba0f9c04128c602240be852b00b60104047804f1daa057487792ff1ec63de470b8be9240a1b04675823d09ad057607e949308b25212044c05b0082023c29e8c411396323c047852f0a6a14f402080fd015a2bf46858088815b03f4020808f04da2b2c3978b7f167a02260ca814928c5016e0208685009e) (ReplayFast.packedGroup 6 0x1a403f8e8f1ada342c77c863103ca382c1208eef08f619da118c1ef0ad21f5c10288e11dde073414884d7092208fa0b8c17902e210bc19a82311be60be41c88e81071a044c6524391885e3cc4823832b1fc108c60f980a11d02026c7ac825f046107ce2178e531fb60cac79881f2866b05c4217803d0a2e142c0bc804f0a7622d40a5833501d6496c00493c115ee2bf467b8d0b07da065c18a80691ad20dbc7988acb08f61362004c71b0b8e002219ac04f0a7605e44118f83094e13148cc417182f22d9c01e85170a16013c2618335072204e409f814502e22d2457d8afd19a62a6c68586411a52314c7058a89072e066407281f905ef089424482f683f31c6c0fc8b85015e37cc3e782d5039a45da1cbc06900fe3a3c0f78569228e08140e68eee82e30e440a2813f009e00f42858517066a130c0bc852b0a6e3d947058cc5159634a452086f30c8228dc51a8a39165a333466981708723013c01e850b0a2e0cd40bc8b670722039407580f7072e2d2457e8d0b032e01a403f8e8f015e07e41208eef08de37ca1cbc4c3007a145c285852b0a6e382c54386311a5228e40368cd3153607e4112804b05ef0d4441d82f683f31c6c5c280af03f21f3c16d8f271eb10e46027803d0a16145c19a84c302f2065451b8a351472342c5968ccd19a62bf489f910b169233142958a4102e30cfc0b883d5091e25c435e891d0f2e269c417883b11521f920b8c2330b3a41941408170867f20bc31141718e36339430d81710226527219ac53b116a052c5a48af715fa33dc68584df0c62382a0bcc04f007a05e402087170c110c7e1958e52858b1a44349837b21a905e6027803d0f7245ec027803d0f720d7c392853b0b0e34cc57e8aff0f021e1c6858cdd190a08f432088f5122618c2027c03d009e05e4023831f058a19f4a50872900fe131c4418525041603ec0a392a1146e28e46228aad198e334c14490250ca649bc207933a863f013c0bc8047007a082c07d81b70c762dd46228b2d198e0b14292888325221a8432993d305124a6424c85af09ea1cd40649476858b274c67c42b38cca38fa0bcc04f01f600f428e82b313a20b1418f817911960cbc57c94a307590cbe441820b188a2ab46638eed01da4a7c1dc865309de199a0bcc8830a3a082c07d8f4b18f22be457e8c45155a331c685828d1dda0ee41de865324de05e4333903f1e1d0c7e01e82c511060acc4e8804f041603ec18f88cb0ade0d6c7248af91286331c329431f85660b144e8804f007a0c7c84e80fb246e220c28e8f6b029628dc0068d1b188a2cb429986e0863f220c28e820b01f6528c57c8afd188a2ab466387411a160a24339865320f6244c39a8a6529010b16159804f01ce0b14184c9d119a10b1601e851d01f63b3457e8d0b1ed605ca159c04f007a147410580fb058a220c90e8041032a066453382b306b64a7499642c5809e00f428e80fb058a29b4465902e85c3308c46582d705c237941c684bc85c3308c4658181071a033c8238ca505fa1f7a162c04f007a0b144658c230ade0b849648309027237947639391071a330c19682f91e46003c3f684710b7a201a184c03d009e0b142b788cb18460b84964851d041603ec18f84c5183a18ec5ba8b7f16ee31146638b3d137e0a240c8824509da0c24034847b090e085c4a08f5902e223ec17d8f231c7e0dac26c8f4d1de90c7e01e804f058a15bc46582e101f2004c0b891f309a613343a743098a9e3fb45778901169a25fc39a8dce860f03ec0ca8d1b146e342c6228afd0512140c2c484ed095a3fb2170c51d1de10b1628e87251bfd0acea618afe809f00f4027804713a60acc38a8b67029223dc3948b6900fe35ec51b8433155a03f444190610c160b1444a947a858b28e44178cd3107640d420142b393a6011c0db835f0ac223dc5d780fd2909013e01e804f13a22d9c0ae84c50566146c2c48af915fa342c0bc88cb075a03f4863815c82f303f44418aad077a0ee46638147204a41841bb818f20f635a4035807517c22a249c182f5088e24040bc89830e4e199a159c9d119a2274462484c51d5629520aec71b22264fe2027c03d009e487446582c528fa03f40208195098605741598650858b013c07e803d110601040ca8139243a232c1af856f01ba1edc358861d0931037607e851b110601040ca813906be0cbc2118de506e60ee45598b3319ba074c34087c88083342c020404f809e4544027803d06be03740a4878d0f922dfc59e8d03058a308c1708c9905f23f6c72983c91c7e3a0419583c085c3232c18382e11846411c729832b20a6497c47184d919860bf45b8430798463f8404a832b0782497a170cc230b8e394c16bc32b289a4d2419f42c59d9a2d24318822f8a2e18ca06ec04f1846232c2b7923f009e15bc61188cb007a0374261835f00fe52143e68d1101ee2dfc09c81451542340c76386f31d9a20ec18a8a890a2e08ba06ec56f1846232c11c81f90472037411c856f1c7e0f345f48fdb058a0e2c3f383350b4a3b1c8e9841c858b38fc7f287ed060e0c247ac9146847315bc7f08177012608047ec422f85ee0d420fcc09f1c2e3d64a4e408f811e03767d081cf0e323bbc1628254811f271c02d892b232d013e0278c3d02e61442044cbe919d5013e01e8725011200f4392804f085e052c299852d0082342c7b5819701ca)) (q (ReplayFast.packedGroup 6 0xde004800b009e014c023803d0cfe1e2c5ba8b7f188a2cf4009818501ca00dc03684b306be1cac7d5821d17320a32036c009009e014c0058013006e0614072803d009e19fc5bb89bf16e633345bc8dd516fe2cf45ba878b0012011c00580530e5637040ca8075027e27f4036819f05fe188c457891b076225d44a0406d8012011c01e804f0cfe2dfc59e8dc1032a04fc3c5872b00ea34a45328b73199a2dd45968c4506be002c029865b093208642e0836c806f15740c28fe1012a07ca009c03d009e19fc5bb89bf16e633345bc8dd516fe028c5ba8cc70f160d7c00480470016014c38388b50296268c16288fd078e250448e891f0e26203a005c04f0012014c01e800b006e004a029c0230e51004e009803f93c2135201bc00b0012011c027803d002624c440a803d00462d9c1058426802703f4023835f2909002e0048433001635ec05589308017002421991c30012011c03f84c7009e00f41af867f10762dd45bf8b2d167a028c140800b01f64f140d88191027e05144fe8b0d0b5e0cfc119400b801206dc027804700fe00f41af81d10aba01fc263867f16fe028c11281e5050206bc59e878b0332361407281391b9216a414f40098026002c76a8013001600ac0048179009e008c3168037094e131438d85c70906186c4708342806f14ec011803d1106146c07e858115f231145568b2d198e0ef401b820b0e824a44146828925124f4c29f40378046276c4f087d70ad21ce42f393a90c2218742ce82c2802700f4004851b01fa05e4027800b0026108c6fa8037094e13142e3935111c218fc1b74037807a146c2c48af913b600f4441851b01fa0ba430c861b0b3a2ab459683bd04660b7c39c836b0fae1ea431f40138a3603f4a16400b8012130c01e88830a3603f42c483cb15f22ab41a783bc8013013c0058291001645440058013005618b40bc89e1006e1314642842f007a002428e820b01f6013c29d8f9515f22bdc57d8afd188a331c6668cd31a160a241e38245007e1c3c16a82d913e6126c2b88069042611440308fcc807f03ec01e820b051a06d4198802b1816003c05b803f00d2063c0a1891318a61634a1e8224807f302c2178e20806f10bc38d85c726a2302c40240138126002e01e80090a3a082c07d8179009e014c21780130a7a1e740a4800b098a447c2c1400b8a7a03eca16871b0b8e4d4430d80370b06129c8f9836f06e2002c31f82fd0d7e06f201bc0fb0f3a052429e8a6b048e2be457b8afd188a35b4685828d1df2064401f8dec8027013c00480fb007a1474a16817900a6082c00984c500da160c57c8af715fa31145968cc7199a342c1468331078e06d401b80691d02064405b814513fa2c342d7827504661a0493e8622806f10bc01b86971be501b601e8013098a10bc28e820b01f614ac2988537006e01a40508e81012a026c7ac80b7071a41b42058de51aca0d5c44a8ddd01a20b740f282131d6e1ba42ce806d14ae3114356813719e501b607d93c5043e06c40d98db1089a382c35e8a631a520f943c886ad028a2ce43484037a2f610bc2888d2100da0bf401b870f0fa20dac3328d6508122e4a036c61b0c3210bc69089b1205a16f42dc803706d63d64836812f0c7e03447eb4013885e171c00980e91be5004e38d85c70c3601b400980f9019e00c4097406d8e36171c30d9351085e3484463944d0b7a16e42fd8f5920da4bd2029c03d0a3a082c07d84c327fe3b341e88af915fa01dc0368d0b032a04fc11b89fd067d0026004804f052200240bc89e122a2027c21780530056276c60585691fc2003c2f38f3b1eaa16ec0e3849b0fce0bf44c2409f8012024e0b99150801305c40bc804f007a0024011853d0f3a05240498335098a160c57c8af715fa331c6b68da5199a342c77c927d03ce07ac0f4809f00d23a040c880b701ee0bcc4fe93f50d19027e01181490f3a276c61186190b9a13dc349409382921e7429e84c31d9a37d47218af915ee03ac07b807f00da331c6b68ccd16b227f477c82bb24fa298c31194091912096a004c093085e002404f80a11d023d6412f838d0226038c6f185b6813f0e446f981f28013024c217817102f2013c01e853b116a052c92d8009098a4f044118d5b15f22bdc07580f700d201ac6638cf71b4a33341f6831506de3cc41b584d905f611ec32b92b30b9a49f4347879705e5024e0b88179009e00f4261831b012601fc9ff8ecd1a1203ac07b8afb15fa0514762800719a62904525809f0896112411382252092072204fcec515062d645518a9b19a634a41c1864b013e0bdc705409f9536334c223822708ca20bc41d832706a1024e38d8b670462027c0498f591fc207e218dc4c302e205e4027803d0a7622d40a5858115f22bdc57e8cc719ee342c71d85c907da197418d839700fe356a1cbc71b04621c6c04d8e17233e02dc39c89fd0c4618a2148c02322a105c60278291004605c48a8429182e205e44f09151052210bc015862d13b6302c2b48fe1001e49349d4412593c218642f3856880a700ac316871b024a014a148c17302e300f428b850b02f2013c0b8802305220e5c19a43b79c164d6c69443ad84ea25e41274397898a052429e93c11c862bdc57e806b1ada342c77c819503d21bcc565433598461c6c2e3861b2422394c7df944d03790a460a4853d09862d247218af715fa) (ReplayFast.packedGroup 6 0x44c0ca81991ad204f40628b9f03a64d9447641138182342c7548afd176216244768f65269a22ea071c009002600f406080e2806f2ea45d98bb1165a2cf466e81d3032a18ec30e8139006d03a6009803d001203040f180e3813604e405780370c3a074c59a8b3d0332036603480d793b60492057c0c10c7612645bc88552915028648891388137065451b8ea9165a2ec40e9885511d901fe88a878d1b5101b600f85c121b5014e03f81771ca5004e036804f007e00f400480130136228c3318bb3174e2cf46d28053077e0dec0f1409b813603ac07e842b242a445487d8b791ad22eb4104409b81820e042ec833c802701b401e80090026228c3318bb3167a013c01f805303c6228c3318bb3167a2e9c060884902160dcc04d80e501fa400a04dc381032a107c2ae813923f101fe2ae841f0b16312c2648418802701b401e807f0e720d7c009407f80da013c01f803d001220cc41380c100fe2ea45d98bb1165a2cf466e80530c763174488837b22fa03f40e9407f818208244768053114e342c20f8b790c764852036c04f001200f405083d5091e20cc057806d0292026c03f8197032a3704029807501d6153467e89fd24961af2057c8a30cc62ecc59e8d0300a63afa036c0a1009e1314004803d0182209c419806d17522ecc59e8d0300a616245538c5d19fa142c28d851712e20dec42f8acb269a0e0c075922e80db00f4050820b00d9028602784c5001200f406080a1041223b402988a31a162bf42c4809b0a3a01b4050c0091066209c02784c5007a03045d48bb317562cb459e8d03137e014c2c493c1154e317467e850b0a36145c1bd8acb03a64d3424380eb0706217c04fc96b128101b601e8009009e131401f80c1041223b444a88a70ade014c6858afd00da1622029cdc100a501b628d927480a71bcc7d5404f801200f4023804f0e720d7c105871b00a6028489c404f809e0024023803f007a0304029806d1cca03ec28e809f0a7a02a468d8af9028204ec11b409f809e00f40048047007e014c0368e652842147407d871b0b8e027a055c61d0d61027e06088271066186c2ce873b04662e7c5988bed109501b6029804f0012011c01e80c10c76209c4198b7516fe2de40478cc71a062eb41c288ed161a1f9403b885310aa23fc34a4053809e0024023803f0b8e00f40a48093013601fc0ca8197012a3c2c07580f70e3630245e8803b00863ca404f805280b70f941494053813605240ca80fd01ca030441388330fca0e1457e8bad11da22544538fe3082e32640c080d701b22db46b2832d08aa329428282fd12b61fb2027c009008e00fc2e3803d00b61ce41af820b0e36120c055866317522ab4027805280b70024023803f0b8e00f4036805b0e360ff424188d3015e033e30d86db0b6502be4f086eb0de215a202dc06d0012011c01f85c7007a030431d882710662dd45bf8b79198e340c5d688ed011e01dc02d893f1c89023e31d8b7f1a06442c83f405b912a03044198827008e0e843db86eb00ee24fc69b85890a56146c4e380890a0216a402d893680ef260c4bd850b0a2e214c3f28fcf173d014e2e3871b03b2098402380c10f5e159c0298dad1a46023c16c83c501fa146c30a8445077a0a6416f822b06e101b603680768157229c4518052811f07641308567054e4b9c691406d811e1c6c0048047007e171c01e80c1094e24fc8c3824100da198c5d48cc71306147428d8fe1015d01de047871b0012011c01f85c7007a01dc3318bb31a06161c2c4852b0a3a146c0f781d904c20a2c973823e80ef023c0048047007e00f406088a71146014c07d851d0b120c1c57c813f00ed014e2b7871b0b8e014a036c08f0e3600fc2e38009114e228c2b7806d00a707648b7805280db002445188a7011e011c01f803d01f614740368683060d023e0048047007e171c01e80c107421fdc31d8b7516fe2de46638d03175a23b444a88a70ade02ac49f85890a3a146c5f481d90472105c047861904c20b5c6d685fa815715bc2e38047130625ec28e851b12862fa411c8417011e43e430c82d70bf502863eb88d30f55027e44c837b0d1d01fe0608b411b4a340c5d3807e813703046858ea915fa2ec403f409586be4f2a049c0c116fe2de46818bad00ff0e1423a4077828a08da029c3c50b8e0764604805280db011c06081d3165a2cc45d48bed11da260c45388a30a3a146c2b78239054d014e3d790dd08d5013e46981ef0fa900fe4208008806f27849d4947480271ebc48891d680172c348494009809e00240298013007e0024009800b08723e6c009804f0012014c015862d006e03f4023803d06be220c24c861d275218ec5ba8b2d0d4216745bf8b3d172a0654a3f813d0286186c4fe871f161a2ca4361866d128a251c31b4037809e00240298013001600ac316843911b223344628647117e0bf401b80fb00160024009804f00a610e4015862d11b2233446288bf0c8e0bf401b806d007a0d7ca3f406d8872236432382fd118a23341599426806f38fc1e48fe102260e7c27f84f9012a0b2c4c940138012002c21c91c3009e00dc01e80fd0cfe2dd459686a10fea00240278053007a19fc5bf8b3d16ea2cb45568037110603f4023835f09320e641bd80130aba002c6e08b951f562adc4fe8a89154e312c58684e10b2900de005804f0012014c01b893122f9))) (q (q (ReplayFast.packedGroup 6 0x340c0c88225028607a41568137183a0bfc41693a281df038c0db84c5000202041a287cd16ea2dfc6228b3d014606441129279054603bc0f48c4305110506071814113ae2b7c6b580010a7a0d8a0a1c52f0a16160a0a0c0e301e6000404080e3025e131441c853d027e05243ce8191146e28d451c8d0b165a35b46668cd315fa0aec93e840f1a8e160c2738f650a2e1f9409288a900c504fe0718ed4826f13140008081044a07a42078227165a331c0e9823319ce0da4366839b076d04be68b9178824b382c6d88e2f0c4604861bd81d2810f021c164404f923e013c7524113a69a00049068621256904461a2910081d3275471940e3907e0002070d331000201bc5c48d291d3e4cb206fc9011c15035e1ea8637049d032e59686ad018b0e6413a40af851a2dac11940ad856e350415e40a18f1a14e4699409b8a2a142401ecdb11c161f947a8803c812f0adc15e827909da091c1c483b8811f04fc1cc868c80eb044473a404f93521cb44d7403f8b0e162429b8c42807b0bbc47640379be6125a01ac4c12149004e28d83bc801f171c732812480170d7c880400393fa2c3459480030c6d00260ba9498800300d4009803f0012003c01b82110002039407e80fb01bd000e35c83d5128e19b2000c0350012013c0008f89033201d40ca813b1d8a2c1401b8d69007a00fc009800f04224264034821b1752331c5968aad1512107c060883303c6071442e8f431dee0dc41b58c4b06560d047f0820b001608ca000c035001200dc108800f009e00fc01e80c1146e28d451c8ea9188a2ab45968cc71ada2ec44768827043620cc44a8897082a2c2c3f28a8b0002000c09d81c50192032c1cd81211e8607ac0478273169500060278d690001023e18f833280032c5459380091066334c01a8013009e00f40608001028203bc2f0809703a608cc31b801f128e4f3c4bd40018fca2c54593805300021784047809787aa123c74188f503d61e6c572408f83a618dc3ca894720c61ccc4bd81e9057624042a18db080a72c2c5938c53038a079c8318636806f003c01a8013009e00fc01e8009018200dc07580fd01f610ac050863b16fe2de459e8bad11da2254029855f27b1014e1e993b4806f003c01a8013009e002401e803712221eac0298c0f032a40ec09c92330abe327c3588de510ce03842e84053807a004c0078009009e00d401b80a104161eac0608a371d5231145968bb103a608cc476861d10aa209c41981e3112a1ac43558b9f164e17ac0bf80b70c6e1aec35c89b4806f0d7c31d80af22022dfc03a81e3167a4ef2007c035009e0024007829501d603dc171400f806e03ec01e8009009e00d401b80eb00a60fd401f80fd082e0394009806b011e04e40ba817b032e003c17d8e87082e4c12047c7ab082e236c35886b31fc6179c2f5845105f20f142ea8ca505320e340ea800e80d703dc07584c51472342c6698afd26624f042c4852f0a2e2b2c6b483b680a713141af8c290c7614d42978b7f015a4eca01bc013009e002401a83f511b600f406083370f56014c09c814102761ac430e80371f8e066403a89fd161a01ac57c8b2d10660712035c4c50b1208bc9e04037898a030451b8a391a162cb46698afd03a6093c1c283d5091e2c3441986bd006e16ba029c04f001200d41fa84c5002600f40608195146e28e46858ea9165a334c57e8bb1070a16244768b0d104e20cc5cf809b10aa0f5424781c5075a1af401bc019081d00d601b80fb01fa03ac0728013009e00fc004803d00d610ac8be8053011e277c04b89e11e7616447408c4b04c2282416c82970fa60f1431680352645023e2b093db0c764cac5bc8d6900ef2eb4168406b806e03ec009803d0012023c01b80fd01ca004c01f80c500ee00240358197006e050c37980d701b3336c168406b802601ac01b80fb01b1035e01b8013009e131407e80e5007e00f42c4850b0a2e2b2c9a680c5882e4df203bc013006e03ec035804f007e342c57e93c10a56270c74080d680d7013c262803701ee004c01e800901820d7c614863b16ea2dfc5bc88271066331c59e80a31a062eb42c488ed0a16145c03b88ff12d601ac0cb822524e64ac2035c0f701d6013c01e8009018201ac6b489fd03c62c3442a8694801725141bf897b13fa002a01bc04f006e00f41058013007e002406080e301d204bc0ca8199022604e44f0813711da2ea459681d30c3a03143588d93228635a42f488df1092078a09bc9e1112a2294359841f0aba13ec2f385eb1d8e3594109412f818228dc6858ea9165a2de45d881d30c7623b430e89e1041d03a601e8009009e00dc071820b002603043db80e9022624446f04113832a09a424c80c5228503a62b0820b018228dc6858ea9165a2de45d881d30c7623b430e89110946493a071c20b0182131428e858907962be457e807500d631145968cc71a162eb414481d3078e0654476944701920d8201bc03d006e0d7c00989e10e721d1201bc009007e004c07180e9022600f4060803711d9044e44a925d114a107c2ae86e722e64c8427f8b90806f004c01e8009018200da074c0e30026002401e808f91a6209c419808f2271038e009804f007e00f400480c10f6e038c2b080a104d2126420f817d11b636fc30e91e506ca0ffc35a40e381d2002441988270026013c01e80c1098a038c3f28b4f173a) (ReplayFast.packedGroup 6 0x15bc07c405581c645e201ac51d001a18ec5bf80a306be001c2628c1d044a14ac9794023801a0d7c000863b16ea3114005851d051a0a245bc8dd5198e001c071808100de01e401a9159095a01542b7802300ca093435c88ff1a5a1b22032c0010d6e173c3c2808f1a550156071800b00d6003201ac00d0c762dfc68185890015008e466817d01f1002e00080e3001603ec4228a068017038c006818b008e000400680810015003609b800701c6000402a800701c6081a003c001108a001c0718001006a00340db852314da03f4229400d806a001c00680fd2076342c57e8f4b000e008c07188f6806b001c0a3802301c600d407280eb01ee03f403281b708a61f346888b7f1a060384031c9cb00c5019601a80fd0019018e21783aa806b001c0a380e3006a06dc0ca8d0b15fa2de49a6872f0f9a33842294035800e051c01180e313a2018c0238195146a35b400680350a361da47b8804700461df43d391111ce2073c1229192800b00140258e1080c7001c0a3802301c600040408191146a28e46d28cd31b9a003447b84c50a72141c2898227081e08940f481e71c162b2c6d8854116260da40dc88391aa620b43f288ad096900d628c852525490036003802301c6039a003c13701c60034003803501fa308c07d80fd0af6394c17e93fa806b001c023853d01c6003407e80e501f6050476a80350b0a001c023800d01d603dc07d81490f3a018c29e8af915ee331c6b68da5199a3be415d927d00ca34a44fe935314ca188c224940904b501963ce81490002174c0fa82f30d19018e29e844b095a247c2c18af71ada333415d8d251356251c6a7403581c6001c00680fb01fa3b5407280470282018c256803480c7001c02380e3001a03f407280fb0282145c28580f701d6382c2278d28806b1e740a48007008e14f400680fb01fa0394071891f006a29ec53f89bf17fa018201ac47b008e1e7429e8c230576091414b81cd212e1152006c001108a038c0068c05006a001c0328046806b001c023800d006a038c00080631e3e2dfc04e8139029223348e28423008e462c0a08e531c6a0cac1e08eb2813b5164031c00d01c61a12006c00d0c762dfc59e8d03000e018a048d0c512fd018e0238195033204ec000807901c1018604f89aa801b001c02380e3006a018c07789d121da052468d8001000e038c01a80ef13a243b40a4800d0322342c57e8a351b4a28dc5968aad1196018c02384230a5614bc29a806111060ce41dc826d154a0dcc565925f1bca060405b83890fc61f843348857091e12d2030c8cb08460184048809d1c6a3f846f7838d06ae3292006c00701c600d407789d121da05240318047000201a403c80611106003495d819517e228dc6858aad15fa0ee4070837d01e613ac68d40f3870a2f8c136888306722a1c16640ef800e011c03180659bea04fa031c035000e038c023851b1daa018c03080911ca5018621182e1193215ac0e684d31e8a4d24030931e80c7038c00380471daa052428b850b000214f43ce8065032228dc51a8a39165a35b46d28ccd1b9a3be493e80ef1eca20e400087e5024a22a4084806281df1e7429e891f1a4a07dc4d5896f12e2181a032c0e3000e00d4023851b1daa1e7429e85170a16108c000806900de01e4729832b06de129c0328e0b1a520e6400086030c0a023ca6d83ac80cb247c032879d029200040778941105a180c079896b03ee1bdc5fe89aa80cb1e745e38065199a2a72079c0011072180c302859f22b60eb2077c6b911fe2504032c00100f201bc0a48bc917a62f3c5968dfb1baa0aec6a78399011e18041d64035800201941a28c4700ca4c340008065000e011c1a287cd16fe4aec03280e3119a00d41a287cd16fe2cf484c80e3000e011c28c842313ea371c0778d65071e3acc1c68b7c81df038c00380470a32108c4fa84550716425c27e83c91cfa1994446835706aa4c7a01ac00100ca001c02383450f9a2dfc59e94171a062dd46638b2d188a14747768635253e0a24123823705fe00d4077858322b212b49138e0a81df091c28e8001282e14d4154819100f22e245018be1268d01ae3dc917880cb000442280e30d0a038c0798035800e04fc023853d0002082c28e85db02921e74535824900ca45642568035032228dc51a8b2d199a49f409240658a3a00040328dd6806b011c256853d04161474000806f00f24bc49ce400781c603bc07280fd01f601ac0db80070282021401a8cd0800f038c0db84c501f603dc0758001010218ec0038b7f16ee028c4df882d13d101ae07180ef01fa308c07d80e500d6275c3b4918b131e262c2bd826b1fdd01ae0a280ef01c603f4611814b00020204003806b13a235c483e414b81c6345c2bd859b1cce11b424884da828b03bc07d80fd01ca038c0978141000e274407180ef01ca03f407d8141000e33420a0cc2313ea4d0a003c53d098a03dc0758001010220e40a08cd3000e089c1128149105a1e7413781e705761bcc4fe8a7d18ba3754321885d11523e920a0c53d15f64f02003c4c501f603dc07580010102334c6e68227081e089413781e71a52001c5228b0f1aa6154c2a28577038241943ca894719ce1cdc5f740ef81de04de422800081df038c211814101de46040a080e3036e131485240ef81de038c0db84c50002020431d835f10722dd45bf8b3d0146)) (q (ReplayFast.packedGroup 6 0x344c14b40dd80020174021811f287201a46a58139086a01bc29e9403014a027c05389950f3a131445a9247016e26dc57b8afb1ada33dc6668cd32622137c7718ccb044d0176000804301ba03dc21a8313215a05643ce806f0aea22d4105851d0a7a20e44228c81214e50e407290b714d60174122836b06de0f0c25391710b063a442828af911fe250c663897e81ef000421a80a50e3650e40d590b700be186206ec00100de147402184350a7a13142c18af915ee2bec6228cc7199a334c07b882d108a03e446c88950c8e09f417e80dd1c7d03ee416820b078e260c31488f1127207a43cd928a81f3000493c820b078e33346b680eb0f3a4a54311931313fa252431240f7800201bc021843511d603ce000853d0a3a13142c18af7199a1e7493e8d6d252a082c57c8cc7078e2bec6698c451a064c4c4a2894716062e3442380f311b222545648e850aa606d44e240f384160f1c4c1862911e23c140f488b715ce01ec7de404380de234c02180f3107e0004052822927f103ce021806f11a6030429e883f2272228c13b93c0813f000420d809e808720fc000806f04161474469853d008602949fc871b28de1f6c45289e70efa1c0457c8af70b6625144a38cc7199a1b0c1e38e83135d010e037820b0a3a030429e84c50b062be457b8afb1a06331c6b68ccd19a60f1c413804311e2229413e40438002082c97680c125120f1c9378e83104e078c4788a310f3609f40f58ae7081e228c021815a81df211485d40eb91e218a40f8938881bb000410580e5216e00ec52e409f80023c8403c406f80020374037809f036e52bc42280010862047c71f86dd1f624ce2037c00101ba01bc0db94af108a000406e806f036e42ea071c00108623ec477e8b0105f63572037c0dd00de2294070c0c11b31037600084312386027e0008431013e02ee41f8080813f0004218809f1a2e35ea04fc06f108220fc00084310556029c85381ad24b242dc04ec05f00ba023e00080a706d60bf432b408380024a3a03cc00124ad01be000806f086215742c880791cce16c44ef81ba8103000485e4079800205ac625855106560d7485b8d5680df01bc00084311082345c03a8c610b363fe4200846d079101be03790cd036d01d668b8e6680df000421886e7126220fc00080a71e5a06b2032c00102de429a02ac3690195011638491a08027220c00940418a3651ca01ac831107a00d4a1a87e4806b20c441e8642804b123c1ea86bc801b19a44aa400b84164a7c0574005958a11345258aa3000a07f2003c5150a122d6c7178aa31c160e1c0f482470569000603780650986001c037804100ca1314253800d0002015407e8035001644041d287390332342c5bc823d0f962bf4136934d0c76038c02281fb00ea11f4670862f16961bac3748f7905364b34012813104c21c7464d802f03b6163a03ac06500de0104005800d000e038c000857d09750196006800100aa03f401a800b00de44041d281991a162de411e87cb15fa09b49a6863b147226fc1e5850700ca3382037c001108a003401a805501fa06646858b790c76001c071948e80ab0004422800b001a00d400380e30002011422980e522010106006803501f6044201ac00b001a001c07180010102020c0238045006a04cc0208d0b15fa015425d858480ab0004040804700aa12b401a807900de020c005857d0a81010600580010102011c02a84ad00f200d403784b9225601040038083008a04cc072800d01c60c3434d81950c2611641d28be1159604f448984bb07f64ad453288f516fe2be412b87cb155a2b5c3c3894f077101560208035001600040408047001a015451c8d0b137e2bf45bc826d269a16243e687cb047a141c67083a500cb36c45a58bbb00c9015602a8007000202040418045006a04cc072800b008e00340348f6b0d361bac03a85230b121ce457c8aad1ef220b441c813118ba00c41bc82f1088501d600080790016001c041804501ca00340408047032a244c34d8bb9008200d42898613269a14cc57d8aff1a6226fc66e87cd047a0e9447a80658dda3b4c4a04055800e0004041804501ca002c0408047001a01e429d85871a622bf457f87810f0e342c66e8195047a52a2020c035001a0004040804700160d7c28d8522806b001c0008083008a03940058081008e003403480e308a61f345bf8b3d1a063dac0ca811302723f841008023094e45c42c382611415008e100918719360a3c36c900c8017000442280350016008c07e800d0002001c0718045084604cc4fa805500ca06646858afd16f201d402087ca80cb0154071800b084600d44fa8023000e00040228133001a01a404080410f962dfc6818065119a0c3c05d406581c651f202ac0e3084600d48c040418efa1e2c2b940358016008c07e800d0002001c071835f0c76220c28d910116ea2dfc0209371093201bc03c8aad032a232c2b78cad01ba3822011c00101c6008c07288450239008e000884501c6308c006800b000e008c4fa916123021e2c3e58b7f167a066400380e30016308c4fa8df30002011403480351ca6308c08b875707821032011c00700020114006835f00463f84880803581c6001c1958001008a308c034808126920f046f98fd48047003431d8b7f167a2dd4622835f0016001c071851d051209140118191027200d402a87b91196) (q (ReplayFast.packedGroup 6 0x331c1668ccd01da0a34812823303a6260c2e286cf0c6e350c593879b0b19086602288450545009e15f802704320afa166c20b000a14940828883155a2cb466383b903a64a243298949259d0afe15f8045000a082c29281051106011c166850f114a23b45d48bab155a2cb466386730c1649c481281d3251218dc5918b29089a3b9c25842cd82da15740998eb102b60424068860e857f0014441814917ce229410c4149808a210c15140c9805605840d48108808b01140a480c90427058416a40c9800a0324109853b05d1084e02282e281af058c41f81f68047008c0bc4045808a0d7c06482cd01ae05ee69a8f7a81af0b7c76a404581920b3400288830292278402282e30a760b5404c81611b2222945d48bb3155a2cb45078d0301ae160204cc17b02de02340b5809904be3cec7aa849b0ae2084c22886bf057d035e8ac84a702da220c0af82b501ca05e40099025077200ec0118377095640848958b290042035c39d42d582da05a404681fa808b05240b689e1000a0bcc0b081730212183c04680a701a203547d982d5008a364a179c20b000a041406482cd11060b7c29d8d91114a2ea45d9873b155a2cb46638d030b8a49c4009902503a64a242c0845b274d0b7e10c80c882930b7c179816102d202340b581790292056a0b4c0ef021205a40bc42f7898a20e46698005110626044c18945128e23fc741928103d61e6c207860315c90bce00280c905be0b8c29e82e9914a5072171c163010609a4170c08d02f10b7e06482cd000a220c082820b022a0b7c7bd8af9188a2ab45968cc7051a03b4009902503a6260c67387fd003a490216fc0c9059a0b7407d816f04d103ee29e8005110613142c18af915f6340c6638cd301f50b7605382688433082c0028105050903260d8829f059a001444181050416086463187cd093225144a38b75188a2cb41448635019218dc5d18b22843305f4023800504320b744f0816d0212183c04680d101aa3ac416a8d930ab2396216ec17d05ba470c0238005020a0b34441811504160a7c45288ed0e762ea41b48395188a2ab4596828d01da40941de81d30366490216ec12f05af20fc14f42cd800a146c29281b08597257414041b182fa0864086817902d605a408440cb998e31141af9299051a06c40d98db115962c346b980cb0b8a16ba164c11f02b50b1605380ee857718640af85e70d4a15a215bc181034205ac07740018002355a15ac00124790ace00093dc855700042b142a980024aa2153c00111cd0a8e00082aa853f00044c4429b8002381214ac0011f850a460008312851700044c34281800226f213cc001192509de000918e84e70004475426f8002420205ac001016909ae000867484d300049c2425780025242126c001216d08ee00093ec84730004a43422f800211ca115c001296108a600092ac843f00045c3421d80024d5210cc0012375084600086a2841f00048a041fb8002243a0fcc001280d07de000940283eb00044ca41f380024f0a0f7c001283507960008ac083b700049d641d5800249b20e8c001263507360008cde838f000499941c180024d020dec00126bd06ee00093288373000481441ad800242a20d5c001275d06a600091da834f000491641a5800249120d1c0012509068600090b4833f00048564199800244120cbc0012171061e0008186832b00048534191800242ea0c7c0011c2505a6000816882cf00040b3418b800235820b6c00102d905960008164830b000469e408b8002022a08cc0010231047e000811e83030004216417f8002106a0bec001086d0236000808c814b000405240a78002029a0bdc001034105e60008f4e82ef000465741758002329a0b9c0011b2905c60008c6882df0004640416b800233d20b1c00108410586000843a82bf00040d2415b800206a20a5c001126505260008162828f000421441458002349a09fc001086904f6000843c8277000463a413780022d82099c001084904c6000816e823b00040b5411b8002068a08bc0010475041e0008106822700040b041118002057a087c001021d0436000810c8133000404c4109800206aa07ec001023503e600081a681df00040d640db800223ca048c00119ea0e3420d840b06ae23ca037c07d00e6314a030c001014a358202ec001295d009e060853b114a0eba002c001004e001407740278002001406d94ae800b0004037853d004e0d7c3c787cd16ea2dfc5b98cc71a06333407e81090222001402183c70b0612e404890a912920fc44c84005800201bc29e80270f1e0d7c02e80f90f9a2dcc6668109022203f45bb89bf16fe283c6fd85170a16018426284ad21c626440ac943f123a0012030c83907e20182088c8ab21910426084805d004e0d7c03780f90f9a2dfc6fd853d108a000408f92ad231e059c64682451e790426013835f00de14f461440fd804e01bc02e883f01f31ee407c80f7800203da07cc001023e1e3c1af853d018247543888b7516e6106c6638ccd237e4f1c93e84470a2e18a207bc4351af5017603780270f1e0d7c3e48b7f1a0602a2021c4c519c5009e0008043086a017408f8d4b004e3fac92940dd80024922013c00101ba0174021811f2872352c21a80f9004e41c492c85fd0be9009e00091db004e03da07cc00100ba010c08f94391a9610d472b893301ef00a4000811f194a) (ReplayFast.packedGroup 6 0x2ae457c8ba90b0236442538161022a0dbc09c8f86811b029c002800b004e14ec00188b50a36220c223802d155a2cb4663898300d60394162815f02c204e44768d87176611fc826406b877a08cc3fe86cb0042053a016c0050016009c28d8af923d5009e0168845004d00be29b85f6805b000c002800b0a36220c0b18041020a082c035816f0332042409c811d037a052c0b3879d002200b40178a6b093e092412384a70b062be457b8c45198e08dc6b6828d24de349467393e080d7002c020820b000a04140b18003004e146c44184c501f6176c08e8173021202340b580d101a601ac295858315f22bdc663882d01d501ae08e8163042e3594205404182c6069c086817902d6059c0844027800a002c28d804106be01ac8478027014a04740638147021101ae005804100d6031e001812f00810116660866280830114079814702b60104052871b0332042408e814b02ce00b401882151dde1c2430b404184160014082800b0a36000c441804101fe120457c8d03188a2ab46638289051a004c1dc9289130613c406386cf05ca50d41c48aa30bba113456d89230f2e07c457340f390820116005800302c6076c022821902b603cc05381630e36066408a861b0062052a10cc163023a04520edc4a7098a032e0b1871b0332259c08a40458006228c002800b0cc62ecc681851b0b0206f408a400b84ca086400180450f160d7c02387c316e6333445a89a3001600140ed813d036e2dd46228b77110607b408285252532032c35484af062e151c0f88925158d08660ed821904cb211400542198266000c022878b06be011c3e18b75198e2cb46228005110606dc08e855d03da1494944865313062524128404583b60112103c0f106ee0ee20f6c1f9022206140fa811901dd076e420800b800605f4005835f0f161f0c5ba8b7916e62cb46638dd5199a076c0db820703da0aac002888306be26044a289832472000c45a878b27a6240413288ff02061a7474282190d250aae0f6800302fa002c3c5835f0f862de46ea81db036e081c41c8003116a0014441878b06be1f0c5b98b75165a2de46ea8ccd0a4209941d3810b13460fc44d38dbd0a8e20b49744265800622d43c5835f000a220c350863506d211dc74285ef0433151c0ab862683db000c0be800b0f160d7c02387c316f237540ed81b7040e2dd46638b2d188a2ddc0028883023a157410c92391302260c4a2894904a24f4c47f8f050d3a07b407282aa83db000c0028883105a18a42d185ed03da2b92128c10525220a3414481d308d209141cc8cf104ba11ec5318d4d042d086608e817d0a4a0aac086816b0211081e0538173021204e408e8185116a00c4868869283b7000c005812f8f160d7c3e18b79175a001444185de8017002c1038003025e22d400580050cc62ea45568cc7107e05f444182c5022a03940c280110232149410583bd27a61cec4c1926f08ce053e17a933d0b5d04be005817d008e04742ae8115107e24c412881090b32312c046816b04ca085a08ac0a70211002e0be80030016076a03cc14f0d21002e10c80792942000c0ac854b116a0014082879d1106198c6c391451752122c6228aad165a002c1de4079825e20fc00188a3000a041410c8883008e0454105817d014e01e408481390296004401882bf188a2cb4663828d046649bc4c193d308d216bc5828b0b1a0238ac4db42bf80062ce48688f28843305f400180050a4a076e05a812f02f720fc0adc07903f204640a540b789861602022c13d2385000e0228845000501460a3819903b604340c140278f1e14f46824003800a0114013805106be086405b851b02b6423c030816d04de14ec26180031961056e3c78e23026209ba05bc027008a2114140405782da07dc22090ef014a07cc2f582011dde019c38c83f321d50146013804500a2015c42289e102da2d9c0fb88ef00561acc0a480a98bce18342b4407580b2168202bc04500ae0144013884311a62d9a02bc045004e210c1404051804e01140288845014a257a028c027043201d429e80050a36011444184c128e62be457b8afb15fe2ab467b8cd30ce602a44228057227207dc477802b029201a40fa882f081e20ec05b802500a227f41bc81531abd05260d4815f02f217ac32787e90cad02a603a80050a360114a398af9198e2bec17b8005110601d428d804528e62be4663898313022bec66984c1004e086402b93d311fe00ac0d4800302be01a4417840f1b89000e0028883198e26044a28045155a19cc596802701ca05e41dc81d300760ddc0014057828e04c44668169010604340bc805700b23acc7f8886b0d5d01d60228149027a24c483e8931027a011c03a90b10b35009e00285250416009c054817b004e082c166840681530864054816d004e082c0028525020a01144418047027a1f34631815b0212131c5ba8b7f128a2524034860f188a2cb466380a3044a02dc94886a10b8a498c417949e843321040224027841600142928105008a220c01380a902da278410c82bf0a76143c261858115f22bdc57d8aad165a331c666860b24e240940e9928924de187431b8d430d622c8c44a834b08990afe0a388cd0106042435880d50c1d08664f0816d008e04f43d6815b0212183c06a85fd0c1a364a054c20b000a14940828883043202a429e8af915ee04546228aad165a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f9201bc195034e059c1264025804a047c096802502c6047c7f28c250fda0cb401b811f02de09dc17d8210806f031c29e867900150096063800b01b6009401b83450f161f245b98ccd16fe340c451853d1b7a24f42c140db81b600de05b803681b7031c28a850900160d14001878f0a7a47545ba8b7916e62cb46ea8ccd004a228c03c8dbd24fa09f44d6891f188636c458a8be301a21a2c7ef85d318a60da4080827481a30f941674025907e0092063c163018e047c19440c7818e000c068800b0aaa1e3c02387cb16e633345bc8dd516fe37ec5ba8c45068a036c13e89ad05ae01e4079883f01d503ce124894d057242bc14340eb8016000c2aa878f01a2011c3e58b75188a031c5b98ccd01b626bc16b89ad12860d143fb831105de1d1c1f8828b0366312c143838b1b15036e0058345018e000c2aa878f008e1f2c5bc8bad16fe028c5ba8c450a86152416b80db0fee209c188803c81b712fc0d98223054a0a1a063c00301a2002c2aa878f008e1f2c5b98ccd16f237545bf80a302c6031c13e89af135a03ac48d891f09d2047c6a28527184a3f9422b84bf08c22bac3f68ff90446089c588832d03ce01a441f823b0bc603e409c8f2881a3058c45180d102623fe477b84cf01b60fe40b5836681d7002c06380030aaa1e3c3e58b73199a058c4d68943107e1d1c1458c4b0716425c282810f04cd03460b18895114609e400491e50262330c0b5824d1dee309480287ec818f002c00185550a92150c3c780470f962de45d68dd516fe028c16b87f7104e086c41f8311007a2c5425f8461044607ac15681e70bc63ca2005c0030d0a000c56f80c701a219ec5d98d0300161614063800315be058c28c817a80b7141c2898003135e26b448f8ce100b60dec4a5868b1696174c23b86e3049d016e48f8db117c60fc44a983950e4e016a03cc39900f1034641f82dc818f000c0468684816f0be40b181371e710246565844d16962f7423b8495059e0a4a012c0a7043e093407e8024811b20fc04f40498a1214541f84037823a37cc0488036804f029c0b180270296044c17d8c83042200d624984d8804f029c0b180f9049a0a54a209052804b0cac0b185eb011d002e00186850006058c29587790a7a001641f821880070094005800306be009c29d80050a364c9a016c1390b950096012802d07aa123c002800b004e14ec00188b50a36220c0468aad0ce6081c01a8af719ee33342e48d29009223d201ac0f3004b00b41ea848f000a002c013853b000622d428d8883006a02dc57c8af715f62bf45568cc71b4a33344df8bad1b22064c47a80c7004a24044be894501a2004c072854d2372083a068c2eb244d00960128ccd07aa123c00580270a76000c45a80050a36220c8088db112fa26a41ba810b1e09031e00580270a76000c45a84ad123e25a44d440b781fe002c002851b004e14ec2c084a7006a00b41058883098a05bc05b8d9102c203bc0848bf502f102de8ac800b004e14ec00188b5000a146c4418ba9174e331c6668193060500d6016820b07aa123c002800b004e14ec00188b50a36220c0638aad006a2bdc57e8da5199a2eb46c88161058a07b407281790f3a46e413e83bd007649a4176866a806b00d40638aad014e00b4002800b004e14ec00188b50a36220c2c080d122b223b45d98ba7141e333415a8db1004a01263cb912e806b00b41058003004e22d4002888301fe2bdc57e8ccd175a36440b081ed123e1e749f8402d800a002c013853b000622d428d8883009200b40758aad198e19cc10380b715ee2bf467b8034816f0014005851b004e00b429d80b681d7023401640358b9227f401a402d8006002c013853b000a146c441802d198e043407d8af7199a03aa07dc005009200b45568b2d1106002c28d8cc7130626044a380fb020604344a48027040e000c29d858122b2382c69481570006002c013853b116a001428d888327ae3a8207dc0050016146c44183bd08ce03ea086c0051106002c28d802d198e26044a38983165a2ab40018049004e14ec45a844701f6039407f8af715fa33345d68d91041e4f4c47f879d1d0903fe002800b004e146c8f540fb800a220c005851b004e081c001853b116a0ef431a823306d211dc17a8a831a023b140ab93d6805b000c02480050016009c29d851b11062be45d48bf7005a16046c8915902c203ac2628bf117da05bc55a8b3101de0394002800b004e146c441850f198a2a0c2ed83bd04660da417a40f3800a002c013853b0a3602da075cea10c521e5c93e40d1800a009c0b08d7b014e002c29d851b0b02129c70c811501de1c6c4b34049800a002c013853b0a36220c024808d198e26044c1894901a202dc00288830016146c013808d155a081c29d8003116a2bdc67b85c912021912068c0051106002c28d8049011a331c4c18027155a081c3398b2d0a76000c45a84a923f60c5c57b8afb19ee2a6c2e48e3b07ce3b1409c8b0501a203941d1815f00d20d42068c23318aa070a046c0050016009c29d851b15f202da024c0050016009c29d8003116a146c44180a7011a031c5568b2d198e26044c18945129201ac072810302be0b1409c81611b0e23b45d98ba7141e340c6d2901f0b020e8c8ac861f1b62012419087e50d2624143cb901080d7134403540c7814e001400580270a76000c45a851b1106) (ReplayFast.packedGroup 6 0x13348b8919704c208d40dc41138456500207dc00301761da400580c90a762294057804d058e23b45d38ccd1b4a2ecc68184c50b0220fc07489db231103a628385130a76000c78c8ee3135e247c48e8ce11b622c545f180d11fbd032605d800b114a02bc02682c711da2ec466e8ba7199a2ecc5078025000605f4074878b0d0e1f0c39c83a5019214ac5808dbd08ae247c48d891d16962a5456580dd86ea38e41f38157064903260be80470b22312c26784c904c2411435f89e302ed02ee00588a5015e0b1c4768bb31a06009400180bb0a76517a05dc17d1c6607744ea407980f20aa2057c181004a02ea04cc11f012303e403ccfbf0309013e0da94b4809b00940268047001614ec452804b058e23b45d98d0328be000c115883f004705bc0b681e500c2008c0bc83590bd6019a026c00b05ae14ec33c804b05ae0134005802513c20b5404c883f02da03ec0af404d801614ec16388a5004a000c082851928be2be457b8c45155a333482f9271077220cc1bc882703c638bc6b98bdf009e382c0d980c705060f6c12e404b830220fc139403382c235ea012c0250016012c01981610a96000c089816f009a01e445a879d02b24f5c13580910f962dd45bf8b7916e62cb45078d031baa33341f58f7b0752016a048c9d71edd01e6089816f009600cc0b080250016000c6bd89d71e3e2dfc681922502d10136089816f004a002c025803302c2000c026826b01d607e4077817917ea129c7a4404d806605bc064404b80660584012800b0a96000c057811301d61e3c3e58b7f16f22dcc6fd8a0f1baa333402680dd06e606b445a815927ae4c44a1f8079094234bc77183ef09ea096c246804b05cd01360018033022603ac3c780250016024445a804c812300cc0b084f70226000c01980eb0f1e02bc3e58b73199a002c9f8891f0a9626b413e8b7f1a062dd4596816f02c2009461d92af0fde129c8b8858309c21454024884d0121044e01281130016152c3c787cb21d22dfa089c003006603ae0b08f2a815f000c0198161004a002c0538d7b11b2275c44a92db015e06b4026808f823e03ba026c1590a96000c1a287c916fe2de45b98dfb1baa3334a1f8ead13ca46e4349827d27e226b4246804d03fa49ec1674035a55e00d404740af800600cc01284c502c235ec4eb88d925b62254053800b0a961f2c5bf8b7916e637ec6818dd5199a02bc2c1827d27e23c6448f80eb023e3efc06e8c250cae219463840eb988609cc58a81590bc61a4a019c0eb0016044c41f803282270b1c452878f234900ce07582c70066044c00588a50a96000c3b4871b0fae1df473281590cf645146c38bb3174e24745078da506a63ca441986c4822703ac1638025001613146cd410d93b60aea07dc179023217ac0a486570fd24532075c83f0066017e08f8181058900ce00588a5004a00cc16392a2806700cc0c0805f0f3a067a02fc033004a002c452854b01d620fc02f409192960242075c34523aa15fc5b9893d17e5017e0c082c5022a093402f935080670094005883f006622942a593c110662bdc666827d15f22ab46228003058e041428c83b9104e0de462e8e2f17be013c75183db092a2d2a019c0330f2a1e740058025114a152c9e08af7199a09f457d8cd319ee1314047831507da05340a982af132d023e053818106d60bec0d4808f01f2035e2f5824c8067002c01288a50a964f0457e8bad15ee333467b8d6d1e3202bc9f889ad123e002c452854b0ce220cc3f289ff15520c941f683e7029a13cc1c34025800605f4664800b004a02d40d8402580162294012878f0d3200ca057c153270d00ce012878f0016229402387cb16e633349f88b791baa2dfc5078dfb0006246c16b8159237225cc7944025801600941638047114a152c00182d70f3a056447691451182361c5d98ba71236247c6fd8a0f199a0af44f28353135a079c4a9832515222f72012c00313aa002c0be8909107e422405382c5022a093407e805f0cad002e00181630016009406b80eb13ea02bc08e8df301f605bc08d80330456264c1eb92de806700940b180af023a03ec0b78003001603ac4fa80330b9637cc06b878b068a14643e48b75188a0a24122810c81f703ec020410d85b2264c38289e2821737cc08e8d6508aa098416940fb8016000c0b1802501d6035c4fa80af00660d1428c8c1d0f161f2c5ba8c45068a031c0178bbb0a6e14c45658b2d020a19a428c929916ee26fc00184c501ea1aec32d864906460fc44a040339be604740b1939102160e4c0b5840b078200ca057c00b004a02bc07d800302c603ac85284a702c607bc872817904ed03ee06b800b222a2dfc681800302c60094075853d278102f611280bd044502be07d800302c6002c01280eb0a7a035c3c58345020a14643e48b7516fe2dcc6228aad165a340c666850d01da160c28c8105051a1174334927d095a36c470587e5154a0c8c1c480af077503ee00181630016009407580fb023e0502085c163021e044c1c68ddd212e239475940fb80060094005816301d614f41a280fb0afe129c07fd1f3021e0a6a07dc345185103ae0db92e081af3b54012c00b004a03ac06b40f383ce088a075c2c70fed036e0018db101e9035e06b80250016036c451878b0d31036e0058345004a041400180db050a155206dc00b004a0d1c16b40c7820a)) (q (ReplayFast.packedGroup 6 0x3aa013c0a7004e0be47988137260a03e204fc041014e027c06e826881d7000c67740dd8006485c2bc8ba880cf000c2b087af1222495418087db186a1bfc37e86a6806700cc033884501b7000c0be918480cf000c48880670ec2276c88887da806700cc064c0030ac21ebc48892550fb61b4c2d986c10dfe1bf471389648067000c4888033027a35ea019c83f0065013600180da80670134019804d1082032206dc55f0266399a064c003122205f48bf80a704d61b9a05fc00319721c3c65e8e47103624da033c0031222446a026c00312221eac3ec87db009a211400189110f563782026c0030da606c40be85b3230901261ed83e503a500be1bc82f10771002e28492968007002c4228002804b04e407c400381ba009402e80bf000600bc03388b500921e2c026853b0016130c417883b0192160457b8aff19ee36946668cdd0b92264477186870f8617cc1d28e930d150326289850719c236c458a80c90fca2de41bd8dd51fbd02fe0018067009a00bc29d800b0092130c35b86bb123a26445ff8bf91a0626fc0758580800700bc03388b500921e2c026853b0016130c0018447062e247c4c88bff17f22ff4417883b141e26fc66e83e712821a1c1bc8e3080cf019c422800a80cf009406e816d01b600bc0058003017e0294030822b03e617ac03380f524620cec4c98493233503d63f588c50c9d02fe02480dd004a036c02e80fb0f021e1c026800b005e14ec5a48aff19ba2bec6698af7199a2be4556816d098630a411e873901ee2b6452580f5296a06bc5a18f7703ea057c0728179077a0ecc0c782f106460dd444a80be81eb0134005802f0a762d2457d89bf0986000c223891f01ea250207dc04d0092002c017853b288903de02483a508b20134005802f0a762d2457d89bf0986000c28980eb123e12c44a0883b03e2202a06dc04d00920d14005851f005d00fe0308057023d00be005884501ba04740128147005e0294084402f80920374012814703da0d14026800b005e1464847402f80920134012814701ba07b41a287cd16ee26fc5bf8d0301462dd45968b730016130c0018c29211e00fc2818de70a622944017915117761e2c07b94b5036a09c406d864907ca0f845a240f78016013426186b70d76036a07ac83b101503ae005804d0986144c28380da81bb0124026853d1586002a024c00300921da406e802513ae0c0483793bf20d903a67778f770305037600180490ed200944eb87dd0fb21be43df800300921da401289d70fba1f6437c90690db21b5c26540d1823e04fc4c78dc9100638fa05fc0031d062d2c9ea89a88093002c4228003004a275c05f80490e1e494205fc003004a275c041804d001614f43b58af915ee2ab46b68cf7199a03dc0828519017e22d43ce81591e3223044d683eb13ca432c42d89530646519a05fc0250006275c0164083828e35ea03ac17f023a27840d08083032e01d412640bb85de048202dc1050a1a03b471e404d804a04f40018cc8809330d460088770fb900ce05a813302b500b64ed8c12804b2104005c00b000601340b0802525c214ec05d8033006a084c45a878b009205bc11581ed00aa016c2c08af915ee2bfc5568cf71b4a33340c98cdd132249f477187c30d0e032448f83a5152a2f8405f89530fc219640169268817f22d406e405b8176009402681610066084c3c58003006a4b842898507017e247c48e8acb01922dcc666805a8193169c3e1405b800600940268033006a058497085130a0e02fc064891d03da02ec109878b001622d429d8b7516f22cb46ea805a81930bc419183f0817f0094026816100064b8405d80330016084c024822b03da01543c588b513222fe45fd8bfd105a20e44df8dd519ba25043e18687186e0e945da880b1606173c1f1405582de129c08b824103964b440c286f905520a3c0dc404f82c2083c084816502f101262628f48806b058497089f5023e3efc0c282a901f205ac12f910f03a100ce05d800b000601340b0802525c214ec1a28349000601340b0802525c202ec1a289f5001614ec019816f035606b402e88b50f9a2dd45bf8b7916e631145968d031baa33344c88ee3123e00d42c184b90092138427a8455050e080c0d78116809336c45658e0b17c635cc0688691027205440ab82a91a52039402a40358a1214546d88e0b17c60344348813902a2055c1548d2901ca0da413a4033800601340b0802525c202ec1a2800b0a76131401988b50f16010c3e385090a2a2dd45bf8b7916e62cb40518dd5199a264493e8ee3123e24746218db114a22c545f194b501a209ec7ef868b0bfe09d2019c0bb000601340b0802525c213141a2800b0a7600cc02487870f021f345b78b7f16ee142428a80a3137e00d448f8c4301b62944027403582c227d401a84c5128220e447d8c3b101602fc61286c3006206fa01ac0a700690126026816109ee02ec001804d02c2009497083450f8e2ddc4df8b73199a2dfc051800b0a76010c28a8509098a26b44d7891f123a310c6d88a51296a06d407a894b00921fbc61d40bb8006013407540af8ce24732026c04d0016229405782c711da2ea45d98ba717622ab46818da5199a337406480bb107e34bc48e891f0f161a1c29d8f1901d2160425c87c3074a2b6435e8b0f1b623f7c1ba854d077102ee01280bb00061da407d816f0226) (ReplayFast.packedGroup 6 0x229c44a800f02da42cc01080d700c100860078843032100164208005001f0044023802d0042229c44d853900a60304025851b001e130c220858115f231145568b2d198e19cc103884303ee0414026892f1dda0d32007c011005a008445380530096011c097883f0e36003a029c003139a0372025c011005a0084453819f005321040c04021908200840088047011a20fc02f80fb15f23d7476784a70195004e0bf82908023004400980c900cd004e0018011005a225400988a702da42cc0258029107e07dc2f5844102f2029c0af40298006012c01688950022004c453816d21661ebc08f815f0152000c01688950022004c453816d2166012c08f815f00b206440d285fd01621744014886b079d012e0018011005a004c45384c5112a069430e804b0a3220fc2c48af9188a2cb4663805f04164a44026c105058e082c93782c327a616bc58591f4809721040c840138022004c41f809e8027000c00884c50f5e04742b782d9048a004c0828519107e16240968af9139a311410582888027000c00887af0ade047416c802d112a01d40bf949b20663792008c003005a225400880131222013445387ab20d61f641e286fd0df6193423c8c4c80272104009401d803a0bd2013ca4702061b8c0e480f28027000c0168027114e0044025883f22722734053853927822be45568afb19a6004c086404b823e0ada013c0110043058c0bd40119082004200bc1310d6205fc00480b30ba10046001802d112a005c0088911054d004600180170f5600b4013889b0a724f0457c8af7155a2cb46b6883f00960b1c0828519040e0ee41de83dd112a20cc0f18053002200840d480ab049d012e00b804a804f000c26280170f5600b444a813102ea1ac40328f5d107e2be405385e70bd203ec0b8849d0291005e001802d114e009c19e8105058e227c44c88a7098a14647ae883f019e2be457b8afb15fa31145568b2d1ada334c5d683bd077220cc104847500b62c2c5548495169607ac3cc840f012e005c34181c4804f000c01688a7004e0cf202fc00300bd009e01688a702c620fc01340cf84960f6c0248f0d051102ce00188d10ee9023e00182fb05fa0be40a58c7f1fc500ce0bc9196805b00cc0168845107e0582019c0030066017e4e680031bc21a7c88d4033800600cc02f808f0e36029405987af0fae08c405280ce8167000c019802d00be023c05980e702b902ce420813f028e220c08b408f8006017c04780b316ce039e42089d0817f16bc149409f80061ebc2b7811d013e0b6412f81f48167000c047805f006600b40598af915ee2ab46638cf71082274409f81472272446c441851b0ce614e40ac8739258d02ce92394a302fd023e001803300be02cc016851d04163b3457c8c45198e21044e8813f028e220c08280c70ca6045c4c1859712861ebc47d847b22361f6c131934b017d017e0018033005a05840b181810a36017c047871b01ce45c4077856704c21ebc6d6856881df039c25380330a7203d42c040e780061c6c05382410486073c88887d7078a1c249a8408f805a058407a808f0066131402f802d0302146c0b080c102c647ac2c0852d0cc62ea45968cc700061ebc05389db0ad21f5c30d86e90e7216743988292813f000c3d7815f05b6276c0bc820d0ad1023e019802d0302058407b81628027030428d8207098a03940bc802f002600ec0f18c53003b005c00e822680bf000c01681610302058c019812f0f5e017c38d87d7014e033a02fc1050416146c262858915f231145568cc7018e4a440178013078e04aa016c003005a274441f805e8103043c0e3405f8006017c01689cd13a221040f68081020a00cc105851d0182198c5d48aad165a331c035898280bf000c01689d1107e000c01689d10066027c29c805f139a07e43318bb31a064f0438d80a5011e03bc28d8967094e160202fc003005a27444e68033013e039c420883f00bd027e001802d13a220fc001802d139a274404f8003005a044c4e6402d9af600b40a04001800604742b7816b000205e408f832b2592102c468839c81bb000c7b6876122220622016cd7b108200b2066c399019900b600180dd027620fc01640fd8006326404e814b05f60dc41b58d6509b1027614a80f8805b029c08d809d00060b1c019853901ba00b413588ed222e057204ec2c5022a093407e809c8237046c0ad414981aa174208dc033006e076c16385191e29037608d800301ba1ebc0a487db0fb205cc36985b305c2013a0a4c0dd028320fc096c0030f5e378206ec12d108a0372096c12d1af504de4c1898111fe4cda097c0030a36220c1059225020a2be463c8c45155a331c1468eed204a004c32993d319ce007417a895517aa2a0a096c033025a14e406088ed1766340c4f393c121da056401980c111da2ecc50783eb07da0c540b78d03025e40e42c0412f86e60752096d179107e037207dc0030a3603ea090c4a11d31037606e811b908235ea08bc0030a36130c29c858115f22ab4103867315ee33dc6638c450416041432993d318f2328c8128e7312aa054c4f84113800600cc0ad851d1d9a2be4420830901f7041419740dd81ba017c6bd803301ef14e4a0e40e78006146c441853904164894082870115f231e44198827188a2ab4651902528d1017e001803301ce017c4f380f595fa2eb433140dd813e))) (q (q (ReplayFast.packedGroup 6 0x146428e87cd16fe2de46818bad1aea00b6338827f0e1500ae0028003001e00642628007005600c40b081ed005a2dd45bf8b7916ee2cb40518d031bd626fc01a851b0a0e144c9a68ce11b6235cc5288a4717762f140ff807300de01f4371912b02a20e6450982590d761ae41d2864923b900d60168b7f014600c4003802b098a047c01a806902d6089c12f92e4806b047c0b08090805b0014001803102c200ac00780070c5e18ec3e68035139627d439c8ce108f600b2018c0070056003c00c84c5107e029c0188b7f16f2340c5d685870dbe060404c4031800a000c26280070c5e1f2c11e863904121e1435e8bb31756294c0518d03137e4d342c3852d0a5100ae0028003001e00641a285190a3a1f345bf8b791a062eb46ba801d90664d34413809a801f000c0028019098a001c007802504262e2c2c48afb15fa2bfc66989bf175a337416887cd047a291c5ae83a50f461bbc37682250446250400a8404801f00140018019098a001c00e802b02c22e2c2c4877f0f0a2be457d8aff001e2ab466989bf19ba07b4317863b0f9a08f45dc8bc3139627d439c86bd14a62924016847b23ba52d42348c3718aa040c0e4402d8006001c2ab8454805700142628019003a001c01280351e6618ea012c0250009009e349865910510076002858915fa2bfc5d68cdd0c5e0b4200cc003000e15bc08e81630032007428c851b00021df47d087b70d86009c46589f502163b1a013c0050f962ddc4df8b79175a2dfc68185070a3613141638833234a4f040918f51176e02e2012c3451e6e0012010c25f02d5007600280071e6e2e2c1a2877d000100660038190801f001408283450f9a2dd45bf8c451a06031c94c85890b0a2d2c255863c801b0a742d481768003000c0b1811d0ade0b6412f82610001001e002800f000e0214006801880370014441819b0ce6081c4fe401980064272006c005001e001c04281b7098a1e3469885390105001e0018005001a1e243c18007001e06dc09d851b11060d7c3e68c1d16ea14bc29a8cc7214500360018005000e003c0db800d0276146c441835f187a058426287c700862dd45bf852b0a5e14d429c821d155a331c0518de5078e260c1b9890111fe18cc5658a87003600741dd400d800a003c0db84c5222a2dfc681800d28d60062006c0050006003c0db911516fe340c0518b75198e2cb4262800706be220c28d8c631306050c60e890111fe14d42268acb17ba006c32d800c8037001400781b7098a001c08280268033000c602800f800e003c00c8021016a006a010c005058e0d1441f85d710820a7a00cc84100060014007802101b618ec5bf80a316ea331c596835f000e0b1c41f8833104e0a7c053802503c62d6c5858bdd0e1a00ac24c86a10b3e16bc0f58019003e0882015c0051ae62c2c3c6863b16fe37ec5ba8b2d06be001c16380f102061b8c2d7815503ce0a4c83180ac804b001431d8b75165a0d7c0078133000e22641bd866900fe03940124021908200140038105068a0b1c3e68b75165a1264007883f053e02ec1cc8005000e04141a282c70f9a2dd45968233188a14340638b7f014620cc41381e31c5e2c2c70584b303d24434111801922ad003e0028007068e20fc4198827098a21040078b7f16f2340c5d69009278251ac2c4852f09ba048c71788490041003e0028841107e001c1a391150e5e078c4248021001e0b42010c003014e04c446d81710c9e05e2008c00506be146c847400f800a001c5d98bb11a0633748048f4b0f9633843c4862a800f0014003800f1082001a007c13f010a35ea003c00f01b6001400780110a721314003811f004230a49e08d3108b20e9457e8789169601da010c00300c5001e0018011001e060400380210275001e0018011001e001c6ba4021800a14e41a286550f9a4bf413985090a2a2de42558e0b175a02ba003c00502b21e341a287c516f2375432c8bad16fe340c5078dfb0a72229c7a593fd203e23b44088311000d00460078011107e000c0614011814e060405b80fc801f001401b8011001e02d4165401b907e0a02007c011023e00dc0c0800f0042029c07c8139003600ac0d4401b800a131429c835f0f1a025460e8b7f16f22ddc28585171bf637544df9133262250fc32c81e9198a11346d88e9f144e2f7400d89750c4620344a0401b8006001404a8b75198e2cb41af870d169617e432d82530526006c0834021800600dc0078021187a1442010c005000613141af87cd16ee26fc41c8b791baa2dfc6fd8539183a145c28581590f1a1964899943f03d22b146d88bbd0fca477445981208023001401b8011036e30e45bc8dd516ea331c01088a7107e0a8a010c003000a06dc0608833107e209c15180a702b21e3432c84a10d2638bc62e85cd17be186436a870d0e3e1ba45a54011800a0d7c28e85391839003e002800306be1f345bc8bad16fe340c5ba8cc7165a030429c88ed1a6e40243388c4f114212dc7058db11c5e2f8c39f89551dad00160018005005a27445bd4005805a0044023800f000a229c0b680210062012c22081a303f5012e0018031001e00b400288a702da1ebc008816f010e08040f94031804200b40078005114e0044023883f006211040f2403180060044002800f005a229c44a81a5004220fc0b7818b01aa04d40188ce48043000c008802d000a) (ReplayFast.packedGroup 6 0x3b3c0038003119604fc047801322e215941c58e3f24be0932009c00701fd003e0038005107e0294007835f068a00b4002800d00260b1c3c680310e5e2dfc5bc8d03175a4694998826d003900c6006801304122ecc681933104da2b2c67093928027001c0068005001e0d1439c883f014a047c0e88dc9048a072c00a878d00264c4453e8d6d175a2dcc3978208802705fc0a580f8801f001c41f80a5007a01240168841001a001400982c70a36011445388ed1752331c4c1883f155a2cb40358103176233740078785006101260068005008a229c00982c711da2ec466e8bb31a061464023c62f256901160018007001a00f441f80a50ade047402280150bca022438c82431dde08040bc822909ae11b46e482970db6097c6394045801a000c002803d00260b1c08282b106b500f60068013058e005c5bf8b791a062eb4998826d11da007623a88331b623d44283932c8027001c41f80a5008a0074009802d97d20062009c005001a001c009801702b214e40508b7f094e130c50781811b550076002800d107e00b4023801d17662ec46818cdd269a18bc0eb401d800a003410488330c5e209c5bf8d030a064d3400e93970079011e4208046805b003400b8b7f16f2340c5d6802d0027001c0094045808a01244208007023e060403c4049801a024c00b4045800e0014006883f014a147402280490f9218bc3be804b01b24ad2025c003000e15bc08e81c102fe06ec04082da80930034060883f16fe2de46818bad1d9e3f74023c00700060604052856f023a0272022c00d0a3a030400b8b75198e260c48083c724de2ddc4df8b7f1a062cb441f8827127e24e42c181430a6a18cc092903d161204041bd80be8087001c00a8f77030608ac64d8ae922e100ee8b88261047d005600381cf002900de0018126806b1f34002402d803a3d2a00cc0070456006400a8eee80570dec1bc82930b3a110a012c0e502f200ec3034019800e073c35f822b1ec603a200bd3cb00090056003800303963e840c2900a8023001c0b7811d02c60422006c047000f000c003800d0ac2006409e9314801f0114002400d80060054006800f00220064a31400f801e001c00a801700332104006401782da04fc1644015800a003c00684c1002a006428d8513002e00ac299934d1852511457d8aff08b20e943c28cd3137e337435e83d914920092015c005002e005400c8507001e00340038ce11ae618bc5bf802b074a0964016807b00e206743718c5302a20332016c00500560e9400c801519c211645a5862f16ee26fc5bf80a30a0e144c6d88bbb001a146c260822510761bd42d6402b800a006400a8ce10c5e2dfc5078b75165a2ab428985071c16005c006802b00f601c40ce86e318a619a432f815121a638bc45983e88057001400c801519c218bc5bf80a316ea2cb452385070a2636c4006800f0982089c41d882f20ca1f941bd866e802f005c0068007001e0474420826e8033001c00680171082017200ac005001e003426080191716423c2c480110efe1e1422c8afb15fe1af466989bf19ba292400a844707b20096246922b044900560018005001a0064008801513962e2c3bf8785211e116404186bd14d2292452984c10b122bec54d8cd311ea2be40078007296a009403d8071039219ac694844906ee05440788259142500960078007001a130435e8a53296a2d0c112835106323a5a010c0031396034200cc007002a017400bc84500190056002800d28e62bf457f8bad19ba20ac41b862f03c23472007c00f004a147428c80150006272c0a24015800a000c1a287cd16f22eb45bf8d03004a1464003800f0f6e0034260802d0ade236c00b400f800a0d1400687cd16fe340c007851928e5003e001800f027e009428e9180801f00141a2800d09821f348478d3716ea2dfc5bc88430a12145459680a3175a20ac41b803d090a0894111807b00e206d413d80bb16061f9458289fd0b5e0312006c003000e003c0be8019001e0b5c0018005000e003c06d835f02fa15840108015176233743e1877d005605940bc800c80630014001835f13060f1c4c08129120223fc5a58be115120bd41da83750ccd00ae001817d0ac20b641308b90801b164462584c904c2003200ac003001e036c47b80c11fba0052010c003000e003c06d817d0042149471989d31066038c002882718722dd45968c4501820d7c00380e5049a02ec24c8233009200ec0f183990be235cc0364021800a000c003800f01b60d7c0be85610042274c8bf8593020a220c6258c3909c212646318b7507320dec1f28c4512aa0a24a308be08043001400a800f01b6229c07040158006003c0be80070ac2047400a8001082226e476382b3099e042a00ac007001e008406d81910a4a0052010c00302fa00664e98e32802b000c0028007001e036c31d8b75198e2cb4622811d06be15840608c63130606440828289009213d4128400f8006001c2628019001e00ac3db816d0062084c00a8b7f16f2340c5d685870a561b7c79d8181023e05ac07c40158006001400c802b000e13140078031042605b43e5863b0f9a08f439c83a5141a1bbc37680210a2600d4299934d15ee2bec57e8a2519a62eb418e8225044620fc16886e3002a063201ac513098a33842e18a471766028c05e40218302047c0e8802101f100c60028003068a)) (q (ReplayFast.packedGroup 6 0x13a007c00b00aa003c0098015002e20fc0074015802a047c030801b0042016402d807901320a5c045825f00ca013423680810df60f3c02f8055073e011443580468043006c08f801500be015416c808501360b6c130802b08aa026418286db0071006e08f805f009e097c046807e802f012402b81f300c6008a009c00f006a2dfc5bc8d03175a028c03d830b005e00c400d400f806a002c02a800f0026012403981f28027002c42280a4801f2dfc6818b7500fa009c0108097006d002e007800b002320fc0248841011d002e007800b002200d2005c14700660424005806a80232dfc6818b75198e311403e800f028e019c0198027020a14340108089051a00ec01e80691106194c0488013012a03ac09a80d501a600440208de48027220c5ba8cc7165a024c0e9808710b20092007c013006a2dfc5bc8d03175a01b401d800d0302003c03d801b002e129c8ac830b0062047c041807701f1003e01a8b7f1a062de45d6807d001b01b404e806f00f6003c0508036800b00141688bb31a0601c403d809e8017014c0bc4007800e002c01f800c814b002c10940238016001c0114051800e002c0284057801a001c00580568147140c00640a18b860032001c0030016518a030c0070016018204fcce100190276136800c8013002c004409b800e002c11640058e5e001204cc007232d025e0038740812b002c0ef40938d420012048cce70019023e0058268811b001c7c9408b800e0a82044d2d50009021e0038c0c810b001c2d54083800e07ba040c7bd000901fe0058f5480fb001c00581ac80f74d34006407980064d2a03bc00b035101d60038be880e7002c0018f1c80e34ad4006406f9e960032036d247001901ae003819880d3000c8c040678006002c46d4065800e326a031c0070401017e001800b0f6d0176001856e80b7000c2b34059800615b202ac00b02d9014e003808a809f001c0c1404d800e3bba024c0070149011e00586b4808b000c00588ce8083000c4dd403d801605c201dc00702dd00de001813a8067002c09840318a120032017c52d001900b600381ca8057001c10140278a32003200fc35f000900761a280048037161400640178b0e0032009c5390019004600586b0801f146c006400b80060014006800f00160d7c4e5813b004e020c261878d0a7234c2005c003001a003c009801716fe340c005851b139604ec01392470105002e0068007002e2dfc681801100163d2c5f4801e8017003c008800b028e010400e81ec802f00340098017004e146c00d401f800e0044052800b002a3bbc1008179291a07ca00dc007000a003400b8027001e0044052800b009e130c0f6814700261f0c3bf8785003e14b41ba858115f22bdc5568cc719ee0ad400d86891abd007e003800d0026009c441800f001600440f68147014a013c00f853323d62be457b8aad198e33dc022801b06f2055c6af401f8026009c4418e9925de007a013c00700220294005802c803f00340038011001e0294005804f03da051c41780131a7e03940e6883b0986005474c898317da2fac59889bf005600dc4a04011908a004200ec00d09863ccc00b4011801a00140098011003a141c0178005000e0074270917102de002c00a81d91936081410082030f7a00ca00ec005001a004400f8013001e0584005801d0a3627d4013878d0a721f2c6988b791baa00c200ec00d000a0044005801d0e720d7c021802f8f1a38347a5401d800a0034008801f0026003c0b0800b003a220c4fa9201004f000c003816f00790076002801d0f0a009a00fc003000e003c0b0816f001604e40ac82a9002a05e408c82011e8e326c9a5917104c208e200ec005001a000c003800f02c205bc00580270efa1e3400e89f504564d2c01d822e803b001c002800d0006009c3bf878d0022003c0b0816f005e01145f88bed17d6340c59889bf23d6007c74c804723ba00745e04047801a001c002800f02c20aa4088800b002a015472d820505821ef414c4045800604da017c00b002a004c4568379008a3a644c18bf117da2ad4598802f005606142e54045801a14cc76091ea804f00140068003000e0044007816102de002c3e18b7f1a063d2c01389f5007b010c115934b1ec608bc1ef8dac804f003400280130f862dfc68191eb16f237545ba8cc727a6260c01380de804b000c35d898112aa00745ef401f80160092008c041001700340028013068a14640058d350041002e001800d000e0044009800b001e146409d812f0e81004600680050026002c28c8af916ea011a005c00d0006004c28c800f0016008457c85791396020a005c005000e000c006800f0026041428c83450276004444180950f1a033c5ba8b7f188a2cb46638dfb051a03b400586690d42194c6738237003e25540aa92c117b90086766800c8027001400780130e720d7c1a280208027001c0078013027e061a009c00d0006003c00b8b7f1a06004c08f803d248e018c0068007000a005c5bf8dfb0f1a4c441228254807b001c009811f04ad004e001800f027e004c8c04031801a196425c84ad003a382a013c6591f5e009a00ec839244d004e002800d0f1a005c5bf8dfb002614e494a8b791baa056432c8ead1a06283c5ba8cc70a3a0f1c2c184b9095a382c5528e2f070e22cc1f788190d25004e001801716fe340c00780c3001a) (q (ReplayFast.packedGroup 2 0x1da007c01100050036001800f000b00145bf8b791a062eb4006400f8012000c08f802901f1002e0168dc88007000c000c01f0001002600e8000800f1ce4000c00b00be003c00480510002210c00340098016003c004805500be017416c8245004e04141448c4516ea00d2004c05d00ce017c0bf804b0012) (ReplayFast.packedGroup 1 0x1007621140244001800200240038003008600644228074800700240038003001e0014006811f0016))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  intro h16 h24 h40 h44 h52 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2556 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z543,Z3330,Z543,Z543⟩,⟨Z1189,Z3893,Z1189,Z1189⟩,Z1822⟩,⟨⟨Z159,Z2748,Z159,Z159⟩,⟨Z691,Z3467,Z691,Z691⟩,(R u25 Z1344 25),Z1992⟩,⟨⟨Z265,(R u60 Z2959 60),Z265,Z265⟩,⟨Z924,Z3619,Z924,Z924⟩,(R u89 Z1491 89),(R u105 Z2207 105)⟩,⟨⟨Z348,(R Z3182 u64 64),Z348,Z348⟩,⟨Z1058,Z3765,Z1058,Z1058⟩,(R (R Z1628 u24 24) u64 64),Z2385⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2615 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z587 u16 16) u44 44),Z3363,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1233,Z1874⟩,⟨⟨Z183,Z2794,Z183,Z183⟩,⟨Z724,Z3515,Z724,Z724⟩,(R u89 Z1382 89),Z2019⟩,⟨⟨Z288,(R u60 Z3009 60),Z288,Z288⟩,⟨Z955,Z3660,Z955,Z955⟩,Z1518,(R Z2273 u124 124)⟩,⟨⟨Z391,Z3229,Z391,Z391⟩,⟨Z1095,Z3822,Z1095,Z1095⟩,Z1724,Z2405⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 (R u52 Z2646 52) 60),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z616 u80 80),Z3412,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1249,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨(R u1 Z205 1),Z2817,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z761,Z3543,Z761,Z761⟩,Z1411,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z305,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z305,Z305⟩,⟨Z989,Z3688,Z989,Z989⟩,Z1568,Z2337⟩,⟨⟨Z478,Z3259,Z478,Z478⟩,⟨Z1124,Z3855,Z1124,Z1124⟩,Z1756,Z2435⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2718 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z647,Z3441,Z647,Z647⟩,(R u25 Z1294 25),(R Z1948 u40 40)⟩,⟨⟨(R u65 Z239 65),Z2836,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z894,Z3591,Z894,Z894⟩,Z1447,(R u105 Z2151 105)⟩,⟨⟨Z329,(R (R Z3156 u109 109) u121 121),Z329,Z329⟩,⟨Z1027,Z3733,Z1027,Z1027⟩,Z1589,Z2367⟩,⟨⟨(R Z509 u73 73),(R Z3312 u124 124),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1167,Z3871,Z1167,Z1167⟩,(R Z1788 u33 33),(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z548,Z3334,Z548,Z548⟩,⟨Z1193,Z3901,Z1193,Z1193⟩,Z1846⟩,⟨⟨Z165,Z2752,Z165,Z165⟩,⟨(R Z695 u16 16),Z3495,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1355 25),Z1997⟩,⟨⟨Z270,Z2989,Z270,Z270⟩,⟨Z928,Z3637,Z928,Z928⟩,Z1503,(R u105 Z2211 105)⟩,⟨⟨Z352,(R Z3207 u94 94),Z352,Z352⟩,⟨(R Z1068 u17 17),Z3773,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2389⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u52 Z2634 52),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z593,Z3375,Z593,Z593⟩,Z1237,Z1881⟩,⟨⟨Z187,Z2801,Z187,Z187⟩,⟨Z738,Z3525,Z738,Z738⟩,Z1399,Z2023⟩,⟨⟨Z292,Z3042,Z292,Z292⟩,⟨Z967,Z3670,Z967,Z967⟩,Z1525,(R u41 Z2283 41)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z3233 u64 64),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1104,Z3827,Z1104,Z1104⟩,Z1732,Z2415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2681,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z621,Z3420,Z621,Z621⟩,(R u25 Z1257 25),Z1929⟩,⟨⟨(R u1 Z212 1),Z2821,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z765,Z3559,Z765,Z765⟩,Z1425,(R u41 Z2124 41)⟩,⟨⟨Z309,Z3109,Z309,Z309⟩,⟨(R u52 Z998 52),Z3703,(R u52 Z998 52),(R u52 Z998 52)⟩,Z1572,Z2341⟩,⟨⟨(R Z484 u9 9),Z3263,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3859,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R Z1762 u97 97),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨Z141,(R u113 Z2725 113),Z141,Z141⟩,⟨(R (R Z669 u73 73) u109 109),Z3449,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1298 25),Z1957⟩,⟨⟨Z250,Z2840,Z250,Z250⟩,⟨Z900,Z3598,Z900,Z900⟩,(R u25 Z1454 25),Z2170⟩,⟨⟨Z333,Z3164,Z333,Z333⟩,⟨(R Z1037 u116 116),Z3746,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1596,Z2371⟩,⟨⟨Z518,Z3317,Z518,Z518⟩,⟨(R Z1171 u24 24),Z3875,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1797,(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u52 (R u49 Z2579 49) 52),Z35,Z35⟩,⟨(R Z560 u73 73),Z3341,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1198,Z3907,Z1198,Z1198⟩,(R (R Z1865 u104 104) u116 116)⟩,⟨⟨Z175,Z2757,Z175,Z175⟩,⟨Z704,Z3501,Z704,Z704⟩,(R u89 Z1368 89),(R Z2001 u40 40)⟩,⟨⟨Z277,(R (R Z2993 u121 121) u124 124),Z277,Z277⟩,⟨(R Z933 u81 81),Z3645,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1510,Z2256⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3211,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1076,Z3801,Z1076,Z1076⟩,(R (R Z1653 u80 80) u94 94),Z2396⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u52 Z2638 52),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z600,Z3388,Z600,Z600⟩,Z1241,(R Z1893 u33 33)⟩,⟨⟨Z191,Z2805,Z191,Z191⟩,⟨Z743,Z3531,Z743,Z743⟩,(R u60 Z1403 60),(R Z2027 u104 104)⟩,⟨⟨Z296,(R (R Z3046 u121 121) u124 124),Z296,Z296⟩,⟨Z971,Z3675,Z971,Z971⟩,Z1557,(R u41 Z2293 41)⟩,⟨⟨Z470,Z3238,Z470,Z470⟩,⟨Z1115,Z3831,Z1115,Z1115⟩,(R Z1737 u33 33),Z2425⟩⟩,⟨⟨⟨Z113,(R u49 Z2688 49),Z113,Z113⟩,⟨Z632,Z3428,Z632,Z632⟩,(R u89 Z1273 89),Z1933⟩,⟨⟨(R u65 Z225 65),Z2828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z769,Z3566,Z769,Z769⟩,Z1432,(R Z2143 u44 44)⟩,⟨⟨Z316,(R Z3128 u57 57),Z316,Z316⟩,⟨(R Z1010 u24 24),Z3710,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1581,Z2345⟩,⟨⟨Z500,Z3298,Z500,Z500⟩,⟨(R (R Z1147 u94 94) u118 118),Z3863,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1771,Z2467⟩⟩,⟨⟨⟨Z149,Z2737,Z149,Z149⟩,⟨Z677,Z3455,Z677,Z677⟩,(R u89 Z1318 89),(R Z1972 u104 104)⟩,⟨⟨Z257,(R (R (R Z2887 u104 104) u116 116) u118 118),Z257,Z257⟩,⟨(R Z905 u17 17),Z3610,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u25 Z1464 25),(R u41 Z2184 41)⟩,⟨⟨Z340,Z3168,Z340,Z340⟩,⟨(R Z1041 u116 116),Z3756,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1601,Z2375⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,⟨Z1177,Z3879,Z1177,Z1177⟩,Z1801,(R u52 (R u49 Z2523 49) 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2591 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z567,Z3351,Z567,Z567⟩,⟨Z1229,Z3911,Z1229,Z1229⟩,(R (R Z1869 u104 104) u116 116)⟩,⟨⟨Z179,Z2790,Z179,Z179⟩,⟨(R Z719 u80 80),Z3509,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1378 89),Z2015⟩,⟨⟨Z284,Z2999,Z284,Z284⟩,⟨Z942,Z3652,Z942,Z942⟩,Z1514,Z2264⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3225,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1083,Z3810,Z1083,Z1083⟩,(R Z1657 u80 80),Z2400⟩⟩,⟨⟨⟨Z87,(R u60 (R u52 Z2642 52) 60),Z87,Z87⟩,⟨Z607,Z3394,Z607,Z607⟩,Z1245,Z1900⟩,⟨⟨(R u1 Z195 1),Z2810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z747 u16 16),Z3538,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u60 Z1407 60),(R u41 Z2086 41)⟩,⟨⟨Z300,(R u60 (R u52 Z3054 52) 60),Z300,Z300⟩,⟨(R Z983 u81 81),Z3682,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1561,Z2329⟩,⟨⟨Z474,Z3245,Z474,Z474⟩,⟨(R Z1119 u24 24),Z3848,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1752,(R Z2429 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2698 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z641 u9 9),Z3434,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u25 Z1289 25),Z1943⟩,⟨⟨(R u65 Z232 65),Z2832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z774 u80 80),Z3575,(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1443 u124 124),(R u105 Z2147 105)⟩,⟨⟨Z320,Z3135,Z320,Z320⟩,⟨Z1020,Z3716,Z1020,Z1020⟩,Z1585,Z2349⟩,⟨⟨Z504,Z3305,Z504,Z504⟩,⟨Z1162,Z3867,Z1162,Z1162⟩,Z1782,(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨⟨Z154,Z2744,Z154,Z154⟩,⟨Z681,Z3462,Z681,Z681⟩,(R Z1340 u94 94),Z1977⟩,⟨⟨Z261,(R (R (R Z2892 u104 104) u116 116) u118 118),Z261,Z261⟩,⟨Z920,Z3615,Z920,Z920⟩,(R u89 Z1484 89),(R u105 Z2197 105)⟩,⟨⟨Z344,Z3178,Z344,Z344⟩,⟨Z1046,Z3761,Z1046,Z1046⟩,Z1605,(R Z2379 u109 109)⟩,⟨⟨(R Z533 u9 9),Z3325,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1185,Z3883,Z1185,Z1185⟩,(R Z1815 u97 97),(R u49 Z2527 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2557 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z544,Z3331,Z544,Z544⟩,⟨Z1190,Z3896,Z1190,Z1190⟩,(R u52 Z1828 52)⟩,⟨⟨Z160,Z2749,Z160,Z160⟩,⟨(R Z692 u16 16),Z3488,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1352 25),Z1993⟩,⟨⟨Z266,(R u60 Z2960 60),Z266,Z266⟩,⟨Z925,Z3620,Z925,Z925⟩,(R u89 Z1492 89),(R u105 Z2208 105)⟩,⟨⟨Z349,(R Z3184 u64 64),Z349,Z349⟩,⟨(R Z1063 u17 17),Z3767,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R (R Z1629 u16 16) u64 64),Z2386⟩⟩,⟨⟨⟨Z61,(R u113 Z2617 113),Z61,Z61⟩,⟨(R (R Z588 u16 16) u44 44),Z3368,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1234,Z1875⟩,⟨⟨Z184,Z2795,Z184,Z184⟩,⟨Z735,Z3521,Z735,Z735⟩,(R u89 Z1383 89),Z2020⟩,⟨⟨Z289,Z3016,Z289,Z289⟩,⟨Z956,Z3665,Z956,Z956⟩,Z1519,(R u41 Z2277 41)⟩,⟨⟨(R Z400 u80 80),Z3230,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1101,Z3823,Z1101,Z1101⟩,Z1725,Z2408⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u52 Z2647 52),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z617 u80 80),Z3413,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1250,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨(R u1 Z206 1),Z2818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z762,Z3553,Z762,Z762⟩,(R u60 Z1412 60),Z2117⟩,⟨⟨Z306,Z3105,Z306,Z306⟩,⟨Z991,Z3697,Z991,Z991⟩,Z1569,Z2338⟩,⟨⟨Z479,Z3260,Z479,Z479⟩,⟨Z1127,Z3856,Z1127,Z1127⟩,Z1757,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2719 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z652,Z3445,Z652,Z652⟩,(R u25 Z1295 25),Z1949⟩,⟨⟨Z244,Z2837,Z244,Z244⟩,⟨Z895,Z3594,Z895,Z895⟩,(R u25 Z1448 25),(R u105 Z2152 105)⟩,⟨⟨Z330,(R (R Z3157 u109 109) u121 121),Z330,Z330⟩,⟨Z1029,Z3735,Z1029,Z1029⟩,Z1593,Z2368⟩,⟨⟨(R Z510 u73 73),(R Z3313 u124 124),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1168,Z3872,Z1168,Z1168⟩,(R Z1789 u33 33),(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u52 (R u49 Z2576 49) 52),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z555,Z3335,Z555,Z555⟩,⟨Z1195,Z3902,Z1195,Z1195⟩,Z1848⟩,⟨⟨Z172,Z2753,Z172,Z172⟩,⟨Z696,Z3496,Z696,Z696⟩,(R u25 Z1356 25),(R Z1998 u40 40)⟩,⟨⟨Z272,Z2990,Z272,Z272⟩,⟨(R Z930 u81 81),Z3639,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1504,(R u105 Z2212 105)⟩,⟨⟨Z353,(R (R Z3208 u94 94) u118 118),Z353,Z353⟩,⟨Z1070,Z3774,Z1070,Z1070⟩,Z1639,Z2390⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u52 Z2635 52),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z594,Z3380,Z594,Z594⟩,Z1238,Z1885⟩,⟨⟨Z188,Z2802,Z188,Z188⟩,⟨Z739,Z3527,Z739,Z739⟩,Z1400,(R Z2024 u104 104)⟩,⟨⟨Z293,Z3043,Z293,Z293⟩,⟨Z968,Z3671,Z968,Z968⟩,Z1553,(R u41 Z2287 41)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z3234 u64 64),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1105,Z3828,Z1105,Z1105⟩,(R Z1733 u33 33),Z2416⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2682 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z622,Z3424,Z622,Z622⟩,(R u25 Z1261 25),Z1930⟩,⟨⟨(R u1 Z213 1),Z2822,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z766,Z3560,Z766,Z766⟩,Z1426,(R u41 Z2125 41)⟩,⟨⟨Z310,Z3119,Z310,Z310⟩,⟨(R u52 Z999 52),Z3704,(R u52 Z999 52),(R u52 Z999 52)⟩,Z1573,Z2342⟩,⟨⟨Z496,Z3292,Z496,Z496⟩,⟨(R Z1144 u118 118),Z3860,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z1763 u97 97),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨⟨Z146,(R u113 Z2726 113),Z146,Z146⟩,⟨(R (R Z670 u73 73) u109 109),Z3451,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1314,Z1959⟩,⟨⟨Z251,(R u52 Z2841 52),Z251,Z251⟩,⟨Z901,Z3601,Z901,Z901⟩,(R u25 Z1458 25),(R u41 Z2181 41)⟩,⟨⟨Z334,Z3165,Z334,Z334⟩,⟨(R Z1038 u116 116),Z3752,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1597,Z2372⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨(R Z1172 u24 24),Z3876,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1798,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2587 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z562 u73 73),Z3343,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1199,Z3908,Z1199,Z1199⟩,(R Z1866 u104 104)⟩,⟨⟨Z176,Z2759,Z176,Z176⟩,⟨Z706,Z3503,Z706,Z706⟩,(R u89 Z1369 89),(R Z2002 u40 40)⟩,⟨⟨Z281,(R (R Z2994 u121 121) u124 124),Z281,Z281⟩,⟨(R Z934 u81 81),Z3647,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1511,Z2258⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3222,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1077,Z3803,Z1077,Z1077⟩,(R Z1654 u94 94),Z2397⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 (R u52 Z2639 52) 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z601,Z3390,Z601,Z601⟩,Z1242,(R Z1894 u33 33)⟩,⟨⟨Z192,Z2806,Z192,Z192⟩,⟨Z744,Z3533,Z744,Z744⟩,(R u60 Z1404 60),(R Z2028 u104 104)⟩,⟨⟨Z297,(R (R Z3047 u121 121) u124 124),Z297,Z297⟩,⟨Z972,Z3677,Z972,Z972⟩,Z1558,(R u41 Z2294 41)⟩,⟨⟨Z471,Z3239,Z471,Z471⟩,⟨(R Z1116 u24 24),Z3832,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1749,Z2426⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2692 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z633,Z3430,Z633,Z633⟩,(R u89 Z1277 89),Z1934⟩,⟨⟨(R u65 Z226 65),Z2829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z771 u80 80),Z3569,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1434,(R u105 Z2144 105)⟩,⟨⟨Z317,(R Z3130 u57 57),Z317,Z317⟩,⟨Z1016,Z3712,Z1016,Z1016⟩,Z1582,Z2346⟩,⟨⟨Z501,Z3299,Z501,Z501⟩,⟨Z1148,Z3864,Z1148,Z1148⟩,Z1772,Z2473⟩⟩,⟨⟨⟨Z150,Z2738,Z150,Z150⟩,⟨Z678,Z3456,Z678,Z678⟩,(R u89 Z1322 89),(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z258,(R (R (R Z2889 u104 104) u116 116) u118 118),Z258,Z258⟩,⟨(R Z906 u17 17),Z3611,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1465 25),(R u41 Z2185 41)⟩,⟨⟨Z341,Z3175,Z341,Z341⟩,⟨Z1042,Z3758,Z1042,Z1042⟩,Z1602,(R Z2376 u109 109)⟩,⟨⟨Z529,Z3322,Z529,Z529⟩,⟨Z1179,Z3880,Z1179,Z1179⟩,Z1808,(R u52 (R u49 Z2524 49) 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2612 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z568,Z3352,Z568,Z568⟩,⟨Z1230,Z3915,Z1230,Z1230⟩,(R (R Z1870 u104 104) u116 116)⟩,⟨⟨Z180,Z2791,Z180,Z180⟩,⟨(R (R Z720 u80 80) u94 94),Z3510,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u89 Z1379 89),Z2016⟩,⟨⟨Z285,(R u60 Z3004 60),Z285,Z285⟩,⟨Z943,Z3653,Z943,Z943⟩,Z1515,Z2267⟩,⟨⟨Z380,Z3226,Z380,Z380⟩,⟨Z1084,Z3813,Z1084,Z1084⟩,(R (R Z1658 u80 80) u94 94),Z2401⟩⟩,⟨⟨⟨Z88,(R u60 (R u52 Z2643 52) 60),Z88,Z88⟩,⟨(R Z612 u80 80),Z3395,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1246,Z1901⟩,⟨⟨(R u1 Z199 1),Z2813,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z748 u16 16),Z3539,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1408,(R u41 Z2090 41)⟩,⟨⟨Z302,(R u60 Z3056 60),Z302,Z302⟩,⟨(R Z984 u81 81),Z3683,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1562,Z2331⟩,⟨⟨Z475,Z3247,Z475,Z475⟩,⟨Z1120,Z3849,Z1120,Z1120⟩,Z1753,(R Z2430 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2699 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z643 u9 9),Z3436,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1290 25),(R Z1945 u40 40)⟩,⟨⟨(R u65 Z233 65),Z2833,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z775 u80 80),Z3577,(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z1444 u124 124),(R u105 Z2148 105)⟩,⟨⟨Z323,Z3146,Z323,Z323⟩,⟨Z1021,Z3719,Z1021,Z1021⟩,Z1586,Z2351⟩,⟨⟨Z505,Z3306,Z505,Z505⟩,⟨Z1163,Z3868,Z1163,Z1163⟩,Z1783,(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨⟨Z155,Z2745,Z155,Z155⟩,⟨Z688,Z3463,Z688,Z688⟩,Z1341,Z1988⟩,⟨⟨Z262,Z2946,Z262,Z262⟩,⟨Z921,Z3616,Z921,Z921⟩,(R u89 Z1485 89),(R u105 Z2198 105)⟩,⟨⟨Z345,(R Z3179 u64 64),Z345,Z345⟩,⟨Z1051,Z3762,Z1051,Z1051⟩,Z1606,(R Z2380 u109 109)⟩,⟨⟨(R Z534 u9 9),Z3326,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1186,Z3884,Z1186,Z1186⟩,(R Z1817 u97 97),(R u49 Z2530 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2558 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z545,Z3332,Z545,Z545⟩,⟨Z1191,Z3897,Z1191,Z1191⟩,(R u52 Z1834 52)⟩,⟨⟨Z161,Z2750,Z161,Z161⟩,⟨(R Z693 u16 16),Z3491,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1353 25),Z1995⟩,⟨⟨Z267,Z2963,Z267,Z267⟩,⟨Z926,Z3632,Z926,Z926⟩,(R Z1497 u94 94),(R u105 Z2209 105)⟩,⟨⟨Z350,Z3196,Z350,Z350⟩,⟨(R Z1065 u17 17),Z3769,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2387⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2626 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z3370,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1235,Z1879⟩,⟨⟨Z185,Z2796,Z185,Z185⟩,⟨Z736,Z3522,Z736,Z736⟩,Z1392,Z2021⟩,⟨⟨Z290,Z3018,Z290,Z290⟩,⟨(R Z960 u17 17),Z3666,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1520,(R u41 Z2281 41)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3231,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1102,Z3824,Z1102,Z1102⟩,Z1729,Z2413⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 (R u52 Z2648 52) 60),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z618,Z3417,Z618,Z618⟩,Z1251,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨(R u1 Z207 1),Z2819,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z763,Z3555,Z763,Z763⟩,(R u60 Z1413 60),(R u41 Z2122 41)⟩,⟨⟨Z307,Z3107,Z307,Z307⟩,⟨Z992,Z3699,Z992,Z992⟩,Z1570,Z2339⟩,⟨⟨(R Z480 u9 9),Z3261,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1133,Z3857,Z1133,Z1133⟩,(R Z1760 u97 97),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2720 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z658,Z3446,Z658,Z658⟩,(R u25 Z1296 25),(R Z1950 u40 40)⟩,⟨⟨Z247,Z2838,Z247,Z247⟩,⟨Z896,Z3595,Z896,Z896⟩,(R u25 Z1452 25),(R u105 Z2153 105)⟩,⟨⟨Z331,Z3158,Z331,Z331⟩,⟨Z1032,Z3739,Z1032,Z1032⟩,Z1594,Z2369⟩,⟨⟨Z512,(R Z3315 u124 124),Z512,Z512⟩,⟨(R Z1169 u24 24),Z3873,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1791 u33 33),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u52 (R u49 Z2577 49) 52),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z556,Z3337,Z556,Z556⟩,⟨Z1196,Z3903,Z1196,Z1196⟩,Z1853⟩,⟨⟨Z173,Z2754,Z173,Z173⟩,⟨(R Z697 u16 16),Z3498,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u25 Z1357 25),(R Z1999 u40 40)⟩,⟨⟨Z275,Z2991,Z275,Z275⟩,⟨(R Z931 u81 81),Z3641,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1508,Z2221⟩,⟨⟨Z354,(R (R Z3209 u94 94) u118 118),Z354,Z354⟩,⟨Z1071,Z3793,Z1071,Z1071⟩,Z1641,Z2391⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 (R u52 Z2636 52) 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z595,Z3384,Z595,Z595⟩,Z1239,Z1886⟩,⟨⟨Z189,Z2803,Z189,Z189⟩,⟨Z741,Z3528,Z741,Z741⟩,(R u60 Z1401 60),(R Z2025 u104 104)⟩,⟨⟨Z294,Z3044,Z294,Z294⟩,⟨Z969,Z3672,Z969,Z969⟩,Z1555,(R u41 Z2288 41)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z3235 u64 64),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1112,Z3829,Z1112,Z1112⟩,(R Z1735 u33 33),Z2417⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2686 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z627,Z3425,Z627,Z627⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1931⟩,⟨⟨Z218,Z2823,Z218,Z218⟩,⟨Z767,Z3561,Z767,Z767⟩,Z1428,(R u41 Z2126 41)⟩,⟨⟨Z314,Z3121,Z314,Z314⟩,⟨(R u52 Z1004 52),Z3706,(R u52 Z1004 52),(R u52 Z1004 52)⟩,Z1574,Z2343⟩,⟨⟨Z497,Z3293,Z497,Z497⟩,⟨(R (R Z1145 u94 94) u118 118),Z3861,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1765,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨⟨Z147,(R Z2731 u118 118),Z147,Z147⟩,⟨Z671,Z3452,Z671,Z671⟩,(R u89 Z1316 89),Z1968⟩,⟨⟨Z255,(R (R (R Z2864 u24 24) u40 40) u64 64),Z255,Z255⟩,⟨Z902,Z3603,Z902,Z902⟩,(R u25 Z1459 25),(R u41 Z2182 41)⟩,⟨⟨Z335,Z3166,Z335,Z335⟩,⟨(R Z1039 u116 116),Z3753,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1598,Z2373⟩,⟨⟨Z520,Z3319,Z520,Z520⟩,⟨(R Z1173 u24 24),Z3877,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1799,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2588 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z564 u73 73),Z3345,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1200,Z3909,Z1200,Z1200⟩,(R (R Z1867 u104 104) u116 116)⟩,⟨⟨Z177,Z2787,Z177,Z177⟩,⟨Z715,Z3505,Z715,Z715⟩,(R u89 Z1370 89),Z2003⟩,⟨⟨Z282,(R (R Z2995 u121 121) u124 124),Z282,Z282⟩,⟨Z936,Z3649,Z936,Z936⟩,Z1512,Z2260⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3223,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1078,Z3806,Z1078,Z1078⟩,(R (R Z1655 u80 80) u94 94),Z2398⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u52 Z2640 52),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z605,Z3392,Z605,Z605⟩,Z1243,(R Z1896 u33 33)⟩,⟨⟨Z193,Z2807,Z193,Z193⟩,⟨(R Z745 u16 16),Z3534,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1405,Z2029⟩,⟨⟨Z298,(R (R Z3048 u121 121) u124 124),Z298,Z298⟩,⟨Z980,Z3679,Z980,Z980⟩,Z1559,(R u41 Z2295 41)⟩,⟨⟨Z472,Z3240,Z472,Z472⟩,⟨(R Z1117 u24 24),Z3842,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1750,Z2427⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2693 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z634,Z3432,Z634,Z634⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1941⟩,⟨⟨(R u65 Z227 65),Z2830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z772 u80 80),Z3570,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1437,(R u105 Z2145 105)⟩,⟨⟨Z318,(R Z3131 u57 57),Z318,Z318⟩,⟨Z1017,Z3713,Z1017,Z1017⟩,Z1583,Z2347⟩,⟨⟨Z502,Z3300,Z502,Z502⟩,⟨Z1159,Z3865,Z1159,Z1159⟩,Z1774,(R Z2482 u104 104)⟩⟩,⟨⟨⟨Z152,Z2742,Z152,Z152⟩,⟨Z679,Z3458,Z679,Z679⟩,(R u89 Z1323 89),(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z259,(R (R Z2890 u104 104) u118 118),Z259,Z259⟩,⟨(R Z907 u17 17),Z3613,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1466 25),(R u41 Z2186 41)⟩,⟨⟨Z342,Z3176,Z342,Z342⟩,⟨Z1044,Z3759,Z1044,Z1044⟩,Z1603,(R Z2377 u109 109)⟩,⟨⟨Z530,Z3323,Z530,Z530⟩,⟨Z1180,Z3881,Z1180,Z1180⟩,Z1809,(R u52 (R u49 Z2525 49) 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u113 Z2613 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z579,Z3355,Z579,Z579⟩,⟨Z1231,Z3916,Z1231,Z1231⟩,Z1871⟩,⟨⟨Z181,Z2792,Z181,Z181⟩,⟨(R (R Z721 u80 80) u94 94),Z3512,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u89 Z1380 89),Z2017⟩,⟨⟨Z286,(R u60 Z3005 60),Z286,Z286⟩,⟨Z953,Z3654,Z953,Z953⟩,Z1516,(R Z2270 u124 124)⟩,⟨⟨Z382,Z3227,Z382,Z382⟩,⟨(R Z1093 u81 81),Z3820,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1712,Z2402⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u52 Z2644 52),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z613 u80 80),Z3397,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1247,Z1907⟩,⟨⟨(R u1 Z200 1),Z2815,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z749 u16 16),Z3540,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u60 Z1409 60),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z303,(R u60 (R u52 Z3061 52) 60),Z303,Z303⟩,⟨(R Z986 u81 81),Z3684,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1563,Z2332⟩,⟨⟨Z476,Z3257,Z476,Z476⟩,⟨(R Z1121 u24 24),Z3852,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1754,(R Z2431 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2700 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z644 u9 9),Z3437,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1291 25),(R Z1946 u40 40)⟩,⟨⟨(R u65 Z237 65),Z2834,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z776,Z3578,Z776,Z776⟩,(R Z1445 u124 124),(R u105 Z2149 105)⟩,⟨⟨Z326,(R (R Z3152 u109 109) u121 121),Z326,Z326⟩,⟨Z1023,Z3722,Z1023,Z1023⟩,Z1587,Z2352⟩,⟨⟨(R Z507 u73 73),Z3310,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1164,Z3869,Z1164,Z1164⟩,Z1784,(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨⟨Z156,Z2746,Z156,Z156⟩,⟨Z689,Z3464,Z689,Z689⟩,(R u25 Z1342 25),Z1990⟩,⟨⟨Z263,(R u60 Z2957 60),Z263,Z263⟩,⟨Z922,Z3617,Z922,Z922⟩,(R u89 Z1486 89),(R u105 Z2199 105)⟩,⟨⟨Z346,(R Z3180 u64 64),Z346,Z346⟩,⟨Z1052,Z3763,Z1052,Z1052⟩,Z1607,Z2382⟩,⟨⟨(R Z536 u9 9),Z3327,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1187,Z3885,Z1187,Z1187⟩,Z1818,(R u49 Z2531 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z2574 u116 116) u118 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z547,Z3333,Z547,Z547⟩,⟨Z1192,Z3898,Z1192,Z1192⟩,(R (R Z1840 u40 40) u44 44)⟩,⟨⟨Z164,Z2751,Z164,Z164⟩,⟨(R Z694 u16 16),Z3493,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1354 25),Z1996⟩,⟨⟨Z268,(R Z2971 u57 57),Z268,Z268⟩,⟨Z927,Z3635,Z927,Z927⟩,Z1502,(R u105 Z2210 105)⟩,⟨⟨Z351,(R (R Z3206 u94 94) u118 118),Z351,Z351⟩,⟨(R Z1067 u17 17),Z3771,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2388⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 (R u52 Z2633 52) 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z591 u16 16) u44 44),Z3372,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1236,Z1880⟩,⟨⟨Z186,Z2797,Z186,Z186⟩,⟨Z737,Z3524,Z737,Z737⟩,Z1394,Z2022⟩,⟨⟨Z291,(R Z3025 u57 57),Z291,Z291⟩,⟨(R Z962 u17 17),Z3668,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1524,(R u41 Z2282 41)⟩,⟨⟨(R Z402 u104 104),(R Z3232 u64 64),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1103,Z3826,Z1103,Z1103⟩,Z1730,Z2414⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u52 Z2651 52),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z620,Z3418,Z620,Z620⟩,(R u25 Z1256 25),Z1924⟩,⟨⟨(R u1 Z211 1),Z2820,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z764,Z3557,Z764,Z764⟩,(R u60 Z1414 60),(R u41 Z2123 41)⟩,⟨⟨Z308,Z3108,Z308,Z308⟩,⟨(R u52 Z993 52),Z3701,(R u52 Z993 52),(R u52 Z993 52)⟩,Z1571,Z2340⟩,⟨⟨(R Z483 u9 9),Z3262,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1142 u94 94),Z3858,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z1761 u97 97),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨⟨Z139,(R u113 Z2724 113),Z139,Z139⟩,⟨(R (R Z666 u73 73) u109 109),Z3447,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1297 25),Z1955⟩,⟨⟨Z249,Z2839,Z249,Z249⟩,⟨Z897,Z3596,Z897,Z897⟩,(R u25 Z1453 25),Z2169⟩,⟨⟨Z332,Z3163,Z332,Z332⟩,⟨Z1036,Z3745,Z1036,Z1036⟩,Z1595,Z2370⟩,⟨⟨Z517,(R Z3316 u124 124),Z517,Z517⟩,⟨(R Z1170 u24 24),Z3874,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1796,(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u52 (R u49 Z2578 49) 52),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z557,Z3339,Z557,Z557⟩,⟨Z1197,Z3904,Z1197,Z1197⟩,Z1859⟩,⟨⟨Z174,Z2755,Z174,Z174⟩,⟨Z702,Z3500,Z702,Z702⟩,Z1366,(R Z2000 u40 40)⟩,⟨⟨Z276,Z2992,Z276,Z276⟩,⟨(R Z932 u81 81),Z3644,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1509,Z2254⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z3210 u94 94) u118 118),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1072,Z3799,Z1072,Z1072⟩,Z1650,Z2392⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 (R u52 Z2637 52) 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z599,Z3385,Z599,Z599⟩,Z1240,Z1887⟩,⟨⟨Z190,Z2804,Z190,Z190⟩,⟨Z742,Z3530,Z742,Z742⟩,Z1402,(R Z2026 u104 104)⟩,⟨⟨Z295,Z3045,Z295,Z295⟩,⟨Z970,Z3674,Z970,Z970⟩,Z1556,(R u41 Z2289 41)⟩,⟨⟨Z459,(R Z3236 u64 64),Z459,Z459⟩,⟨Z1114,Z3830,Z1114,Z1114⟩,(R Z1736 u33 33),Z2418⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2687 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z628,Z3427,Z628,Z628⟩,(R u89 Z1272 89),Z1932⟩,⟨⟨(R u65 Z221 65),Z2827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z768,Z3564,Z768,Z768⟩,Z1431,(R u41 Z2127 41)⟩,⟨⟨Z315,(R Z3126 u57 57),Z315,Z315⟩,⟨(R u52 Z1005 52),Z3708,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z1579,Z2344⟩,⟨⟨Z498,Z3294,Z498,Z498⟩,⟨(R (R Z1146 u94 94) u118 118),Z3862,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1770,Z2464⟩⟩,⟨⟨⟨Z148,Z2736,Z148,Z148⟩,⟨Z676,Z3454,Z676,Z676⟩,(R u89 Z1317 89),(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z256,Z2875,Z256,Z256⟩,⟨Z903,Z3608,Z903,Z903⟩,(R u25 Z1460 25),(R u41 Z2183 41)⟩,⟨⟨Z336,Z3167,Z336,Z336⟩,⟨(R Z1040 u116 116),Z3755,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1599,Z2374⟩,⟨⟨Z521,Z3320,Z521,Z521⟩,⟨Z1174,Z3878,Z1174,Z1174⟩,Z1800,Z2522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2590 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z565,Z3347,Z565,Z565⟩,⟨Z1228,Z3910,Z1228,Z1228⟩,(R Z1868 u116 116)⟩,⟨⟨Z178,Z2789,Z178,Z178⟩,⟨(R (R Z718 u80 80) u94 94),Z3506,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u89 Z1371 89),Z2014⟩,⟨⟨Z283,(R (R Z2996 u121 121) u124 124),Z283,Z283⟩,⟨Z941,Z3651,Z941,Z941⟩,Z1513,Z2262⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3224,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1082,Z3808,Z1082,Z1082⟩,(R (R Z1656 u80 80) u94 94),Z2399⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u52 Z2641 52),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z606,Z3393,Z606,Z606⟩,Z1244,(R Z1897 u33 33)⟩,⟨⟨Z194,Z2808,Z194,Z194⟩,⟨(R Z746 u16 16),Z3536,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1406,(R u41 Z2085 41)⟩,⟨⟨Z299,(R (R Z3049 u121 121) u124 124),Z299,Z299⟩,⟨Z981,Z3680,Z981,Z981⟩,Z1560,Z2300⟩,⟨⟨Z473,Z3241,Z473,Z473⟩,⟨(R Z1118 u24 24),Z3847,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1751,Z2428⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2694 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z640 u9 9),Z3433,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1288,Z1942⟩,⟨⟨(R u65 Z231 65),Z2831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z773 u80 80),Z3572,(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1442 u124 124),(R u105 Z2146 105)⟩,⟨⟨Z319,Z3133,Z319,Z319⟩,⟨Z1018,Z3715,Z1018,Z1018⟩,Z1584,Z2348⟩,⟨⟨Z503,Z3304,Z503,Z503⟩,⟨Z1160,Z3866,Z1160,Z1160⟩,Z1775,(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨⟨Z153,Z2743,Z153,Z153⟩,⟨Z680,Z3460,Z680,Z680⟩,(R u89 Z1324 89),(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z260,(R (R Z2891 u104 104) u116 116),Z260,Z260⟩,⟨(R Z908 u17 17),Z3614,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1471,(R Z2195 u44 44)⟩,⟨⟨Z343,Z3177,Z343,Z343⟩,⟨Z1045,Z3760,Z1045,Z1045⟩,Z1604,(R Z2378 u109 109)⟩,⟨⟨Z531,Z3324,Z531,Z531⟩,⟨Z1182,Z3882,Z1182,Z1182⟩,Z1810,(R u52 (R u49 Z2526 49) 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u113 Z2614 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z586 u16 16),Z3357,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1232,Z1873⟩,⟨⟨Z182,Z2793,Z182,Z182⟩,⟨(R (R Z723 u80 80) u94 94),Z3514,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u89 Z1381 89),Z2018⟩,⟨⟨Z287,(R u60 Z3006 60),Z287,Z287⟩,⟨Z954,Z3656,Z954,Z954⟩,Z1517,(R Z2272 u124 124)⟩,⟨⟨Z385,Z3228,Z385,Z385⟩,⟨(R Z1094 u81 81),Z3821,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1723,Z2403⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u60 (R u52 Z2645 52) 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z614 u80 80),Z3399,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1248,Z1913⟩,⟨⟨(R u1 Z201 1),Z2816,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z750,Z3542,Z750,Z750⟩,(R u60 Z1410 60),(R u105 Z2101 105)⟩,⟨⟨Z304,(R u60 (R u52 Z3067 52) 60),Z304,Z304⟩,⟨(R Z988 u81 81),Z3686,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1567,Z2333⟩,⟨⟨Z477,Z3258,Z477,Z477⟩,⟨Z1122,Z3854,Z1122,Z1122⟩,Z1755,(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2705,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z646,Z3439,Z646,Z646⟩,(R u25 Z1293 25),(R Z1947 u40 40)⟩,⟨⟨(R u65 Z238 65),Z2835,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z883,Z3579,Z883,Z883⟩,(R Z1446 u124 124),(R u105 Z2150 105)⟩,⟨⟨Z328,(R (R Z3154 u109 109) u121 121),Z328,Z328⟩,⟨Z1026,Z3724,Z1026,Z1026⟩,Z1588,Z2366⟩,⟨⟨(R Z508 u73 73),(R Z3311 u124 124),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1165,Z3870,Z1165,Z1165⟩,(R Z1786 u33 33),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z158,Z2747,Z158,Z158⟩,⟨Z690,Z3465,Z690,Z690⟩,(R u25 Z1343 25),Z1991⟩,⟨⟨Z264,(R u60 Z2958 60),Z264,Z264⟩,⟨Z923,Z3618,Z923,Z923⟩,(R u89 Z1490 89),(R u105 Z2200 105)⟩,⟨⟨Z347,(R Z3181 u64 64),Z347,Z347⟩,⟨Z1056,Z3764,Z1056,Z1056⟩,(R (R Z1627 u16 16) u24 24),Z2384⟩,⟨⟨(R Z538 u9 9),Z3328,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1188,Z3886,Z1188,Z1188⟩,(R u52 Z1821 52),(R u49 Z2532 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
