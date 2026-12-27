import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826438094895) (lf 57349) (lf 57349)) (node (lf 32437673631771) (lf 3391789) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 123709085556881)) (node (node (lf 40134926016521) (lf 7986913369) (lf 40134926016521) (lf 40134926016521)) (node (lf 15101075613) (lf 3490125) (lf 15101075613) (lf 15101075613)) (lf 96114251522628260181950494) (lf 6510288969)) (node (node (lf 81000833945388945089052676) (lf 141304358985967) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736881380184383498) (lf 3506545) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 12027736550504451858438) (lf 52232641437727)) (node (node (lf 1140973581) (lf 3178761) (lf 1140973581) (lf 1140973581)) (lf 11215908652483279650832) (lf 59928551661581) (lf 1108016365720617126))) (node (node (node (lf 2483200005) (lf 140203773452495) (lf 2483200005) (lf 2483200005)) (node (lf 15944730714125) (lf 3424565) (lf 15944730714125) (lf 15944730714125)) (lf 8254906427) (lf 1744981)) (node (node (lf 110511187435657) (lf 69827377979451) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348927599370608644) (lf 3490133) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1581121) (lf 6376087579)) (node (node (lf 112710479093893) (lf 70927023743041) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403915789) (lf 3449251) (lf 59926403915789) (lf 59926403915789)) (lf 48933166948361) (lf 12987084341976450695256)) (node (node (lf 46730922074117) (lf 3178773) (lf 46730922074117) (lf 46730922074117)) (lf 4094074917) (lf 990904631520952460) (lf 7315742795))) (node (node (node (lf 1543577607) (lf 17181843694) (lf 1543577607) (lf 1543577607)) (node (lf 1302559) (lf 3326271) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 14295802005)) (node (node (lf 5033385995) (lf 68727732019261) (lf 5033385995) (lf 5033385995)) (node (lf 10847144912192706764806) (lf 3440993) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 55530236715013) (lf 53332555702301)) (node (node (lf 25840603766799) (lf 141304358904001) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 3473789) (lf 131403384971431) (lf 131403384971431)) (lf 7969930299079227113608) (lf 876645)) (node (node (lf 30238247673863) (lf 3162395) (lf 30238247673863) (lf 30238247673863)) (lf 3825655831) (lf 12322920488879339913230) (lf 68726792478797))) (node (node (node (lf 7305658333200028598407) (lf 134705476960436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8191210140077751713934) (lf 3227975) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823350956091) (lf 14967038151)) (node (node (lf 24740152582155) (lf 2089087) (lf 24740152582155) (lf 24740152582155)) (node (lf 3825541129) (lf 3539303) (lf 3825541129) (lf 3825541129)) (lf 125907840311429) (lf 1135030266232471708)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362461225) (lf 1425454) (lf 4362461225) (lf 4362461225)) (lf 12175328519691929477130) (lf 16443547845)) (node (node (lf 13745439023113) (lf 3522847) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651826838) (lf 8781650092566125265038) (lf 1957999)))) (node (node (node (node (lf 1106053) (lf 140203907735787) (lf 1106053) (lf 1106053)) (node (lf 50029859659787) (lf 3211569) (lf 50029859659787) (lf 50029859659787)) (lf 101716973658265) (lf 132505178546321)) (node (node (lf 92918464454791) (lf 7852597337) (lf 92918464454791) (lf 92918464454791)) (node (lf 15101075601) (lf 3457359) (lf 15101075601) (lf 15101075601)) (lf 106115691372719) (lf 123709622509769)) (node (node (lf 95117487743115) (lf 9445881521099734106334) (lf 95117487743115) (lf 95117487743115)) (node (lf 129204361732267) (lf 3309941) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986823) (lf 123710025162959)) (node (node (lf 9731956877) (lf 3178765) (lf 9731956877) (lf 9731956877)) (lf 11216124835160998084624) (lf 12249124496039062568972) (lf 7584161893))) (node (node (node (lf 10000343173) (lf 9372026984762366017742) (lf 10000343173) (lf 10000343173)) (node (lf 51131384569883) (lf 3424567) (lf 51131384569883) (lf 51131384569883)) (lf 12819325099) (lf 7852499029)) (node (node (lf 7379382255801213173892) (lf 13946297033705294348346) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517145063557) (lf 3424599) (lf 99517145063557) (lf 99517145063557)) (lf 11806492703664705601592) (lf 104576584825608357357895706)) (node (node (lf 7526974222789667537028) (lf 8658067521) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611226276) (lf 3162491) (lf 11611226276) (lf 11611226276)) (lf 12101460469257547055112) (lf 1585337444088922200)) (node (node (lf 10182836931263069331460) (lf 3326229) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7852171285) (lf 61028197556295) (lf 8255266891))) (node (node (node (lf 2617434119) (lf 17181843664) (lf 2617434119) (lf 2617434119)) (node (lf 34636696870927) (lf 3440961) (lf 34636696870927) (lf 34636696870927)) (lf 68723839311917) (lf 6376071255)) (node (node (lf 10403029131) (lf 68726792364093) (lf 10403029131) (lf 10403029131)) (node (lf 127005338443943) (lf 3539297) (lf 127005338443943) (lf 127005338443943)) (lf 11953868503918762827780) (lf 68725718556701)) (node (node (lf 43432789794827) (lf 141304224555201) (lf 43432789794827) (lf 43432789794827)) (node (lf 131404458746023) (lf 3383707) (lf 131404458746023) (lf 131404458746023)) (lf 972891882211803272) (lf 1925349)) (node (node (lf 47830836371463) (lf 3326235) (lf 47830836371463) (lf 47830836371463)) (lf 7986470967) (lf 131405532717255) (lf 62129722662989))) (node (node (node (lf 40133315338247) (lf 8523800631) (lf 40133315338247) (lf 40133315338247)) (node (lf 15100797085) (lf 3375433) (lf 15100797085) (lf 15100797085)) (lf 35738356146207) (lf 1777753)) (node (node (lf 42334217674763) (lf 69827243663423) (lf 42334217674763) (lf 42334217674763)) (node (lf 92919941079177) (lf 3506539) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276964839556) (lf 69825498701915)) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834159) (lf 1687630) (lf 7583834159) (lf 7583834159)) (lf 129206509461643) (lf 1892455)) (node (node (lf 31337759285257) (lf 3309861) (lf 31337759285257) (lf 31337759285257)) (lf 31339772715033) (lf 132505178595533) (lf 69826572574823)))) (node (node (node (node (lf 1089541) (lf 132507192058063) (lf 1089541) (lf 1089541)) (node (lf 10404369013426501148682) (lf 3326257) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 864792845495894168) (lf 8855446076609906966672)) (node (node (lf 110512261111943) (lf 13872528069060857757752) (lf 110512261111943) (lf 110512261111943)) (node (lf 1008911880251736208) (lf 3195219) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 140200686117039) (lf 123709622395033)) (node (node (lf 112711552835723) (lf 2105473) (lf 112711552835723) (lf 112711552835723)) (node (lf 129205167055019) (lf 3228023) (lf 129205167055019) (lf 129205167055019)) (lf 118211393151111) (lf 140202699579599)) (node (node (lf 14026940557) (lf 3244303) (lf 14026940557) (lf 14026940557)) (lf 168229171806260) (lf 112713566560397) (lf 57731139051561))) (node (node (node (lf 11074117765) (lf 9372022478413690945710) (lf 11074117765) (lf 11074117765)) (node (lf 10478164980977407000588) (lf 3391803) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16845856923) (lf 7852433429)) (node (node (lf 1138699) (lf 139105067163835) (lf 1138699) (lf 1138699)) (node (lf 125905692565637) (lf 3391835) (lf 125905692565637) (lf 125905692565637)) (lf 17248559289) (lf 53332555816989)) (node (node (lf 7527046286980976582788) (lf 8657969249) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 3244411) (lf 1433647) (lf 1433647)) (lf 12101532535098123517960) (lf 17248821471)) (node (node (lf 10182981059645553156100) (lf 3293463) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 16443187381) (lf 61028197556239) (lf 16040943819))) (node (node (node (lf 10134560903) (lf 8389566517) (lf 10134560903) (lf 10134560903)) (node (lf 52228882882575) (lf 3547567) (lf 52228882882575) (lf 52228882882575)) (lf 68723570810909) (lf 6376054807)) (node (node (lf 11476787339) (lf 114852675792889672121417788) (lf 11476787339) (lf 11476787339)) (node (lf 100617059360903) (lf 3260771) (lf 100617059360903) (lf 100617059360903)) (lf 117111747322053) (lf 139103322218701)) (node (node (lf 43433863667727) (lf 1157564759124213952) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071952929991475342) (lf 3506559) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 43435877294091) (lf 7315726437)) (node (node (lf 10256777044238889312262) (lf 3473693) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 93696104730989123407757334) (lf 131405532717199) (lf 62129722466349))) (node (node (node (lf 13745036271621) (lf 13798732086115580952630) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953313425) (lf 3539273) (lf 12953313425) (lf 12953313425)) (lf 69823216705583) (lf 48934106505241)) (node (node (lf 24740957921293) (lf 69826975096895) (lf 24740957921293) (lf 24740957921293)) (node (lf 828755251310133384) (lf 3244399) (lf 828755251310133384) (lf 828755251310133384)) (lf 43435608825863) (lf 53332690001951)) (node (node (lf 113810124955783) (lf 3424517) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583670313) (lf 2080894) (lf 7583670313) (lf 7583670313)) (lf 128656686538890) (lf 7449927751)) (node (node (lf 10330573011789929414664) (lf 3309863) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 31339638497305) (lf 114912858284177) (lf 69826572574767)))) (node (node (node (node (lf 4630585349) (lf 132507191861423) (lf 4630585349) (lf 4630585349)) (node (lf 102265185861787) (lf 3277107) (lf 102265185861787) (lf 102265185861787)) (lf 4094124075) (lf 745559)) (node (node (lf 92919001325701) (lf 13872528067960540692536) (lf 92919001325701) (lf 92919001325701)) (node (lf 10773132750418941878276) (lf 3342675) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 105015642808479) (lf 6241869899)) (node (node (lf 95118293082253) (lf 8658083953) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 3342711) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 1144037465621446814)) (node (node (lf 15944596496389) (lf 3440913) (lf 15944596496389) (lf 15944596496389)) (lf 12483739828) (lf 990906280989769924) (lf 7047028777))) (node (node (node (lf 13221798021) (lf 7584194665) (lf 13221798021) (lf 13221798021)) (node (lf 10478164998020038557708) (lf 3277117) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723839311931) (lf 16443449557)) (node (node (lf 5033271307) (lf 68727732084845) (lf 5033271307) (lf 5033271307)) (node (lf 1368103) (lf 3211615) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 43431850270731) (lf 141304359002353) (lf 43431850270731) (lf 43431850270731)) (node (lf 7449468943) (lf 3375485) (lf 7449468943) (lf 7449468943)) (lf 119311039013061) (lf 17248821465)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (lf 1098979476296204436) (lf 12322920488879339946054) (lf 1126030764498567338))) (node (node (node (lf 11208351879) (lf 13724936101521842143284) (lf 11208351879) (lf 11208351879)) (node (lf 10551960982613777399830) (lf 3260741) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 95509714816837451367415836) (lf 14967054551)) (node (node (lf 13624500363) (lf 1153060609606975708) (lf 13624500363) (lf 13624500363)) (node (lf 1035927981531652230) (lf 3424613) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 117111478853765) (lf 139103053717661)) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154485289) (lf 1277980) (lf 3154485289) (lf 3154485289)) (lf 50033081278475) (lf 7315693637)) (node (node (lf 963870386419859607) (lf 3408159) (lf 963870386419859607) (lf 963870386419859607)) (lf 16577405111) (lf 8781650092566125297862) (lf 68726792233005))) (node (node (node (lf 40133852209157) (lf 139654554501302) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953297049) (lf 3375437) (lf 12953297049) (lf 12953297049)) (lf 69823216672799) (lf 53332287332377)) (node (node (lf 42333143932933) (lf 115457138711704186634616894) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827026554891) (lf 3408241) (lf 58827026554891) (lf 58827026554891)) (lf 56630687948871) (lf 69825364451407)) (node (node (lf 7600842271574581174410) (lf 3514795) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 4362412049) (lf 51132458688525) (lf 16577847527)) (node (node (lf 14564139161) (lf 3244331) (lf 14564139161) (lf 14564139161)) (lf 4362543145) (lf 123709085556937) (lf 61030076637231))))) (node (node (node (node (node (lf 90117) (lf 110621361578709332567834670) (lf 90117) (lf 90117)) (node (lf 50029859676187) (lf 3359023) (lf 50029859676187) (lf 50029859676187)) (lf 101717107875993) (lf 132505178579089)) (node (node (lf 40134926082057) (lf 7986913337) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953264273) (lf 3539277) (lf 12953264273) (lf 12953264273)) (lf 106115691405487) (lf 53332287234073)) (node (node (lf 81000834017446539126980612) (lf 141304358953183) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736881380318601226) (lf 3539313) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 12027736550504854511622) (lf 69825364418591)) (node (node (lf 1140973577) (lf 3358987) (lf 1140973577) (lf 1140973577)) (lf 11216124835161132335144) (lf 59929625468941) (lf 7584161895))) (node (node (node (lf 4630683653) (lf 140203773452463) (lf 4630683653) (lf 4630683653)) (node (lf 33537051025429) (lf 3506485) (lf 33537051025429) (lf 33537051025429)) (lf 3959775259) (lf 5973385285)) (node (node (lf 110512261177481) (lf 68727731871803) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413531813) (lf 3539285) (lf 99517413531813) (lf 99517413531813)) (lf 4362592317) (lf 8255135819)) (node (node (lf 112711552835717) (lf 70927023611969) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238057828838834188) (lf 3473785) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 57729259970569) (lf 1585320401457348696)) (node (node (lf 46732801155093) (lf 3227925) (lf 46732801155093) (lf 46732801155093)) (lf 4094074901) (lf 990906280989720716) (lf 7315742763))) (node (node (node (lf 4764803079) (lf 16175186128) (lf 4764803079) (lf 4764803079)) (node (lf 17044242358287) (lf 3350935) (lf 17044242358287) (lf 17044242358287)) (lf 35738221977629) (lf 16443416725)) (node (node (lf 5033517067) (lf 68727731888189) (lf 5033517067) (lf 5033517067)) (node (lf 10847144912193109417990) (lf 3473761) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 55531042086981) (lf 68725987057693)) (node (node (lf 43432789811215) (lf 141304358772929) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105904783) (lf 3506557) (lf 105015105904783) (lf 105015105904783)) (lf 936859236700815496) (lf 876647)) (node (node (lf 47830433718279) (lf 3244315) (lf 47830433718279) (lf 47830433718279)) (lf 7986421815) (lf 114912858300615) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 2023543) (lf 1122313) (lf 1122313)) (node (lf 10671595673) (lf 3260743) (lf 10671595673) (lf 10671595673)) (lf 35738356211759) (lf 16577716439)) (node (node (lf 42332338626571) (lf 69827243729007) (lf 42332338626571) (lf 42332338626571)) (node (lf 7046766601) (lf 3178857) (lf 7046766601) (lf 7046766601)) (lf 954875284611965060) (lf 1135030266232406172)) (node (node (lf 96217938927759) (lf 3260675) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154452497) (lf 1572928) (lf 3154452497) (lf 3154452497)) (lf 12175328519692063694858) (lf 16443547813)) (node (node (lf 31337759301653) (lf 3178789) (lf 31337759301653) (lf 31337759301653)) (lf 1515577) (lf 8781650092016033906830) (lf 69826572574827)))) (node (node (node (node (lf 1138821) (lf 132507192090831) (lf 1138821) (lf 1138821)) (node (lf 50031738740763) (lf 3244337) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 132506252353681)) (node (node (lf 110510650499207) (lf 7852597305) (lf 110510650499207) (lf 110510650499207)) (node (lf 864778000343957648) (lf 3490127) (lf 864778000343957648) (lf 864778000343957648)) (lf 106115691372703) (lf 119311441666201)) (node (node (lf 112709673787531) (lf 9445881521099734106302) (lf 112709673787531) (lf 112709673787531)) (node (lf 102815948431499) (lf 3342709) (lf 102815948431499) (lf 102815948431499)) (lf 118210990497927) (lf 140202833862871)) (node (node (lf 9731956873) (lf 3244301) (lf 9731956873) (lf 9731956873)) (lf 450613) (lf 12249124504285601153036) (lf 62129454227529))) (node (node (node (lf 11074084997) (lf 9372026984762366017710) (lf 11074084997) (lf 11074084997)) (node (lf 33537050976269) (lf 3506487) (lf 33537050976269) (lf 33537050976269)) (lf 16845889723) (lf 6241820693)) (node (node (lf 7379454317793297612932) (lf 13946306040904549089338) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125906229469349) (lf 3490135) (lf 125906229469349) (lf 125906229469349)) (lf 12953575609) (lf 1810525)) (node (node (lf 7527046280383705464964) (lf 70926889525345) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119165653132) (lf 3187075) (lf 95119165653132) (lf 95119165653132)) (lf 12101532526851584983048) (lf 1585337444088905816)) (node (node (lf 10182981046451145187332) (lf 3162391) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 93091568025198314593222676) (lf 43435743043599) (lf 7181262891))) (node (node (node (lf 4764917767) (lf 2007157) (lf 4764917767) (lf 4764917767)) (node (lf 52228882915343) (lf 3473729) (lf 52228882915343) (lf 52228882915343)) (lf 68723839311901) (lf 5973401671)) (node (node (lf 11476770955) (lf 114852675792889672658419804) (lf 11476770955) (lf 11476770955)) (node (lf 100616656707719) (lf 3162467) (lf 100616656707719) (lf 100616656707719)) (lf 11953940561512800755716) (lf 68725718491165)) (node (node (lf 43433863536651) (lf 141303419248833) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403384938639) (lf 3408255) (lf 131403384938639) (lf 131403384938639)) (lf 1663051) (lf 1925351)) (node (node (lf 47832447049751) (lf 3375389) (lf 47832447049751) (lf 47832447049751)) (lf 3691307031) (lf 113813078204559) (lf 62129722662957))) (node (node (node (lf 22541666164743) (lf 7986798679) (lf 22541666164743) (lf 22541666164743)) (node (lf 10671562897) (lf 3408201) (lf 10671562897) (lf 10671562897)) (lf 69823350956079) (lf 53332287348809)) (node (node (lf 15944059559941) (lf 69827243532351) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716168319113) (lf 3178861) (lf 101716168319113) (lf 101716168319113)) (lf 1630279) (lf 53332690034719)) (node (node (lf 113810124955787) (lf 3326211) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583686673) (lf 1835104) (lf 7583686673) (lf 7583686673)) (lf 128656686547147) (lf 7986815079)) (node (node (lf 48929945329673) (lf 3326245) (lf 48929945329673) (lf 48929945329673)) (lf 3825655849) (lf 114912858316945) (lf 62129856897103)))) (node (node (node (node (lf 872488965) (lf 132507192058031) (lf 872488965) (lf 872488965)) (node (lf 87421711769739) (lf 3162419) (lf 87421711769739) (lf 87421711769739)) (lf 864792845361676440) (lf 8855446076609772716176)) (node (node (lf 84122371432581) (lf 13872528069060857626680) (lf 84122371432581) (lf 84122371432581)) (node (lf 1008911880251703440) (lf 3227987) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 140200686117023) (lf 1008925627905638552)) (node (node (lf 86321394720901) (lf 8658083965) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361715851) (lf 3252619) (lf 129204361715851) (lf 129204361715851)) (lf 127007486173319) (lf 122609976598687)) (node (node (lf 14026940553) (lf 3293455) (lf 14026940553) (lf 14026940553)) (lf 1499317) (lf 121509793849485) (lf 7584161865))) (node (node (node (lf 13221601413) (lf 1974385) (lf 13221601413) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 3506491) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1126004372998013082) (lf 102762974726248130400518164)) (node (node (lf 1006739467) (lf 140204578791611) (lf 1006739467) (lf 1006739467)) (node (lf 810742502202318980) (lf 3473755) (lf 810742502202318980) (lf 810742502202318980)) (lf 140750441922744) (lf 68725718605901)) (node (node (lf 1171471) (lf 8657969217) (lf 1171471) (lf 1171471)) (node (lf 7449468971) (lf 3277179) (lf 7449468971) (lf 7449468971)) (lf 114912455614661) (lf 15101305041)) (node (node (lf 954862087519273109) (lf 3326231) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148056213) (lf 61029271330887) (lf 16040943787))) (node (node (node (lf 11208302727) (lf 7852564565) (lf 11208302727) (lf 11208302727)) (node (lf 52231030431767) (lf 3178821) (lf 52231030431767) (lf 52231030431767)) (lf 68723570745373) (lf 7986667591)) (node (node (lf 13624270987) (lf 114852675792886373586534460) (lf 13624270987) (lf 13624270987)) (node (lf 127005875364007) (lf 3309923) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 123709890863261)) (node (node (lf 81605370723237347941498886) (lf 1157564758318907584) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664260750) (lf 3539327) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 58829979623499) (lf 7852597349)) (node (node (lf 10256777044239291965446) (lf 3490077) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12819308727) (lf 131406606491847) (lf 68726792429645))) (node (node (node (lf 22541129293829) (lf 140204310323415) (lf 22541129293829) (lf 22541129293829)) (node (lf 15100797073) (lf 3244363) (lf 15100797073) (lf 15100797073)) (lf 69823216705567) (lf 5973401625)) (node (node (lf 42333143965709) (lf 69826438225983) (lf 42333143965709) (lf 42333143965709)) (node (lf 101166412513416) (lf 3285391) (lf 101166412513416) (lf 101166412513416)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 113811198697607) (lf 3449251) (lf 113811198697607) (lf 113811198697607)) (lf 4362444817) (lf 1679437) (lf 7986798663)) (node (node (lf 10330573028832560988180) (lf 3326247) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 3825639465) (lf 132506252353743) (lf 62129856700463)))) (node (node (node (node (lf 1409392645) (lf 140203773485263) (lf 1409392645) (lf 1409392645)) (node (lf 102265051635850) (lf 3309875) (lf 102265051635850) (lf 102265051635850)) (lf 4094124059) (lf 185823505596500)) (node (node (lf 110511187370117) (lf 2056315) (lf 110511187370117) (lf 110511187370117)) (node (lf 10773348927599370633253) (lf 3391829) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 140200551833775) (lf 8255152219)) (node (node (lf 112710479126669) (lf 8658083937) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094009357) (lf 3375481) (lf 4094009357) (lf 4094009357)) (lf 57729259987013) (lf 1144037465621381278)) (node (node (lf 29139004497941) (lf 3457297) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 8117504253868195217548) (lf 108807456308923179341512744))) (node (node (node (lf 7231862348606289805445) (lf 13577380161132323242088) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10537312397) (lf 3309885) (lf 10537312397) (lf 10537312397)) (lf 33539064438813) (lf 14832804037)) (node (node (lf 1812062219) (lf 68727732084829) (lf 1812062219) (lf 1812062219)) (node (lf 56628540137479) (lf 3318163) (lf 56628540137479) (lf 56628540137479)) (lf 42336097181701) (lf 68725987057749)) (node (node (lf 17043571204103) (lf 141304359002337) (lf 17043571204103) (lf 17043571204103)) (node (lf 91277957943849737030778894) (lf 3391869) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 119310502109321) (lf 17248821457)) (node (node (lf 17044108140551) (lf 3473689) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 12322848423038629232654) (lf 68727060930667))) (node (node (node (lf 13355835527) (lf 139104664461525) (lf 13355835527) (lf 13355835527)) (node (lf 10551960982613777399822) (lf 3293509) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1564735) (lf 14564384967)) (node (node (lf 7453250302387237781643) (lf 140754468946140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1384489) (lf 3506533) (lf 1384489) (lf 1384489)) (lf 125907571875973) (lf 139103053652125)) (node (node (lf 113809185431691) (lf 3195139) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362461229) (lf 1294366) (lf 4362461229) (lf 4362461229)) (lf 58829174300683) (lf 7852564549)) (node (node (lf 963870386017198214) (lf 3440927) (lf 963870386017198214) (lf 963870386017198214)) (lf 12819292327) (lf 8191291231262545068174) (lf 110016824881924623630630956))) (node (node (node (lf 40134925950981) (lf 139654554370230) (lf 40134925950981) (lf 40134925950981)) (node (lf 15100780697) (lf 3391821) (lf 15100780697) (lf 15100780697)) (lf 69823216607263) (lf 5973385289)) (node (node (lf 42334217674757) (lf 115457138711704186097745982) (lf 42334217674757) (lf 42334217674757)) (node (lf 10994520702001000833034) (lf 3441009) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 47834057990151) (lf 52232909873183)) (node (node (lf 7600842271574514024582) (lf 3522821) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7583834153) (lf 59928551710733) (lf 16040911047)) (node (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362543129) (lf 132505178579145) (lf 69826438291535))))) (node (node (node (node (node (lf 90119) (lf 110620845065368920025317422) (lf 90119) (lf 90119)) (node (lf 50029725442059) (lf 3522863) (lf 50029725442059) (lf 50029725442059)) (lf 106115288703145) (lf 132506252353737)) (node (node (lf 79791760605869319544422404) (lf 7986815033) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15100747921) (lf 3359055) (lf 15100747921) (lf 15100747921)) (lf 106115691405471) (lf 6510288921)) (node (node (lf 81000834017453136196747268) (lf 141304358756543) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 3178869) (lf 102816082665643) (lf 102816082665643)) (lf 118211393167559) (lf 69825364353055)) (node (node (lf 1140957193) (lf 3457291) (lf 1140957193) (lf 1140957193)) (lf 11216124825265393434640) (lf 12249124504285601153092) (lf 7047274569))) (node (node (node (lf 78582687194285503361908741) (lf 131407143362735) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 33537051025421) (lf 3522869) (lf 33537051025421) (lf 33537051025421)) (lf 8254873627) (lf 5973385237)) (node (node (lf 110512261243017) (lf 69827243630683) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119098552453) (lf 3359063) (lf 95119098552453) (lf 95119098552453)) (lf 4362592313) (lf 6107521051)) (node (node (lf 112711552966797) (lf 8658067569) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 3506553) (lf 95119232770189) (lf 95119232770189)) (lf 57730333745161) (lf 12987084341976450695256)) (node (node (lf 29139004465157) (lf 3277077) (lf 29139004465157) (lf 29139004465157)) (lf 7852236853) (lf 1695823) (lf 8255299691))) (node (node (node (lf 1543626759) (lf 140753663541456) (lf 1543626759) (lf 1543626759)) (node (lf 34636696870935) (lf 3375425) (lf 34636696870935) (lf 34636696870935)) (lf 68723839311925) (lf 9003002018649834291348)) (node (node (lf 80396297311661228071944203) (lf 68727329366109) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 100617059377319) (lf 3490145) (lf 100617059377319) (lf 100617059377319)) (lf 46734412128261) (lf 68725718556749)) (node (node (lf 43433863553039) (lf 141304224686305) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458746027) (lf 3539325) (lf 131404458746027) (lf 131404458746027)) (lf 972888033719779464) (lf 194620672491620)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (lf 4228309031) (lf 114912858267791) (lf 59930564993069))) (node (node (node (lf 13745036271623) (lf 8523800679) (lf 13745036271623) (lf 13745036271623)) (node (lf 10671595665) (lf 3293511) (lf 10671595665) (lf 10671595665)) (lf 35738356211743) (lf 14430036119)) (node (node (lf 24740957888523) (lf 69827243728991) (lf 24740957888523) (lf 24740957888523)) (node (lf 89464347826474012186542088) (lf 3359083) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026932878649892996) (lf 1826911)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583686697) (lf 1638472) (lf 7583686697) (lf 7583686697)) (lf 129206509478091) (lf 15369543845)) (node (node (lf 31337759301641) (lf 3227941) (lf 31337759301641) (lf 31337759301641)) (lf 35737953558569) (lf 114912858317001) (lf 62129856929871)))) (node (node (node (node (lf 1138823) (lf 132507192090799) (lf 1138823) (lf 1138823)) (node (lf 50031738707979) (lf 3260721) (lf 50031738707979) (lf 50031738707979)) (lf 864792845495992472) (lf 8855446076609906966728)) (node (node (lf 92919001325703) (lf 7852466233) (lf 92919001325703) (lf 92919001325703)) (node (lf 1008893188419813520) (lf 3539279) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 140200686117047) (lf 123709622493385)) (node (node (lf 95118293049483) (lf 9445881521099197104318) (lf 95118293049483) (lf 95118293049483)) (node (lf 129205167038635) (lf 3162487) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520135) (lf 123710025162911)) (node (node (lf 14026940559) (lf 3260685) (lf 14026940559) (lf 14026940559)) (lf 483381) (lf 12249124504285601103884) (lf 7047258185))) (node (node (node (lf 13221568645) (lf 9372026984762365821102) (lf 13221568645) (lf 13221568645)) (node (lf 51129237020685) (lf 3522871) (lf 51129237020685) (lf 51129237020685)) (lf 12550758555) (lf 7852433477)) (node (node (lf 7379454317793767399558) (lf 140204713140459) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 99517413499013) (lf 3539287) (lf 99517413499013) (lf 99517413499013)) (lf 141300197744825) (lf 53332555817037)) (node (node (lf 7527046286980976582794) (lf 70926889525313) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611226252) (lf 3195259) (lf 11611226252) (lf 11611226252)) (lf 99135754527523827993837576) (lf 15101321437)) (node (node (lf 10182981059645553180693) (lf 3211543) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 12416622757) (lf 61029271330891) (lf 109412288176133265261412394))) (node (node (node (lf 4765048839) (lf 8389566565) (lf 4765048839) (lf 4765048839)) (node (lf 52231030431771) (lf 3506497) (lf 52231030431771) (lf 52231030431771)) (lf 33538661785629) (lf 7986683991)) (node (node (lf 13624254603) (lf 114852675792889672658419772) (lf 13624254603) (lf 13624254603)) (node (lf 127005875314855) (lf 3195235) (lf 127005875314855) (lf 127005875314855)) (lf 11953940565910847266820) (lf 123709890928845)) (node (node (lf 25840603750407) (lf 1157564759124345056) (lf 25840603750407) (lf 25840603750407)) (node (lf 855780147877691534) (lf 3441023) (lf 855780147877691534) (lf 855780147877691534)) (lf 50033081294923) (lf 15705358564)) (node (node (lf 47832446984199) (lf 3391773) (lf 47832446984199) (lf 47832446984199)) (lf 7986405415) (lf 131406606491851) (lf 68727060930637))) (node (node (node (lf 40133852209159) (lf 7986667575) (lf 40133852209159) (lf 40133852209159)) (node (lf 12953313433) (lf 3424585) (lf 12953313433) (lf 12953313433)) (lf 69823350956063) (lf 6510288983)) (node (node (lf 24740152582149) (lf 69826975227999) (lf 24740152582149) (lf 24740152582149)) (node (lf 101166412513444) (lf 3244397) (lf 101166412513444) (lf 101166412513444)) (lf 47834058006599) (lf 53332690001999)) (node (node (lf 113811198697611) (lf 3350935) (lf 113811198697611) (lf 113811198697611)) (node (lf 4362444841) (lf 1966192) (lf 4362444841) (lf 4362444841)) (lf 113263389532298) (lf 7047274567)) (node (node (lf 48932092846089) (lf 3162407) (lf 48932092846089) (lf 48932092846089)) (lf 3825655833) (lf 123709085573321) (lf 62129856897071)))) (node (node (node (node (lf 1409359877) (lf 140203907735759) (lf 1409359877) (lf 1409359877)) (node (lf 102815008776331) (lf 3195187) (lf 102815008776331) (lf 102815008776331)) (lf 1531963) (lf 712789)) (node (node (lf 92918464454789) (lf 13872483031964266987576) (lf 92918464454789) (lf 92918464454789)) (node (lf 1008911880117485712) (lf 3277139) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 105015911243935) (lf 1008925627771322520)) (node (node (lf 95117487743109) (lf 70927023841393) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944578930204810) (lf 3277175) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 963883583378350214) (lf 140202699514015)) (node (node (lf 936828446616682632) (lf 3375377) (lf 936828446616682632) (lf 936828446616682632)) (lf 1532085) (lf 121510062301325) (lf 7584161833))) (node (node (node (lf 11074183301) (lf 7584211053) (lf 11074183301) (lf 11074183301)) (node (lf 10478164998020038606860) (lf 3178813) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35738222026797) (lf 14832836821)) (node (node (lf 1812045835) (lf 139654822969530) (lf 1812045835) (lf 1812045835)) (node (lf 1026919682362613892) (lf 3490139) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1613893) (lf 51133398229021)) (node (node (lf 17043571204107) (lf 8657838145) (lf 17043571204107) (lf 17043571204107)) (node (lf 4228243471) (lf 3309947) (lf 4228243471) (lf 4228243471)) (lf 119310502125765) (lf 17248821469)) (node (node (lf 954862087250813060) (lf 3375385) (lf 954862087250813060) (lf 954862087250813060)) (lf 16443154597) (lf 52232104501263) (lf 16846250155))) (node (node (node (lf 13355786375) (lf 7852564533) (lf 13355786375) (lf 13355786375)) (node (lf 10551816850382935736334) (lf 3195205) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 95507501207548606221221916) (lf 5839052823)) (node (node (lf 11476885643) (lf 141304224719069) (lf 11476885643) (lf 11476885643)) (node (lf 127005338427527) (lf 3342691) (lf 127005338427527) (lf 127005338427527)) (lf 112713432342661) (lf 139103053717709)) (node (node (lf 81605370723245044522893318) (lf 1157563658807279808) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1071961176664227982) (lf 1179664) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 50032947060747) (lf 7047258181)) (node (node (lf 100615985504407) (lf 3522845) (lf 100615985504407) (lf 100615985504407)) (lf 12416639143) (lf 122609439662223) (lf 68726792429613))) (node (node (node (lf 40133315338245) (lf 140204310323383) (lf 40133315338245) (lf 40133315338245)) (node (lf 15101075615) (lf 3293515) (lf 15101075615) (lf 15101075615)) (lf 34638307647519) (lf 53332287332425)) (node (node (lf 42334217707533) (lf 115457138711704186634747998) (lf 42334217707533) (lf 42334217707533)) (node (lf 101166412497032) (lf 3342703) (lf 101166412497032) (lf 101166412497032)) (lf 47833655336967) (lf 53332689936415)) (node (node (lf 113811198828687) (lf 3457285) (lf 113811198828687) (lf 113811198828687)) (lf 7583834157) (lf 51132458688581) (lf 6912794663)) (node (node (lf 10330573028832560988168) (lf 3506473) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 3825639449) (lf 123709085573265) (lf 69826438324303)))) (node (node (node (node (lf 2483134469) (lf 140203773485231) (lf 2483134469) (lf 2483134469)) (node (lf 102265185853578) (lf 3326259) (lf 102265185853578) (lf 102265185853578)) (lf 8254890043) (lf 1761493)) (node (node (lf 110512261111941) (lf 69827377979499) (lf 110512261111941) (lf 110512261111941)) (node (lf 10773348923201055662084) (lf 3424597) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551768223) (lf 6376087627)) (node (node (lf 112711552868493) (lf 8658083905) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315365933) (lf 3408249) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 1144036915261587614)) (node (node (lf 46731190542357) (lf 3490065) (lf 46731190542357) (lf 46731190542357)) (lf 4094107701) (lf 936861435992506508) (lf 1925227))) (node (node (node (lf 1105927) (lf 141303419363537) (lf 1105927) (lf 1105927)) (node (lf 14832345229) (lf 3211583) (lf 14832345229) (lf 14832345229)) (lf 68723570860077) (lf 16443482325)) (node (node (lf 5033287691) (lf 68727732084797) (lf 5033287691) (lf 5033287691)) (node (lf 10846928735012546469894) (lf 3375457) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 55531042054213) (lf 53332555767837)) (node (node (lf 25839664226311) (lf 141304359002305) (lf 25839664226311) (lf 25839664226311)) (node (lf 105015105904807) (lf 3416479) (lf 105015105904807) (lf 105015105904807)) (lf 119311039013001) (lf 9445746397716005191888)) (node (node (lf 30238650343447) (lf 3490073) (lf 30238650343447) (lf 30238650343447)) (lf 4228325431) (lf 12322920480632667160590) (lf 62129722712141))) (node (node (node (lf 11208417415) (lf 139104664461493) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777367054) (lf 3342661) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 35738356244527) (lf 16577667287)) (node (node (lf 1155085) (lf 139105000128732) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 3359079) (lf 2751782921) (lf 2751782921)) (lf 125908377247941) (lf 1135030266232471756)) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154485265) (lf 1376296) (lf 3154485265) (lf 3154485265)) (lf 58829979607051) (lf 6778560549)) (node (node (lf 963870386419851398) (lf 3473695) (lf 963870386419851398) (lf 963870386419851398)) (lf 16577454263) (lf 8781587041621250719886) (lf 110016382146554406048989228))) (node (node (node (lf 22541666230281) (lf 135805122822326) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953297041) (lf 3440973) (lf 12953297041) (lf 12953297041)) (lf 96111964126363120197550110) (lf 48933972287513)) (node (node (lf 42334217805837) (lf 115457138711701987074490430) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736881380318609451) (lf 3457393) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630151012359) (lf 69825364451359)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (lf 7583637521) (lf 59929625468997) (lf 16040911015)) (node (node (lf 1269787) (lf 3309867) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 114912724066449) (lf 69826438291503))))) (node (node (node (node (node (lf 141837671120900) (lf 110621361574202983892762670) (lf 141837671120900) (lf 141837671120900)) (node (lf 50031738724379) (lf 3178801) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 123709085524113)) (node (node (lf 84122371432583) (lf 7986683961) (lf 84122371432583) (lf 84122371432583)) (node (lf 15101075609) (lf 3408207) (lf 15101075609) (lf 15101075609)) (lf 140200686117051) (lf 5973286937)) (node (node (lf 86321394720907) (lf 140204578824383) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218878664843) (lf 3195253) (lf 96218878664843) (lf 96218878664843)) (lf 127007486189767) (lf 105785658228184424664186910)) (node (node (lf 1224988445433233416) (lf 3522827) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11216124835161132335120) (lf 12249052438445024641036) (lf 7047274537))) (node (node (node (lf 9463472261) (lf 140203773255855) (lf 9463472261) (lf 9463472261)) (node (lf 51129237069837) (lf 3408183) (lf 51129237069837) (lf 51129237069837)) (lf 94905178124558541550600218) (lf 6241820741)) (node (node (lf 6198790635083801870468) (lf 69827243499579) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 3408215) (lf 125905692598437) (lf 125905692598437)) (lf 4362575929) (lf 8255135771)) (node (node (lf 6346382602072256233604) (lf 8658067553) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 3539321) (lf 95119165653132) (lf 95119165653132)) (lf 12101532535098123534404) (lf 1585337444088922204)) (node (node (lf 46732801187861) (lf 3293461) (lf 46732801187861) (lf 46732801187861)) (lf 3557072917) (lf 52232104534087) (lf 7449960523))) (node (node (node (lf 4764852231) (lf 140753663541456) (lf 4764852231) (lf 4764852231)) (node (lf 52228882915351) (lf 3408193) (lf 52228882915351) (lf 52228882915351)) (lf 35738221912093) (lf 1761367)) (node (node (lf 9597722763) (lf 68727329366077) (lf 9597722763) (lf 9597722763)) (node (lf 96218610196615) (lf 3514795) (lf 96218610196615) (lf 96218610196615)) (lf 55530505150469) (lf 51132995575837)) (node (node (lf 25840603750411) (lf 141304224686273) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 3359103) (lf 131403384971407) (lf 131403384971407)) (lf 972891882211819656) (lf 1892581)) (node (node (lf 30238650327047) (lf 3293467) (lf 30238650327047) (lf 30238650327047)) (lf 4228309015) (lf 122609439695047) (lf 68727060930661))) (node (node (node (lf 22541129293831) (lf 8523800663) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953313437) (lf 3342663) (lf 12953313437) (lf 12953313437)) (lf 69823350956087) (lf 9076798002144061472918)) (node (node (lf 42333143932939) (lf 69827243728959) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716168335525) (lf 3457387) (lf 101716168335525) (lf 101716168335525)) (lf 1026937276696404100) (lf 53332690034767)) (node (node (lf 113811198713999) (lf 3293443) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362461201) (lf 1671244) (lf 4362461201) (lf 4362461201)) (lf 113813212455051) (lf 134155788124324)) (node (node (lf 48929945346057) (lf 3260709) (lf 48929945346057) (lf 48929945346057)) (lf 4362543159) (lf 123709085573325) (lf 62129856929839)))) (node (node (node (node (lf 9262121092) (lf 140203907735783) (lf 9262121092) (lf 9262121092)) (node (lf 10404369013426366930954) (lf 3309873) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 833265998702641304) (lf 8265082710607389065360)) (node (node (lf 110511187370119) (lf 13872528069060857757784) (lf 110511187370119) (lf 110511187370119)) (node (lf 1008911880251736216) (lf 3162451) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 106115691307167) (lf 119311307448473)) (node (node (lf 112710479093899) (lf 9445881518900173848766) (lf 112710479093899) (lf 112710479093899)) (node (lf 129204227498123) (lf 3211639) (lf 129204227498123) (lf 129204227498123)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 9731940489) (lf 3211535) (lf 9731940489) (lf 9731940489)) (lf 483383) (lf 121509793849541) (lf 7047258153))) (node (node (node (lf 10000375941) (lf 9372026984762097385646) (lf 10000375941) (lf 10000375941)) (node (lf 10478020865789331144716) (lf 3359035) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 16845856939) (lf 5704818709)) (node (node (lf 7379454317793767399556) (lf 140204713140411) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (lf 17248559295) (lf 68725987057755)) (node (node (lf 7527046286980775231620) (lf 70926889394241) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611177100) (lf 3219847) (lf 11611177100) (lf 11611177100)) (lf 12101532535098123534344) (lf 15101321433)) (node (node (lf 10182981059645284720644) (lf 3277079) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12416622741) (lf 52232104534031) (lf 16846282987))) (node (node (node (lf 9597689991) (lf 8389566549) (lf 9597689991) (lf 9597689991)) (node (lf 34636696838159) (lf 3522881) (lf 34636696838159) (lf 34636696838159)) (lf 68723570810925) (lf 5973401623)) (node (node (lf 10403045515) (lf 114852675792889672658288700) (lf 10403045515) (lf 10403045515)) (node (lf 127004935774343) (lf 3228003) (lf 127004935774343) (lf 127004935774343)) (lf 11953940565911115702276) (lf 139103322218709)) (node (node (lf 43432789794823) (lf 1157564759124345024) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176664260774) (lf 3473791) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 58829174317131) (lf 1876069)) (node (node (lf 10256632915856673923078) (lf 3440925) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 7986405399) (lf 122609439694991) (lf 68727060930605))) (node (node (node (lf 40134925950983) (lf 69826975031351) (lf 40134925950983) (lf 40134925950983)) (node (lf 15100797081) (lf 3457353) (lf 15100797081) (lf 15100797081)) (lf 34638576082975) (lf 5973401673)) (node (node (lf 42332338626565) (lf 69826975227967) (lf 42332338626565) (lf 42332338626565)) (node (lf 92919873962120) (lf 3211631) (lf 92919873962120) (lf 92919873962120)) (lf 56630151028807) (lf 69825498701911)) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 3020234769) (lf 2064508) (lf 3020234769) (lf 3020234769)) (lf 128656552321162) (lf 7986864231)) (node (node (lf 10330428896601853558792) (lf 3211559) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362543157) (lf 132505178595529) (lf 69826572574799)))) (node (node (node (node (lf 2483101701) (lf 140203907735727) (lf 2483101701) (lf 2483101701)) (node (lf 86871888846986) (lf 3227955) (lf 86871888846986) (lf 86871888846986)) (lf 4228358203) (lf 745557)) (node (node (lf 110510650499205) (lf 13872528069060052320312) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351717) (lf 3293523) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 6376104027)) (node (node (lf 112709673787525) (lf 70927023841377) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064422538) (lf 3309943) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1035945575865442438) (lf 1008928926440472734)) (node (node (lf 1220629) (lf 3408145) (lf 1220629) (lf 1220629)) (lf 1532087) (lf 121509793800333) (lf 62129453998121))) (node (node (node (lf 13221666949) (lf 7584211049) (lf 13221666949) (lf 13221666949)) (node (lf 85837127663780156267462668) (lf 3244349) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026781) (lf 14564368581)) (node (node (lf 2885787659) (lf 2072701) (lf 2885787659) (lf 2885787659)) (node (lf 1026919682631049348) (lf 3539291) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 25839664226315) (lf 70926084087873) (lf 25839664226315) (lf 25839664226315)) (node (lf 7449600047) (lf 3342715) (lf 7449600047) (lf 7449600047)) (lf 110514274869385) (lf 15101272273)) (node (node (lf 954862087519248516) (lf 3408153) (lf 954862087519248516) (lf 954862087519248516)) (lf 16443154581) (lf 61028197523471) (lf 15772246187))) (node (node (node (lf 10134610055) (lf 7852433461) (lf 10134610055) (lf 10134610055)) (node (lf 10551960965571011592206) (lf 3227973) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 95509714830349899919687724) (lf 103367511432038939215052822)) (node (node (lf 13624369291) (lf 140754468946164) (lf 13624369291) (lf 13624369291)) (node (lf 1035927981128999046) (lf 3391845) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 125908377215173) (lf 121510330736797)) (node (node (lf 87420906365067) (lf 3162371) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 1245208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 58829040082955) (lf 7852630117)) (node (node (lf 100615985488007) (lf 3359007) (lf 100615985488007) (lf 100615985488007)) (lf 12416639127) (lf 131405532684431) (lf 59930162339885))) (node (node (node (lf 22541666164741) (lf 139654554501334) (lf 22541666164741) (lf 22541666164741)) (node (lf 10537345169) (lf 3342667) (lf 10537345169) (lf 10537345169)) (lf 69823216672815) (lf 6510288981)) (node (node (lf 24740957888517) (lf 115457138711704186634747966) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (lf 56629748359175) (lf 69825498701855)) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7583670289) (lf 42336231399437) (lf 108203214782563847118569510)) (node (node (lf 10330573028832560971784) (lf 3522857) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 35737953443865) (lf 132505178595473) (lf 69826438324271)))) (node (node (node (node (lf 4630618117) (lf 131407411798191) (lf 4630618117) (lf 4630618117)) (node (lf 1286173) (lf 3391797) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 1753300)) (node (node (lf 92919001391241) (lf 69827377979483) (lf 92919001391241) (lf 92919001391241)) (node (lf 10773348927599102173188) (lf 3473749) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 9371810785588751548574) (lf 8255168603)) (node (node (lf 95118293049477) (lf 70927023743073) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 3424633) (lf 7315234829) (lf 7315234829)) (lf 57729259986953) (lf 1843297)) (node (node (lf 29138736029701) (lf 3522833) (lf 29138736029701) (lf 29138736029701)) (lf 3825639445) (lf 990906280989769868) (lf 8255283307))) (node (node (node (lf 1006706695) (lf 140753663541456) (lf 1006706695) (lf 1006706695)) (node (lf 990878240020267148) (lf 3277119) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570860061) (lf 16443416773)) (node (node (lf 2885902347) (lf 68727732019293) (lf 2885902347) (lf 2885902347)) (node (lf 10847144907794660253702) (lf 3408225) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 46734143692805) (lf 68725987057741)) (node (node (lf 43431850270727) (lf 141304358904033) (lf 43431850270727) (lf 43431850270727)) (node (lf 96218744414351) (lf 3441021) (lf 96218744414351) (lf 96218744414351)) (lf 972891882211819716) (lf 843877)) (node (node (lf 47830836387863) (lf 3522841) (lf 47830836387863) (lf 47830836387863)) (lf 3825655847) (lf 12322920488879339945998) (lf 62129722712109))) (node (node (node (lf 13356032135) (lf 138554908508340) (lf 13356032135) (lf 13356032135)) (node (lf 14966841503) (lf 3211591) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 14564384919)) (node (node (lf 15944059559947) (lf 140754468896988) (lf 15944059559947) (lf 15944059559947)) (node (lf 57727112241161) (lf 3424615) (lf 57727112241161) (lf 57727112241161)) (lf 117111747289221) (lf 1008927826794610844)) (node (node (lf 96216999387271) (lf 3227907) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583686701) (lf 1409068) (lf 7583686701) (lf 7583686701)) (lf 12175328513094859710474) (lf 107598678076773038304034852)) (node (node (lf 1253401) (lf 3490079) (lf 1253401) (lf 1253401)) (lf 12282290327) (lf 8781650092566125297806) (lf 110016824868412175078228012))) (node (node (node (lf 40133852274697) (lf 7986913385) (lf 40133852274697) (lf 40133852274697)) (node (lf 15100780689) (lf 3457357) (lf 15100780689) (lf 15100780689)) (lf 96114251527134608856891438) (lf 5973385241)) (node (node (lf 80999653353768227677749252) (lf 115457101795695841518534718) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736874783114616842) (lf 3482023) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 12027736546106405347334) (lf 69825364418639)) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (lf 7583834129) (lf 51132458639373) (lf 15503777959)) (node (node (lf 17044376608779) (lf 3326251) (lf 17044376608779) (lf 17044376608779)) (lf 106115288719529) (lf 132506252353741) (lf 61029808201775))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9740f18c5316da0df41b58b5d16c22eac6148c5591f620dc44c4c53928e0cbc62a8b5d06c62d8442087e1102e314a62acbab054612cc42083990fc21234629c8fb16e131262f78c448f172d9c5b285310a522ea43b685a50c1e31145b688370b7e153c3c54c45928e212261fc181020130a65b8893d092212ca613c9470bde211640c8844975314c4294876d0a0528d61108b59189e2d8c62a8b6a938308845ac8c4f16c6099c5ad827916ae04045b580b5003603745b78181030a31244e0841b07460c6c22a8a35187e28da4e0c6850e562af455f8ac112fe25bc4b989d7167626e461386f7048e1bac37881f5073e30a410789c1138e25644b489a1166a06c43188ba9119e1e7c4554c29871e3112613cc57185225644d08c2718a60e7c1d481f5119e06ec353898d800e083c4c6895e9017202c408874c98932d640fe8197189127264b689c898af06f412e83bd03e9315613c868516ad314e1c881b1142e185c4b089c3041d309e1c68c269853255c6148007083e06ec09d825c989f04040be80dd0942313c0ef829306fe0dcc1b3837916da2d7c5b08b5d065a0cbc183830506120a8c15382a507321d340078499058a204c0b7835498a328d422c4c4f81ba04045ab837306ce0de45af8b6116ba0cb41978307060a0a8c1528399001e100c162808d05e531365898a929897070c0fa4c498d5608fa623c6850e5530a64e08a13041e30a41c84c45884a30f446741ab83561bc4393410184422d640fe819701ba040411f4c43950a2d245344c31986206c2620c939109104061108b5916aa09f45b18b6b126a040260ec08303e920264078808820308845ac8b5504ca2d6c13e8b6304ee2d5c0808b6a980f2db45b88b61102e210a5f5cb5f17d62d725fcc81710892ca6549898d9626270a4bccb2b165104063558221016a006c080897908360e8c18d80ff08b226345798a3897df301c395497984422d64355810116de1b6430f864716aa02d400d83fb0d0a1cac5608ac512e625e44dc8b1f149a12a4236824508ca2dc40fa8c3d1132224c3b58871161a2c3c4ac895d1312256c5f7800716da01b449c88490c1318245b24bed94260e42126c3911426285c4ac89611342270c5fc4101844202d400d8c41183a040407f87d917520fec342872b157e2b144b789791676293446884a9084a09345f64c41844202d400d8445089210e407f8989131630fe4ac89611382268c5fc4c1d9312262c4ac89611382284c4d18c1d07160e3c5fccbf903612ea633c86310e562ea44694c3d875218c40d889a112b2284c54783910416186a61dc425119d30e64d28c37975a001a4efc97913bd30d623281c704b906ae39587270c4a1bac0d58c338c3626845958a8e98630e444d08b2b142530be409880d0e9930b60528b5c95732cbc55c4c2b9592308c2544c298d4e0ea44674c278362109431888ce984b2b0c4cdcaff1335300e601899a984725f45274c2192b22a3c30d4bbd958a2ef4468480990121d32501cb491405307e04a800e983b24bc60e841f049a083c1c887270d4e0ea45628bbd119d30764978c1d072206c421286790c62233c5d4872a983b0e341cf820f09521bac527872712fa2b2260dc20f18330e4460bc9c3182b2c4c50b4c138c3a1b725f6c6850e4a2afc4b78b3b11a2234c353885117d9304657f8afc981f30045604805913a2012606cb69102a2db2605c3a911a530262548725180f2934602cac71589300e57f8a4a98032c844dc49f792fa27da5ffcb49168d2ff645086a7041e270c4b08a1715260e440d1861a97f72cf459d4bf98c2e083a04bc09716c92fde57e8aff15852ea65d48b3a97eb18d432c861e8127024c0074bf3813e2d725f8c96513192fbe1ba837f01fd2fb610781b113822cac4d04b8589aa15223c5cb850e8a1e2c41d4beb854a0cba5f2c70f104e059c2fa85e0864f0c9c5af4bdf8fc21fbc5ef835296f3125c5f2435796f215c406c835697d31b3c30f4be78e1e209c48649099212243c4578be589360e625f1c199033a2eba5f0c4bb096e2ebe0038baf0c352f7e0b38b6897bb110c21b839097b7057c0ac800e97b304cc0b3825b0e0a2da25ebc81d10461d325eac84d113114362a4854709a613543a6850d001d2f4e2fc86890a92151c39e84d10cc2187a5e6c8d311322f3459d4bd18c66273c5908a9c979f27345e6cb3d16392f2e3bd874c979312445b04bc7957e2f1659e8a7a9787059c0ca4bc19132224c3c18870977f274c5decac716852eee2fb872317731bd45b44bb7908a2db25dacad30e892ece5958b049763001c4b48966975f2a545d6caf312c52eae1ff840507312ea659e8abe974f117c2544ba5901a2d825d1cabf17432cf44e64b9f93ae2d2455e4b9d902e2dc25cdc79312662262344c6890d1a187a5ccc27316a92e5e361872a972b17ec2f78b670aa22da25c9c461124612a25c8c15b02c2062400784d50b3518a63148858971f0424183832a971b15942cf4b8b88be1bac10582591713096c02281d0970f0dec1b482c996ba0b245b04b858f921ef43a24b838bca13542ec8b818ace003a178c2f116b92dfe3c986810a4d170e2d085c30b452df65ae8b5f054e0cba5bdc5fd09a6168a5bcc0d30ae12dde2ec85e101a615ba5bac5e10bc617ac2b743c39132223c1e1887096e714c429380430a05) (ReplayFast.packedGroup 6 0xbd43be82a70e9a1ecc19643e596ae0e7c050809f16ca2d74420884907ca17dc5b486f5173a321463f800713ae255c4bf8959157a26845dd8625035d2e7623684691739324e4ee8c9195fe2a22646c62f0a5132162fb8b690dea053c278825b13ae27744bf8977157a2a245dd85bb0a9a31f25c8c15b02c22e4400785cb09aa150a639cb550442006c06e8b67190a17ac6398b690dea096a324c7270e561924375862518f52e7e099816716d21bd43938b9f04b509ae1358b5699132b04636cb2114d90ef61de845f072102965b183fb01492e2e1aa8353058a0c141cc4a31800e31b452941ab854e1d32052cb6b16c628c464480a513561aac1cf801b126a0f9c5c580f301be06ac5b34b9d973a2d82640c5e916d12e2e00d80dd16b206a436c86db13422d9c4ac80f514262d7c1c8841510820cbc19682a3054e1ecc430874d11ae203c45a40a596d61aac5b780a5043e037c371837f125e0e7c00d8b6d03570d9c0c284a518b62d842fd85e916ca2da4340872b157a2b044bf8973168e29b40d5888510821f8440b8b7112c31bcc47e41ab8a6214bc31784f1187102de409880d0e9a0a9c64082ec814b2dac5b786ab014a0dfc2b9839f003606a44d18961131626844ac8a13125e08845b683e7072210e40d58abd12fe0dcc1b384a5145e04145b080b71082109c40b88a116e106ae5ac8b570356098c5ad40a5814a26ae1bf8b6c814b0e7c00d81a9134225644ab8b6701c6001c01e8b6b18262a3c50989ab16b22dbc4978b570d560f8c110819707ce0e44052872b157a2b044bf897313ae29b46468181030a316c1318b5b04aa31fc5c5804b0dea18bc5b48529191f17bc5b24c8d88ba1184645cb6109222dc2052c6690d022d9405281fb05e6098c1ef81dc99132d8c1fc8b5c990f2ffc5224c39987206ba518cb6307f628c2634c39112da2872518cc6916d62d8c6358935146132061a0832a98ff096412d8045000e255c4ad895912ba26844d681af0c2a0742518ca3116aa0fe45ae8b5b0d562dac6408c7f0daa320c30f8b6d094a15cc5aa8b57013e0f8c110801b032e03741b48b61190e1cac55e897f13ae3214639825b0dea2da42f58bc2990f19a434081fb16ca19942fe8541032a13545ed4c7f96ba2d5c04f821f073e0f8c00d819716ce1b7c0738c7e990303f45b38c8306ea2db2518cb5507f22d74115821f16d62dbc64086e314621b82642c25904aa1bd40998b690bd606525dcc6250cda31ea518c57316aa2d745ab809f16b61aac1cf83e30442006c0cb80dd0c3a188431a81af03f626844d181b912b225845098a8f1316040c05980b714620eec23281dd04aa015c4eb819512fe17ac55e8bb90e4d28c61c8845f04aa275c4ec897f12de2af4518842711461cac336861a9903087c0728c810dc1320e301884899032d5c04f839f07c6006c0cb8c7f8c3a188431a81af03f626844ac8957000e00f40ee83df05e531f6312866b18f730cc0d74c798b7e31de55e8c7596922a12639c0b3008a31c60818c6f800e2624636cb2b12ad2e2e22f8c6d1716186a636c6f103920962630c6f708da31843934c6b96ae09ac5aa4bf797ee1caa634cb6318cf0fec62f4c6586122d82631c5db16d131865cf825898bf2d5462ecb5904ee2d5a049c087012509965ac8b5504ca2d6a61fc15d001d307e0448c1e844308845ac8101050204041108b5903fa065c06e8c3f0e6a08fa5c6cb8d16d130fe61f8b63020208845ac81fd032e037411f873318b70dfc62cc84916d9315659289bd958e26f24e3cabb138d313e3028b64989309ec5ab4c3f820208845e0cb5904fe2d52123cb4913ad04065b58247020224c45b6495f84162f82080c101178208845ac819701ba07f44af823f0db62d9c07a8b5f0db22dac1238911065e246c5b88c3f16ba0d8c2488b60987f0a9c1518c5298530f8c1fe84b316ba0a8c2464bc1848e2dac4938b6e9653083c594861a946b2d741628b6093831c8c55e8ac112fe25cc4eb89b918ad20563f088150b7e2da24afc24716d624d45b1478b92be001a248c8171081091e080822116b202d40fe801b032e03746278b6304f2099c5ab8b5b138208fc36d8b6701ea28d46148c3f030a091a126c07f16ca251c42485ef18b1091e5ac819703fa2d8c11f86ab16d61cac560897313722d7c12686f7048e2dc40fa893d0922121c1f184b2849b065c0fe8b5916d608fc355872b158625dc57e8ac112e62c7c53689b9157a25fc5a38a8513ae1b6430f86470db6315c61e824d07360e7c0fa82450376001c4ab895b12be259c4ac895d12c225a45038a5f161e270c569820f0d4a1a9c3c58b6d18aa2f023c5cb5f16c620cc4a3832f0f16312462ccb6910821f842df478b96be2d9c5b1817d16ca1e2c25c8c5907061e6444c4c5986c62d741538c5316e223ec3fe87f70e89314e24684b31756218445788d6891b121c2468398985308845ac819701ba07f46278b63138208fc3558b6b020228d43958ac112e626e436d8b6701ea2d7c1338b5b04f22d5c20a8c290dee091c5b88185092324f40fa83e3096612442468b6107320d8c5ae82a3065d30a600d822116b227040cb80dd03fa313c5b1823f0db2187c323826716b60e3c61e841f084a10543558b6b020228d43958ac112e62c7c55e897f168e275c36d8b6701ea2d7c13c8b57187e)) (q (ReplayFast.packedGroup 6 0x12e4665423b8222159c66c4029805208ec24ac5f3109109fe5b0849518e508ee4c6823b04fe2d5438e89f300521914140873719ad1c765b4871d005226340928b67004e037413f862109ca1d3c1348b5b16aa21043f08b6500c60a0465d8b6316e212445c0471d805226344f9861d0d12181439e82690476191426b8ce70e3a202441f4ce7901620fa601c4a91806061a195c97d133d00a64a58b6306562634013800f04fe2d54014809119bf0de45ae4029805209fc5aa893f16e20cac4c68027001e01540928b6701ba27cc310806316ca09a411d87390e621cec5ad864519ba210c2728b690fc21d3c65d4c4986a206ae406881303560ca24c6c98d0e76312224cc49916c131266248cdf05022d8a66fc27f131a18140ef80ad19be0bac1974a6994d214a266fc98d0c0a09fc0ef80ad16aa337c420498d931a2122672c09d0122003a28ac0550a29338e1c9839707a62e2c18b4ce186a22d824c6c84304fe2d544c6894b16c60cbc1758cdf86ce02dc5b042639296098a66ec5db0bc21ec42b74cd798b62d8a4c6c27f16ba2d54140837916c500a64f9832b009e003c01680290c8a1ce439b8848865709fc086827b06560344196484784ba096c0dd898c8ad72134469432b801a002c4f980a9014e0cac187856b0e9a0a9c26b87668ad70434005800d0152335c344860510861dec29f8641047d0cae302868919ae043406d832b09a2135c29b8cdb0ad61d3440888470e622dda66dc7b110850cae29f832b10860a9c3bd87b10e9933662ff859e99af0354086832c99ab1fd43fd8744991b1f04057c965193902b60578009015927ce4f986431919334e0e98cd18c3626b465ccb2f152132ce2778cb2971b1d145c68006996721943c28cb31125323611f8c8d1971321e48e84a9190e3302667c6b3113e233a666c6f90dfe186a65dc1430e0a32aa65cc23f04d20874216832c93e718e431f8027021a0464007805304f627cc65d832519720bb40574cc792962e7265cc055197132ee4f9827b004e04340078055009e014c08c86390c7e32ec6638b6099971a1c3c6853099770d44409880d0e9a1d8c1768cba99930ed415a4cc782322d541408b9d86ce2d8a4f9c27b004e04340078055009e046431c863f00c632ec1758091173a2d924b6c96d13e533161c881d31987285459789ac998323ec47e889d113e32f64338865194932ae0c3899512fe2a142e085bf09de2ff62768ca6973b0a0465e8b5702322d545b183b107c6037410f826916b633041cc83bb0d0e0ca41b38b611716205c18487e1173a204c40c8b710e9a2da448e8cab0e0a050c5b78187132a26644bf897313ae2a145a389b904ba096c2df88fb03ee06fc0608bfc99830ec41cb840c997f0c141a64cbd87620f4c2064cbb815e32e6302853e996f15343598cad0b0e2abc5a48a78996b15345f04cb38a5e32c65c38b22995f2a145a48b1a995b227c35986a89957216c4a288de9953009c0074099811a02640074ca78a9a153c652c61b0e8a2eee5dd8a94921b24345b84ca381ba03d4650c32f16bd327e5af87b506512fa65ad827516c521ce5f488ad10e61d3264ecad10e8926ae5678744934f13b42e04407880e0e624d1c54d0aa22f821dec6d50c3d09ae37b846d04b5098e1fd8b628137023c04d800e835325a44d340a596c60fec1358b6313562d8c052826b077a098c0be81a9043e0a420d4c373073e006c0cb80dd0352268c4d080b112b2284c5ac823f193a105410e4c8f8282050c6474c9d87ce0e42131c0dd07c62d5c1318b5901e22d7c1b3837916c22d7405b8840991f2da45b088458bd2211250eca1d0c3625b454c4c7d94320e424d1c01b020a268c0d44bb984ee2e061b38b6084ef0c1c406881304ed243e3cb85308c93168c2cf802d17010ef65b58b6304d6088400d80f301c632741fd83bc8c57243c5b843bd873e06a44d0895912ae001c4d58b5916ae098c5ad813b073e06a44d0895914260ef45478bb9126a2d6c1cf86490c552ee609d8abd12fe275c12d82550dea01045b48c7d191e316a324cb5b16ae0e7c1f181970cd207ec0dc825513ae25fc55e86490d5a2ee264ec26b01ea2d7c07980e3014a2d8c00d80dd07f632721f2c3e5072132765ac839f032e2d5c0d489a112b2255c003803d07f22d7404c800f047e323606a832c98fb2af4560897f12e6275c536825b04aa1bc4375804b0c3631f4646426b96c60fec1354c9b817202cc2df462b8e561ca431586ad0de230cc0d84c99842a10ca61fc157187d325e4be89e092d7001c4b6896a992b13c4642c5290a5e1d542674c8392d213c44b38006904320845b8495d92ba297a63fc77d0e9931ce24c839898bb0e443a28a1917772bcc5684bb3971e203440981aa975b2ecc5094b9f899e14c25c3c97714dd0f960038bad14310d4e1a98b6084ef1d34153832a84d72d8c1f28b5516ae2dac1fc8b5d013e0e7c5c3826b16b609dc5ac822d094a2e7a5c3cb57013e0f8c06e827716b203f45af82f305ea0a9c1b48b8716c21d34184832c973f006c49b8649157a25fc4eb8b55044203741ba836918e62d845cf81949217242c5b84b8d92ce2aec56949a393462c4c4c54625971a2d9a1f2cb6d16aa2d8c1f28c8316cd0f965b68b5507c62dac110801b01ba09ac5ad8c5d045a039c07e8b5f07ca0fe45ae82f31082) (q (ReplayFast.packedGroup 6 0x32a24b4c6cd0c3d259611a823108a20674481ca1d072123c634287288dbb1afc48b87268bd30e64216842906160bb425982f3054a0c9460f8ce50132003c5aa8b65009e015402887810bd22dac4a586dc8bd317a41308663120621ea2f4cb570d062d5438f8b5b051a17a436ec36b16d917a638f88631222251c4a0884316e221ec37b847b0c3a1ca40da8abd047e25fc36e8b470bd223f44008b6890930c14241834e82032af4560897f12e6275c4dc8257020207c2406c2c507262e2c1a78407809e0344007409f8802101a014c0290e66027a34bc0270251191615183b88c0b32fc5b0441388260e4c20845a392fa26fa2b5c20103fe0f9228ac1bf19d10d565958b0c86a32a5430d42f98e762342142c28516a909ce23d823b92263302056cc2d16ad027e0148735109100a6310806300522d6405689111296251449f8b6316de2dc4225809f16ba0fe411d8b6905f2182c39c8273050a2d6c5ab870508da12a4523896f16760d445b283550a2a2d9c36584908a2b134466b435596ba0fe4225835489cb06fc33981f489231f4c2b54355990e1f84421435187f212a45248973163e29b44dc87990d0e07dc44c81971096191425a85308613203434b42f9815a252c5b1809f13e5062e0c58b54847708ec056894b16c6027c1b08b5c84c71adc0d5c2030469027e0148b59015a06ac5b48621013e2d54663823b96c220642f98842813f252c5b1894516de112c49f8b711222018c04f8c1f01462d5c058823b16ca098c5b386870d9609cc5ad846d095229145238a4912fe25bc4b98aaf139a2cec4dc81f703ea066c0cc81bf037a06ec003896312ca286454a83910c36080445086fd195a08d42bd88d08357139405681ab16ae098c0148b59128a2dbc2d18b670d960b6c4a58b63089624fc5b8891106321884031860516ca1a1c1848b6105f21d3c1538767109632cc1a888d316722cec4bf896f150a291c5358b1d095225c4449889910ce23c4477851b194e16e21a8c6870d96112c3e0874515a2259450c8a95199a0d4423084670722066c0fb89b7137625bc4bb89cd14de08e42c0897086a312a46438a47149225bc4b98b3b163e0cbe46788e311250c26400846b095229244b98a6d19e20c243e987c10922321a184c4a9148e25bc59d88d111a6213464386ff0e750be661782f916aa182c42142f9985e06ac302861d0b4a145401485a302fa0be44b480a900a6013c1aa8351065e0c1418482a307321d341eec3dd0f0125a601486050b4606ac0be82f900560cba4acc00b19d5181627285a50c3a1a2430280910a7e145c3bd884289cb02b40d58b5704c6168c16d802916b225145b7894b16c624fc5b88911063220cc3108063005a139430280a309ae2d541b38b61185e210a272c4b516ce1b2c2258b6509ca1a1c3a7897114d629b4537896f12e625dc4e68a7b149226ec25481f708c2119c236846b03360e445098a19143625644b28969140e2b4454b838519aa33340798cab0b0e08d409c854d0e3925c634386cb19e214a427884ed194e1cec5ce87c10e8a2b2c5688ad312b225944b489e3152a259c666861b1772233c428829b1776161c65b8a7d040a25cc0038971033200925ddc0f901ce001a5dccb3916762d044bf896f12ee2abc4db8a7f0d5207dc1108586973b16144688ab994fe2bfc5a0473b913a227c65241ab815a1cec0d5498391162234298471d8722305c10841ab90860264056894b16c6027c5aa836716c20c1c0d545a3815a252c5b185ff0b462d5c04c809f02222d545dc88428b4717fc2d188428d2f0c241a845a3815a098c0ef85ff0b4a00a45ac894516de252c5b1844b127e2dc448887e10d2e168c2cf802d09a213742a587b1185e15c45b0800d08d602a42548a4504e625fc5ad8a850e0f054438285be8d2f1694088811d16aa0d9c5b08c2f101a13742b885988b4f24a45f444918e8a2eec666428b88d623ea056c841109217fc5b3802916b2182c5aa80f30be62da40568c7316ca188403187e10e3a1d3c153828b16c212445b88cbb16b609bc19782f9804e33ac094428b815a1c743a4874710921f842ff8b670052182c5aa85f316d231cc5b28063066220c44708b9d16b22d540798145030e26644b98a6d1372265c4b78a7b139a26544bf8a85130618843a78cab054e1c7c18c883316ae0be45b1828b04822ae42d385bd0d3a1c1c338865107f607d22d3c4ef09da169c3a2870715961a8434b89590b1608d4575844b0fb52ae6310854f0b7a13b438386970b16161c3e084b516de216c3b347078c361c1c55c8a9085f31d3c310827516b61c0437d861b152a2594568868719e2329c3a285bd09e20be42c487c116de216c46f42f999ce2f8417c80c499e313bc3c2852e8e3b21242ff8b6700522d643058b550be62da46398b65101230bc38e8b6099df1f4c676c4b90b191c76031871d16ae2e761438b9c8e3b03cc0a28187133225cc5368b710fc218841b38b6304ea2d6c38e8cba99d700340544ce98c362a5457981bb12c6001a621c5c1188614ba673c20303fe2f8266fc4b91996163466ccbc514d52ff62df8bfd0b81335e08e85a291b323645b74b81809e05da327c4ed0c9e14ba41fc5a316cd02b641f8b8116c60a1c0568c738c0a21225c0c83f13e7337c5aa498d86aa2d8241fc60b10911cde4ab80068e3b) (ReplayFast.packedGroup 6 0x2dba49ccb6d16e224e45b7494796da2dbc4a38b6292832db45b8894116c524fe5b68b71127e2daa4a2cb6d16d625145b747398e722daa4a4cb6316de25245b544b189622d8a4a5cb6316d6252c5b6494396c62dac4a18b7090ef238443b4319916e20cc250871f12a90ace16d831905650ade18c82b682630c6410f817d0ae604c2094c21f0ae605f4094487996c22f6c5aa412d843e0c642b9817d02590a4610f871f048205f425082908527077c38f84a102fa0904149428d843e1c7c0ef824102fa0a3214ac21f0e3e05f40ef84a1052920a62d2883311c220a228bc5a50a2d20be470887886630cc42d288e1106620ba415c331106623844154bd796e22f5c5b045dd8bba2da21a7c34f16c114365b2850d16cd2dde2b98b7716d120c619885a511c220c2416c3310b4a2384419882c96eb2d545ba8b68916b238445a4be796e22d845b48be716d5086e10f821a8433087c1208218842f090410f8216851f1c7c10f81df09420904147490996de2dc44848b60847f08fc5ac431186222d8218ac31906290c361868b5e98cb31945af4347868e2d821a2c34516c10c3e1878b5e860f2d7c1838b6086270c4c5b0430b86162d7a18bc331062d237646e8b6e91af235c5b7434b86962d821a4c34916c10cfe19f8b6086830d045b0433d867a2d82173c2e716b90ba61748b5c858f2d841638b5c85af0b6c16b42d585aa2d82167c2cf16b90b6619882d885a70b4c5b042cd859a2d72165c2cb16b90b461688b6083bb09040ee41d983be09040ec41db83be076a0d9c1df043e06ca5bccb7116f22d8242fc8b710bd10360ef84a10819103e16d81df081d0c165b0830516bd125e5b8849716c1127e25088e10482127a1a1c34316c1121e5b1848716e1120e5b0848316c512265b1848916c112be2578b62895b12b45b144ab89562d8a24ecb7116b612745b0449989322d6a249cb6316b6124c5b84bc996c62f245b8448f96c62d6c2478b6089172d8c2458b5a890b2d8c2428b5a8823077c16d84a1082117662ec8b688bc317845b445e38bc62da25f2cb6b16e22d545b08be516d113862708b6689a72d9c2698b6497072d9c5b48b8316c9137626e8b668a6714cc5b244d196ce13445b244df89be2d9a26cc4d916c913565b384d516c9135e26b8b6489b7136c5b244e38ae61464271494d916e1c7c47088331299254e419871f11c212844a94bd996aa2f645b04bdf96aa2f7c5b042f585ea2d720fdc1fb16ad15162a28b648a87150c5b245498a922d922a3c54716c914fe29f8b6486530ca45af48df91be2dba46dc8db16dd0cb61968b5e896712cc5b140ab83be146416d80aa8c1b1c7c2d2857310661464306460f8e3e05f42b985190b4a183a309c71f106614642b9817d0c2514de29b8b6481232d940488b5c81472d945aa80a316b90bae1758b5c81432d945aa80a116ad025e04b8b54813b2d9404e8b5c815b02b45b2409596ba02545aa408996aa02245ae40a785b6077c0be80a6815305f40ef851901510ad616d82b488270b6c25081df0825163e2c78b668b2316445b345698ad22da22b7c5730add0d5e2d2835716c115c62d285708acf2d9c2b38b68825f0c6410f8573025d049e10f831902fa049a095c3190ae605f409541778b4a05f4120817682f30cc4120817d0b4a05e2130c26116b5177e2ef8b6889d315cc27441b7843e06da0dac1df0369139e28c84e68d2b1c7c0ef85190d29047e5af811f16b1046608c8b58823b2d9c5aa811d16bd048e5af812316cd04565aa811516bd15b62d285730ad905ee19885a5048205ea0cac19516a904865b3812116b117ae5b38b550bd62da22f3cb6716d6179c5b4411196ce04445af410b96ce042c5aa411796ce045c5aa45fd96ca2d542fe8b668c032d9c5b5860116a917ee5b68b650bf62d9a2ffcb6716da17fc5b5460396da2d543018b668db71b6c5ac45938b262d9a2cbc59716cd1b3e5b586cf16dd1b665b786d916b11b5e5b386d716b11b565b386d516dd1b365b386cd16d516562ca8b66847b08f45ac46d196ce2dac3688b6e8dbf087c2b9871f0dbd1b8638f88b7043e1b82369cb6716b21b4c5b546e3916e087c38f85730dc51cd639a8b6a8e232dc43888b688e132da43848b6a8e172dc43858b6a8e5b1cb45b5472f8e5e2daa38bc71f0482169438b471b8b4a1c7c47082410e351c6638f88e104821c62389cb5b0e262da238acb6916e21c545ad4905920a2dc212fc25f16b51cc63988b6a8e1b2d6c3868b6a8e7b1cf45b54b8f96c22d545c78b5e9087210c5b6484190822db24a7c8b709422384419894e92a322dc47084a10e3e254213acb6316b609d45b5428996aa2dac1448b62903f207c412874c997f0de41b6811996aa04645af4cb991a6234442888a1072132de34283fb0e5632ce44b8cad958232ae5908b1e8db72dbc36d8b669953099c1408b5b16d631ce37b87288d231a445ab4c2d90ce2194162c5010c3632e452f41d583aa0b1420183e0982f213c4268cbc97d3213c0ce867f17712eee11981ef139a2cf44db4bb983ee315444c4a0588a632824bec97d14092e760ce8238961b11b4536c1430e0a09722edc5050bb52876580899d958e26724f9c235046603ac06f89d783360f924bfc9711122223c1fa867f120525de46888d312e7228444f8971909e2144481496f818e)))) (q (q (ReplayFast.packedGroup 6 0x26fc0fb8197077126e6233846d1989064e1ba837306da26e41da819305e928565978a15072126e61ad837306ea0db44ac8b5d128a26e45b2887905520ee25b8c1d119860e425b2c35b06e60dd41b6895903262d9417a82f316db0aa4163800e96d71b045b4cbef09512d960c98b5d128a210c1c983950bee182417a82f305560b243a6831306a6116c24f8265088e1a04379891d0e522b245288a4f09522d8e1fd8bc0937324740cb8b6300c6028c470868107f607dc4dc8b211582210c2fb86f311e12d8e1d982f496bb2d744208c590c12180c1ca8697174a2d8c1558767012a138c31d88b511b12d8e34b8b6185560bd25afc58d0b1612e46534b5d90ba2d6e34b884096b30fec4788b57995a22624acc9391889064e0c988428c870edc32181b4903f2da440f8b60901732fc5ac471f96b232a45b141d596ae2d745b081d516b50b6e16d8cc880532db45af802916d5040638f81008d2f2db46178b608bb72d946728b5c8ae72da42ed8b64843f2da44058b6c82fb087c0be85730d2d169e2d38b6a8a332da42b98cdc83bf077c0be851912b120265b8880916d909fe13f8b5a8c8b2d743228b5e96df32645ad484996c22d8c4248b5e8c0b18145af480d96ba2d844068b5e96cf2db45b08b5d18922d7a24acb6d16d212545b5496996be338c5ae45e996ba2d7c2f48b6286132db45af830916c1026e5b2809b16ad027e5ab809f16c502665ab809916b921ce5b3896916d516965b78b6b10e62dc2120c17d048216945c04bb399b62db213bcb5f16c22db413b8b5c96ab2d545ae8b6d16be2ecc5b040b796be2d845b680b716b92e2e5af8b6117162d7260fcb67191e2db2324cb690c922d9a250cb55183e2d72049cb5501262d5a052c71f09420292422cb6d16c22da44228b6697232da45b38b5517222d925e1cb6916aa2f0c5b04c4599162db21decb67077a2dba61fcb55187e2d6a126cb6f16da09345b14c4196da2dc46208b6e98532d8c5b88c2916bd2e165b38b8516c912365b1848d16e120565b8881516d92fe65b88b6117f22db2613cb6f16c62dc46298b5c98272d945b18b6f16d22d846138b6c97e72db45b78c4516c522de38f8573116e304a410c82116d120965b4882516c1208e5b8882316c1203e5b6880f16e1204e5b6881316c1206e5b4881b16e120765b0881d16e12e965d28b6c916722cc5b848b191622dba483c90716e122b65b788ad16e121d643a8b7090b7216c5b7485d90ba2dba1a6c34d16c1075e0eb8b5a843b090410e440396ba100c5ab45d78bae2da22e9c5d316d1141e5b2850716d1143e2878b68904f2da45b0882716e122be5b888af16dd126e5b8849b16c110065b1840116ad102e5ab8b6308162d72204cb5708122d725cacb65172a2db2158c2b116bd0a9e5af82a716b90abe1578b5e85570aac5ae42ad855a2d7a2a0c54116c90bb61768b5c85df0bbc5ae42a396ba0a8c5af42a596be0a945ae42f385e62d72154c2a916b910165ae840516c50ffe5b183ff16b92eae5ae8bab16c523865ab8bf316a916762ce8b668b4316845b3450b8a162d92289c51316d1022e5b2808b16a9023e5b2808f16ad02365ab808d16b9021e5ab808716a9085610a8b5a84272d641098b5a8b97172c5b445d58baa2da20accb6102b22d520afcb6102be2d520b0cb6902c22d520adcb6902b62d520b9cb6902e62d820b6cb6102da2da20abcb5502ae2d6a0b4cb6102d22d6a0b7cb6102de2d6a0aecb5502ba2d6a0b8cb6902e22d6a0b5cb5b02d62da20b1cb5b16c2058c5aa468f96ca1a3c5ab487b91c221ea387cb6b16e21c3c5b4450596d214145b2456596d215945b345c98b922da22e3c5c716d117362e68b688b9f173c5b445d18ba22da22e1cb690b862d9a284cb650a122da2288c51116d1059e5b48b6102ce2d52408cb6910222db2606cc0d16e120665b48b6d10322d820bacb6916c205d45ad416596d22d540b28b5a902f2dc45b0881716d9167e2cf8b668b3316645b3459b8b362d9a5bdcb6516aa2dec5b34bd396ce2dac5e98b648d232d943488b6a83f307e45ab45398a722d92345cb570d162d92344cb650d122daa29ec53d16c914ee29d8b648a6b14d45b2468d96d61a345b2469383be1c7c349412596b22d9c0928b5e82372d645b3811b16a90c961928b5e821b2d7c0868b5882132d7c0848b5482272d640898b54820f2d640838b54821f2d9c0878b588b8b17145b445f196ca2d542f88b688bdb2dac5b485ed16c917965b38b650bca2da22fccb6716d617e45b2460796d62d943038b5497b72dac6278b6c8bdf2db45b285ef16d120ce5b68c8116cd17ce5b68b6b0be62da2305cb6d16d6182c5aa45f596d62da42fa8b548c132db43048b548bef2db45aa85f716d1184638f817d0ae61694419861084cf2d8c5ad826716b109c65ad8b5504e22d8a136cb6316b609b45ab426f96b62d5c1378b6a978331ac5ad426996b62d641348b6a85032d645b1828116d509e65ac8b5704f22d8a13ecb5916aa09f45b1428396aa2d5c1418b62850f2d5c5b1828716d52e665b58b9916b5063e0c78b54831306245aa427b96b22d5c13d8b6a850b2dac1428b5692ab2f045b5418d831a2d520c8c19116a91cce3998b6a8327064c5aa483d907a2db246ac8d516dd24064808b7092772dc45b5893b16dd24f65b18b71127a) (ReplayFast.packedGroup 6 0x25e64a28c5885ab0de41b0831303260b5450989790d561b0446f811d16af0ed4650497992f20ca46328c45072a248c5b2884b0f321a041fc8b570e55284e16a83610326202c6508979855e2d6a16ac37906c20c4c12f819307260e5449c89791016328419682af055a0c1c632869710f2003c3a682d5131a127c132497992720e544bc86ab0d820474650832d076a319445a88dc92f3284c08e860312f1284e1fc86810f3224e4488839b0e562afc5618ac5167a2bfc56389cd14f629bc5928899112e218c434886510ce2f7434b88430bee32646508329171e037408a8c65001e2d7c3a6803d0eae0b54509878109d6149a64cc2ad032221e41c98395065a0c1c632800f0e9a0b543c0898d09d6127c297808317812f76425839b0e9e0abc6508b8f0772037408a8197001e08e401e8bdd142628642c6858715e61e8464e431384be064c64c8ca9198232fc66189450d820c4a661c37915d533061518a8f1942032c1944cbf86c20de4405860912f132a664c85fb19520d841bc811d12f132a61518a8f0222328264cc37f06f6028c647c2a305e90c4e12f8193062621741da8ca10652032c547836106f21a5c635c60910852a3e2ed82f48627097c0c98a8f06f20c4c575c60918b12a3e151864519420ca401782f5019604a4051431383260d841bc8609062625e665082af0fb71a5c42144119032210a189c93906c20de43048193022a21e4084800f082224443938abf167a273453d831288231b9437988190a121782189c3790c120d8406e8abd16922d1c49c891104be064c42187e10d2e20643a782af0ece1bcc1dc84b5032e16342c382390a9e153425184370fb623ec454897915d5097e0c9839307620eb465080dd06260dec1b0837910160474547825f0c1231044218c590fc21a5c40c8911128a1d3c3b386f3082212d43938bc1157e2af42368b3d169229ec5a3858d0b0e32042a78c8e951f1aac360894511bd097e0c983ad06260ca41b08c6506f60ec41ca8c6b16ca24444a286810e562f1c0c983ad19420c4c405837b072a0ec4194836118ca31ac5b289450d021e6448880cb06f20454007803d023a03741f1839b04be1cac3a08abf158a2cf456389cd164a226444b886910ce284c2c687a10b0d284e25b84bb10b22c145958a8f1426186a12fc193075a0c4c1bd839507620ca41b08c6518d62d944a286810f3224441bc83e304be2b4c3798727158a2b1c5928899112e1d5c4328c8f8fb62b3e3a28aed16262b3a645c4a308c2119c38e82349903247443288fc95a720644b3c5f71085097e6358193075a0ca465080cb06260de408a800f007a0d8443c811d18ca0dec06e83b107260e542c6858b0a96259c40c85f70bba177c02f898d093e097a4b3c4bb097212d42a8800712ce2aec56987450ed21d9c3a64c6b86260d841bd895898a713b42dc431383260eb41948ca101960c4c1bf836916b92bf655f8ac3167a2bfc53d8afd18912d7e2c684b716bd284e4ab8a13000e2f74102823498931ef441d87a70b152e064e88a7f95fe29fa2f1cb1f16422d32189c193075a0ca465080cb072a0c4c1b383170f6606444214313872a0ec41d683291942032c189839318ca2d745c082ef004e176c0078055009e312446b88dd128a178c3b3863b09c6165a2f1c6970e9a210c3c0859510f6198c307856f0bc531261ca88b4984b31cc612818697030b24163874d001e00cc3b34b5d822a128436cc00f058e0bba189c93911ae22b418b8c4483270d6c1ba895906da064c48e840907620f8c1ba837306b62d744208843128a180c2fb86090d0a1bcc3948abf15922b0c55e8ac5167a294457f8b49158e29ec5278a6f168e2c945c088dd0d560c4c254831b088e0c7436c858d0b16187c25c84b70a9e15343238ca7197a30be3c2889686271aac48e83ad08120ec41f1839b072a116c230846708da0e440b18a13142e28644c6835316562c4c57982c9058e2c145988c49185e1e7418988e71152225c44986170f1a2162617c3150e9a002c3b3863b09c50c4e568879d0626003c0088c2f097233543a28c4f90ca23d2624c0fd04c930be4b18ad10b0e16342a887d7000e1d140368cf097030dd44a2891d06e617dc37986850e522af45a48b4715862bfc5378ac914a2293c55f8b3d14f61824301835b07360e5444d88b50f6a2e0422d846d02c60d4a5c0c91d095223ec47c831b086a0c74434839114322bcc5688cd50f1a12e429385a90b112d760c983ad06da10241d883e306ea0d6c1cd8395174a2d745b2c8b511ad2d761ad83750d2e1d9c25a8819123a0db41b98945107a1a143798b5d0146134c26d82ef10f20b1c3948195001e2afc56480dd0162041c59e8a51088e1b0414789cd14f6293c2548b93046a161c23386a50e392d761ad8375103225143798685107a1a5c3b384b50e9e1f8448e836d06e61ca455f8ac915862af45628b3d14a22bfc5a48ac714f6293c4df8a6f168e2c945ae846108ce0e445098b2b160a2d945c084f100da14a25c0c46708c20e4450c8af312c611b40b189b903ea018c03c819505de001c01982c70162003a5b2c61510ce21644494b5d895223ec18d8447063a226c46e86ab0b1a1b6a4dcc4611371064e1b6837506e60d6c4ac891d16ba25140c986971032217415586f305ea018c05188e10d020fec4788ac914a2)) (q (ReplayFast.packedGroup 6 0x85c2028cd6842f003c163803d101a120c18288490c0a0cb43f0881f026605bc02780dd0de6085c44d82f3081623c45648ac3157a294457f8b49133e2a245a381870b8223d403f8c2c842f085c219480d801e2eac1cc8a3509120bcc027880d069a33cc632874c8e3704442f4c30706590b6e0918bea85a70ab41538ca10652048c088800f05b60b4c1bf836b060a0b1c1abcbab05d90b4e00782a7128e0d9c0c98305058e0e6416982ec85b70ab41538ca102220ca43a488df11b621742178399062e28d417683ff05a70a5420142d19592050c68642ad86f20dbc1b1837d128e237c46d8845055a048c1578329060a319442088b5102d0abe3b182da855b328419683b50ec60c1463283990d2e1d3416d848905a600e41ab85a081531aac68480a906f20dbc1b1812519420cb418282ad10321a5c40b83450de60abc3b18765073220fc4b1883d150a237c2598b49122e100455e88f0855b0494196830718ca0c14650884310660ab400785e9055e1d941cc85a109120b441ab42ad824a0ac415680390e9a0e642d0848905a60d5a2f4c2b5076610b611f821d04cd02a6054837306ce049421685e907b91a5666881d087bb328419682a3054a0a9c1828c65060e0e64007874d146a0bcc203805507b917a60928ca1065a0a8c15282a705ce0c1463283070732003c3a6896907b2016c3c0442d81520dcc09283671a1204865be86968153342435585e901520ffc5d58405081604841ae812519420cb415282a705d60b9c3d9830b085a087c3a6800f047e1dec13381b502f218740ec80608243102c34283ff07c6206434b881710261bcc48d882f11e22b245618a5115fe26fc4cf8a8914de04844b184b509a6137403f869503ea14a40dc84eb04ce1c6c333861e92c71f842d0854b17de099a090c8190816037413384b1028631640c3807f0bf502a63f08d09015204841ae88190d2e205c24186f30966244441e826704f223c40a18ac91586294457f899f151216fc2a5859f0b320374269887780fe061a090c395024a328419682a5085210b4259823f107a09e40da8641107d02a668480a9024a328419680b705460a943d9831701aa036411f85a104f219040da40a99a120d7434b8ba5024202a417688770eca0c5406c85a081531a5c51a8349058e0e6425982ab107a09e417a883f09c202a426948778d2e206417682f305561d941cc85a109120d3413380d3048104860878121001e0c5416382ed05e60aac027839909120d322f4cd090d56258c1ae812519420cb415182a5054e2a542f48399061e210c42085fb10ee2502187c2cb059a003c187874c90ef0bcc6858317001e1d2c3db80510b42139c30e8877095e0f82685c1df04f117a61cb830b061a003c3a682cf0bd1258e4b18d09152b12c442049639a12342c68484b304ce09e44888941128e1a1435786bb10861bdc41985fb18e6050c03f8ac914a2267c0c38101037e06ec30d8a91152a2cbc5798a0912c60e0c07680e1000d3436528899f030d342e2578840880f0d3c203898c9a130df41bf837706d604941968ca1060a0c1c63282a505460a9c5d58399001e1d342448a3519e620341794cf38ef20bcc02883e097df050c2df4a4f8546102417843b984e2293c1bd83b897bf1fc45ef4bad87222eb442c4b1f857201821dcc2711782293c1fb8bef1732064406e839b19e624bc361844b163e1a144a883b909520db4661810901061e64007872b196e00f4564886714a226e44df81f48773112c36183b89a0f1f4c3ad88d2963f0d8460343b9948e2cf44e68239032e29345638ac514922c8458f8b3b125e0fdc209868507721c944258d05912623944674c478a1217725aec19118b1293e5cc819104e2293c488893718b1293e1388c47159229445278b5d0896064a680c5430a8e18dc2744c4797322f0413881930d86311a645c5910a852d765f78bc11732063c1388c3f1a02064c36180dd07360b5417a83e309521a1422d8b5d06b60b1c00780b10216032c3ec8353102e1cac55f8b3d139a2cec6458d03913e23425aec45b187e03740848b5d001e0cdc19a846308d6117401e805d0722286457989630e562afc5618b3d15fe27345448239046a06640fe800704c2030437285bf0e2934061ba836919ff04245ae4bef97822e641388cf317de0a8c1ba827103222e645e08cf317de0aac151835b0fb533f638a85de99f703342ef4bef88961b0c4978c3f07ee0dec3428bef09520d841b6845b055e0c9434b835299f314242a14cf78aca33d6289874c94032cf45004cf3832609c2675c6690d021522672c4d30ecd338e2fd884299bb04840074cdb808630b266ac39519a9335e15182ec99ab0a8c5b4832901960c5a666c6810d0a02b2664c02d09c5331e1838a8e99330a8c64c4cc580a60b62660c5ef18b132fe3f0884099530ec41da82ec993b19645bb41138cd21a042a34107820e044c0074c9998ca0ca2145c80105152f761d883b505e12dae404884096d30a8c6504a1387f624d45b44313922225141fd868116d50b5617783ad05e5097e16482ec8327064c12f82d506fe0dec1b482a319422e3c08a84a1001e0b1c17842d58626097c0c982d50546328419480cb17ba0bd41768a1316b92f760c9825f05aa0a8c650832901960d9c25082f49427009c04c82c701510b561bc82d50c16) (q (ReplayFast.packedGroup 6 0x2e32699c89b11f534c61f68d2f837a07d2696c97111a534ae393872b0dea1a042f74d29909e1332693c40b05e532e665c843f08a20e42692c6e90dde2f82691c2cf05dd1e3e3c78bd49a43226c431890a92af07d427281f7037a06ec003895712b62cac59789a1161e21c44498851109e06c268fcbab0592212268ec58b0b1a153c2a884b909762e3268dc1ff075230e223fca3d08fd34662f98819176d1c36386861e9a2f15342a88b289a2b18bc01181b08d3b1a9434e82569437286c1c84d138a7e152402a851694f725ac53b4a6f957e2b0c59e8aff14f629bc29784ef09da2d7a5f6cb2b17d91cde59587369a23134429f4c4d8ac6186c6268a729a1f12146874c158722305451b4d0f89160e62685c6f708f6050412d4ce587c60bca66dc5470a921dec3b2874c99af1d946504cbb81b215c2612c76509cd2a261538ce4933f087c421464392722daa308c2f307be07ea2bac2af1941100600580d901aa167c2d0823f0bf61d9432084e687631afc3618124843b087411f40cf824a0cb2054c9471081013e35580a90d7e1b0402780cf06ce0d741b58363128e237c46d887b076215d44208329054e099c3d78bf318fe10022bac56d01aa043411f864304f11006194832d054e0434520874d043e1dec30785db05e601841ff840b0c220762067c04f01521b04067837d06fe0ddc200887b001e0b1c2168305175615d44c6848919ae0e622bac2c7085a05e66328178885b0ca41a682a305a105e61638305068a2eac17682a3054e0e64679874c819f1aac05486bf0d821ab435c804f019e24444a3893906e60de40c9896f10f6003c01e82c706122d9c182839907760f744b187e110321d3c15386f319460bbc17680630bb6023466683e3197623c45648ac314a22bfc4df8a8914de07d466986550b7215d429440cf819e05e41b9896e82f3033c200800b12de0dbc13380f511be236c44d842d1082205c40c814302f2246c6668063184910b61da8763056d10061bb896e85a3120c20040cf819e0df41bf837705a110a62b785dc85a3236c21682c70852319418282d1131a22d45e4442986520d34151842b080312241cc42d1860a0d14120cbab0965033e067837306f2316c43d800f058e210434b8819054e183c2ed82ee819f033c46f88db085a002412082af19460b4442042d397922632168c42d0012237c1578329060a1a5c40b8819068a217448d86f309660e64200826700fa0b44478424185a60b1c5b340cf86de033a095cce1131a10a418a40cf84ce03d446d889b019e04ac018802702f331644208c4505ea1f8440c86f70816183c0a1891b11e22b245618abd14a22bfc5a4899f15122d1c0c385c119b623d2067c8db1136316446f8267108231143f0869710321bdc3b1860f0286246c54783e31756102c218868511e208fc5648ac3157a065c5288aff169226fc5448b4703ee07cc2e088f5008230b2027c0a90d821afc355804f06ee0dcc1b7835d128e099c06788df10821a5c40c834b0ec6090417740cf928e002c06380cf047e09e432188de809f02a436086bf0d56013c1b3836b128e236c0bc810d01a20cb20bcc36706c60dac4a382670ada0ca41538179043e21022b6c7b5085e0c5a027c0a90d7e1b04355804f06f20df44a388df085a00241578329068e2102216c96f1482003c650832d006a0c14216404f81521b042b6837f009d3356632832c809f013c668ccd1054a25bc0074cd199422906086811f001d184630e8860809f05cc308816f0dea016c02782c7001204cc52080dd193e0ca4153884510922f5c48f82f3081623c45648a51133e061c03f8d00908b0b1c4224c9f860a0c9454acbab05e1290602782c7065a0c14422cbab05e515b605486bf0d8215b443d896f001e21140b9496f821a17a243dc11f17d52116004800d058e013c02d82ef054e1a5c3a689631082210c3c089390c1e21ec30e865d09d215122b6c0a90d7e1b045d28c6519320cb4086811f055a003c1638173069e15b44588845073115b62b687b8908b0f4c179480d90ce240a23ec34f069a1a5c153832705de0ab6027896e842f031c1a640a98d5602a436182ad0d7a1ac410b837706e60d744a388db18b2211444d85fb128e210462287e10de6246c3408729157a2d245a388fb11ea116c43488670966186c5d5840b051a2a6420a847d14862902169c42f175621041a284b2842f1aac05486c3055a1af435882d305b6203446f8217001e044438d832d06d603642cf85a10bf62a1631f84e6842f1aac05486c30d621af440688db05a60ab410b836706d60ec4542874d059e210462c821f101217ec0a286f3152a2eac205891b11e201fc5648a51133e10bc5eec18701ba0cb254ac4b305e610ac0468399051a122a542c7af10810ec666a82a3193d085e05486c30d561ac435e880d11be0ab416382170762064c5ee84b3011a0a3424742178d5602a436186b10d7a203446d82ad05b60b4c10b839912d20dfc5ad4969975612242594217858e003435e86b10d860c14457842b069e1a5c1bf891f042d203615682db05a620344a3836703261c6c00782c7150a0e64182896916cd2a1600782c712c60c244b4c29102dd258e16386970e9a0f74027805b05e60f643c043dd99c225a41ee882f864a0bb2406c911055a0b6c169837f06d624f438d800f058e) (ReplayFast.packedGroup 6 0x96c12e81ff040231fe0de83e4958f295452f418d8bd620fc0c684d5158e30a60b0815b001d2bc640389ab15e1309648f86f70e4d2c4631684ce960f0cb42b688da95bb179c2cf856716222b742ed8b0715bd2b6e49e86db0966199e46d88af175519762f285d90bc2159c2ed865c8c4b179430f86d515b514ee52884f70e6d06362cf8625031a17242b3853b0ccd2fde61084f314a12f4604b808b001e159c2ce863b0dc12e7e04b800e9707159c2e884a103292d663418bf710752d261fe868717d22e7a59ecaff107d2cbe10186fd113e08c44ea8a9c965b25c44bf8a97164e286c1fa845103360eaa595c6c9033a213c5e88230964317246454b118b3e14ec5884b1388a60cb2588c59f0c4a159c344850c95ff0bd4179876518fd199e41f854709aa134c268868f0d261736007874d0cbe1df4030453b8b9a17243d8883f0c92134c268853b00a21d3430f87790ccd173e2e78aff160e176428288730b3e16640638033001d2c1e57f85cb0d122e0c2a04aff80b62c1a2e7c7090b9e2bfa583c6890a8d2bce2398af28b231644284850515fe0334007868917092bfe4398d770b3116462ee85911ad12bce100842695d321344654427887e22842134ae78ce62b96433889695c3167c2ef870910e5144e2b285110a2621cc30f874d09ba20fa56fcadd0bc2177c28485050ace003c43984d5107d2b7638488730c3e2b6e268883e95b313542ce883f0b961b8431a854095af1a3c2a441238222048c0074ad58072309232ec5cb0b9e19745c185428d1f1a3c345861e8cbb0164284865d159b134c2a1465d8aca1d342a385430f02134432e861e959716742cf84d10dc12b1e0ca80970116003c2b3859d0a6e177255dcb6917152ade2cf85df0bba198436b43138626251a0c6c18b0319290e3428b589423290c50849a9948626a24f5ca4313d527fe52189fe9367290c4d94a9795762a5a53acabb14e9299655d8a6494b72aec52d49939576264a4d8cabb1361298e5798a62941b2bcc50649e795e6279a4fdcaf313f526ae58989aa944f2c4c513439196260e423c5cb130f152ad65898b1094c32c4c5304a579626295a4f2cb1313c92a965978aa4944b2cbc5124007965e001a559cb2f16592a8e5978b0694ab2cbc52a4a5196562a8a4f6cb2b13d90f4652883d0875729441d540c594a20312012ca510049275652889d48d532b1c3544657958e195a517cac7145d2a065638a8095172b1c54549d3958e274a558caff156125d657f897492b72bfc4ad4aad96422ab2553cb21154d2a4e5908a9294532c845144a1f9642287a4bdcb2112f51d7e59e875e95432cf45504633967a18ca4c3cb3d130d2abe5a48aae95572d245554a9b96922a6a548cb491521288e5a48a228f5b2ba43d64ab195ce1eb2557cae50f591dde5708776955b2b7c3bb4aab95ba1dda3afcad70ebd2aa656d875e954f2b643af474595aa1d12552cacd0e892a8e56587448d532ad43544aa195621aa254fcab30d512a7655b86a895372abc35446579556195a54ccaad0cad2a4e554865695232a9432b4a33954e195a319ca9b0c6528be5508632945b2a7c3194a2b954618ca514ca9d0c65186e54c861a944f2a4c30d4a259522186a213ca33084d288e517842687a328b41e84a2194560f4250fca2907a1285e51383d0875728941d54987943e0eaa4c2ca23075525ee51083aa8723285c1c840c5930e03124bac985018900964bd802492b725d4012400792b6001a1cacb6905460ca40658395062e1d2c1c98193128e31642b688db0b2a2eac0c8823d025200240be82d905e10f7651a83dc92c700344b14c278fa635925c8c93d184d10060658400831b06345c84bd987f630a2509c68514252d6649a8b58859b0b346794a7b926a32da50ccbd902c514f629e8a1892d302f453d4499872e25a20eac49903a9330e1bd8cc29b03123c1a94d7f8136143266ec16f001d043e0878cdc8daf1b5c30f4d7d891e05d44c6416b82d6003a6bdc0050a0535e62b385dc9aef134430f4ce989ca33a40fa4d75837e1bc412e42b7856e0bba6b9c1b904b935c63428d489adf0bcc03181869adb07fc5a349e18cb6150a4e6c40b151d26fe6b38725040207fc55f8ac9167a29444e689e1137e35ae11c825d03c22d1a6b4c6890a81359e11a825b048e272a6b2c4b909222ae42c64ad188f6244c39282df157a21943fe8b4915a1358e0cc82389ac313c42974cd98b1a33642984d5f924e32e637a88f0968f07d40fb81bd0376066c0cc83e49347162c4d1858c92ef244c4bb4b3b90d2225a568cb4711f92b16439859a9433022c04b853b001e042c2cd42df92261a1437b86c30e4a2afc5648abd158a2cf45288b49158e2cec4df8a2d154a2c9446988d1109a213c44f889d0e7632f43a281bf15962b4432b8b2b15e62b8c50c8cb907da11e4272889707a20b7c28f879a9abb102c05682c905e5356e340872a9ab305b40074d57811a0b1c1794d558a0a21f26a9c4d50a853546432889692bb1d14280895d1599353e3b687450f362b2c5958ae29a9b13ac2a14d4b924e1afc3954d49923631ca6a3c13309d6177252ccaf314b129ee0a1813b14f6158a6a2c88311f1350e32c86929a83196438c4d3f822a003a54bca970c3534f642888d29a7712342594d3989ca07dc69bc1bb17c534d62c585510a9e))))) (q (q (q (ReplayFast.packedGroup 6 0xfec3438dbb12f2112c2548a47148a29245268ba1048e30046558ad1070e262c12d825d1be6379a4c5c133029e05240ca8c370f16018c4c581f70206067413183509bcf096c12e820303fe08040dd81bd12d62d1c4b8861b03c2379a6ddc603006e0a1434383fb1b62139c3828955123a11b422384a9148a2924526824717fe30046558ad1070e25e45ba87c30faa36ec12d825d1be237ce10181ff040206f45a389710a4622626ddc705123a11b4099814f0292065461b8bb100c636ec3fd8bb49be31a1c1fd891d08da096c12e8203040206f46178971033a379e3648a2e96eb1c1448e846d07f61a1c2548a47148a29245fd824718022b4416f8ded0c36379c570c1490a2707fc12d44e789ce00dc3018167103206545db8ae10e6a1cc42b385650c92144c5ba4d6b8c061044273c03709ce0a2266bcd67040207fc5238a4514922e841238c011ad5139e06b8cd7006e36c4301895512f20a1448e83fb02a21c1423d844b095229141238c7509cd37be272851f153137b635b8d0299af00dc1ad811d0c063164421821f0e6a335c41f4deb8f861f54617819d0d9208e2617ca97197a30bc5da4de99132305c44b4de787f60e1c4b5806d19d10e1e0cc807903ed0b7e42786c911a500de16f8603006e35a41418683070e00f408d811d01ba36c437b891b11e22afc5608ba115a237645f94de590b2133c52d8b089bb31b0c22982350472080c6dcc1ff17c52b460df84ed10ce2a4a1c3c2df006e35a401e811b023a037430182830d021044190cdb10c062fcc23d891b0dee1b0c2298ad10e4a1f0c3ea8abf157a2e845ff8239046a06640ce81ff12d608ec3fe874485bf00dc08d8d69023a36c437b846d1246111c16f86810e522b2461184a906da0f8c1fd8d5685bf00dc06bc35b023900de30180d717e6376401b832101ae180c14186831b621bdc48b872915862e1c6dc86970e9e1f8455e8bff1592168c13e819500c633c46f08de308e611e450a8c7d141202bc1c384530f860b7a6f1c8fb1b7622740574de187ea377e0cd81f69b7723f447d823b10d222840ce8dbb18f9035e6ec8603006e06546d886f712463754340872915922b0c2d18b8701ae024c4708ddd86da1c6a06bc68100c60fec14781f70db6065c41f859f047e12d406b85310f3212826ecc3210c0636c40a88ddd05061a0c48d8dd89bbb0c840a886031b62248c3408dd88643180c208860306422fcc6d8847b0c060c84340891b006e09f4141819500c61bdc361872515922af42d18bff1b721f8410f88fd11f61d3c4348865113a228411d8745033a31a46ddc3f503ed0c8630184110c0600dc0ca8dd506c22384044828f0db6192201bcdb10c0604cc01b832112361a046dd8dd98dee26fc3944dbb82b236ec43c4dd7946a0bc26ddc603065a3284632803919e715c42ce49bf95922b0c55e8c971922139e5ff84e6864300dc0998db10c0630a40b3801108f60c84141827d0d0626fc4a38bb713af3284158821e937f36c448d82830dee37643928ac9192e096c12e81ff037633cc3c583f508a2262c08189be864300dc614816706c20b6a01bc0371bae36c43018bf30642114c13e43218dee04cc48d86810e522b2464b8ac319222af45ff84e710f2004414185a3157e2fec5d0832108e611e413e86c313ae095c11982350376066c07283e493af11e42398245040607fc4eb83f51b75275e5a381f300da275a190cc970d02246c37b825b04ba35d40dd81bd04fa1b0c101820119e60c844bb44e7900211ec2e085bf11f6096c27784f10a96030435287a90b3a167c2b08da70c7629cc00889ab0e9e139a01bcdd71b62180c491846d02661bdc340872915922b0c6118c97192209ac0fe835b10f2004401b84a907f60fbc1f38c5f040607fc1008dbb98d2286c53b8bb109e217042dd87f50ac100de2238dbb047e00dc41f4dd78c06375c5f98dd7050630a40088167026636c46ec868104fa376e23d86f7122e1c945648c9704ba06f40dd8d7504b6114c5688201040633cc190c97107ea066c1d58321137d3766361827c9baf0d6c0b34dd58c0636c46e9c95118b10ade16a82b69ba302c40034dcf94ca2c5a6e6c4d50b3a15c4370874b0c3a18d428b85409b970a941934dc99b220c9a6e3c19500c6099429781f703ea14c427684f103320f3c2678dc583a626cc52e4db381b20cb26d8cdb3023a36c46dc88171b8220226e1c93f18b137061b08b7c9b7f13b46dec45f08ca31a458c88709b77112422386da9b73180c4214db7981a210a6dac84d078536ce6d8860310860d6c40b4db18c0636be4a08c589a770a8c69d4dad8e16187a6d5ca7513f936a62418604989f2ec46d38bb5113e313a6d3c96b14ee158247fca1b176a21a423c889d11fd13f64d584fd0f1536965e48bd706a5368e5e48bd71319368626886890c3e1c2c39e4d9f80fe1a1c6ca4d9d931a366e0bc834c80af016402b83e09b33151c6cbc00f0a16187a6cac7930a61364e1a683530efa20a2487c06301160224341890e9b231edc2b84d8f8a0a15cc32c85409b1b1fb43f38bb49b1724f446f88db096622b4246885d0e99199e49e86669b1324f46c3cbc9096536162f188f4901b226444783ed1019360e2f284d30b3135de2058d569ad3045c085800e9acb05cc163898c9037208440d874c99e71c945648c97196f) (ReplayFast.packedGroup 6 0x340e25a859c992b2144641c8a1113a3172553cbb118722ed442883a70faa2a9a60fc8430176114c48d86810fc2206434b86f319e204fc3a78de30f162ec420f89c3176a08443e181d896c7180c5b14b93883e084256ac2f505e61df441887b10b3a167c31d8ad4970b01fc1364b7583ee0fb40e981f096c7043c1364b558eb62c42301c03706f2180a597cb870a5d2c7e52c83508c0700dc30189bf024a04440918367058e210c34b82a705de0a5404c4aff858e05bc4c649bf86e600da301c03706e6210c01b83670241130663b85ba856731f44f3829e821f1a0401b82b31b5e246c37b8d49157e2b245618abd15822e841958b8717fe32ac027810f0c061e6404083630a6214bc27589bf01ba04940918187007a04cc0a18135183e20644a385dd0bc2152c38c864715fe130401184bf04622cbc1248a250476297c3b8850295ff001c39b8a5f14a6140c39f88651622223a4dfc6030f3200dc34082b31b5e35245618b87010214c425a836319221bdc2ce854b10861f845f7881891ff001c4f748778f1e226442dcbb514b62c42301c10f0d0200dc1598daf1a922b2419586030d7a037409188431032050c43b8d768d7b04844214603821e00dc34082b31b5e352455e8bff15920cac64b86f71236050423d8d0b04ba180c06e81250246061c0ff803d00fe01d461b89af10861f8447e886910ce0742301c681056636bc01b8141021e352437b891b137e210c5be821e821f00dc0278681056636bc6a48abd17fe2b0c6488ac906562afc5fd8ba10dee246c087450b89da3292155c7d505bd043e01b836f06ba31644a388430fc2206434b8ba5028617042df874f09da13c4277854b0c06061c031807f00ea142c2058d770b3a0bd4179810f00620aac51a8453024e0e6413182390162105461b8bb111fe069c1a8460381c203b418d831f189e1ea4468450b80c601fc2058afe89cf210c17a82a7043d0ace01b8681126a0acc6398ac915862af464b8c9117fe139c1b3884308da1bdc49a87e110321a5c64088fb028616fc3a7826b0d4a1ea44d58425166222a2273c0370566254462d42b3806e0d9c603411b8ace177a06bc65310e100de01b8b99006e180c06b827104ca2f046d884e718b2254435e8117021604746b4811b031e0ee41598843174a1a5c28684d30a861d9c285885b0d251af601b860301ae09c42738163032a022c05180971bba003a273c0d7006e180c1ad811d06c20b6c0518c3f03290e5e28484e6862b1aac41f40d7806e035c5cc42dd8de61ca207bc0f71ac5035e01b827105ba035c08e836d023700dc0b18d69023a042c08b811b1782128416383b904fe26341a68ba5062a0e5c20682f281af035c16e468b833a1af411c42dd8c0600dc5b186811b62246c5e082dd02c606540318265163e1a2c379872915922b0c56085a3170e32ac0fb819d1baa2d543cc85311486225c3ad8dc696ab058c0c984a104fe2d545c54b1f806e180c16e816304ca06540318bc116c61a046d8891b088e1a2c379872915922b0c61185a3170e12a45c983871bc207dc233836d143606742508a5b190a02c4641468b8c06104416ec6031b6200dc1ad82dd0d022d8c132846b1782246c37988010e520d845648ac3157a308c2d18b8717fe12a41c388fd086e110c434886705b6286c61f89b114b6065403181f503ee074c0ce8c9485bb180c4218dc1043d07663578d02831b228447c4037831a0a240c680370c06076462c82dd021635a4045873917a10c863fd8c8085bb0634301803703b2316439a832083b3035c01b81d906c2028a0ecc603006e06340ca8c590e6a1ce441f859f170a13440698d98831b00dc6d886030dee246c16e8c590d16251c0c680dd0236045c08e8d690d8621e4229803d01160a0c3428725157e2b045d08239046a37640cc819b040207fc32381bf10ce2ec450d8a9307760fb423c8a1f09d6076458f418d8d16180c01b82dd18b2251c6d8891b0dee0c840c686ab050609f4342872515922af42d18bff16ea018c04580a3012e003c1fe884301622d1c3f084731ad7228447d4b75832a21e40af81591b991a2e01b82dd0d16046c0858d69051e2dd265dc2b919c12f464218ba50a192dd6045860310862e94347850c8d1736c4301803705ba31644a883210db60ef414780a10d162cf60ca8ad9970a21e2190c60316f61f6a16ecad905062b6416e8d69007a046c08e80dd0d0a0c8256cc0d705b9139e566821e85bb139c1418ad91b6200dc273818d100205443018bf30d0a11ec48d86f70d861c94564897d192e168c12d820103fe2cf462c84b1065a0bdc19d82b905ba028c17942dd87fa0b745a34b3d88f61bdc48d86850d861c945648c9704ba06ec6ba8abf1742376c07b8dd895b3139c13e418d8c06063462c827d128e2f440ca8ad91851139e6d880370c06139c14780a1032a374c1ad836110862cf41de868b065a32843d98cda967b210c2cf80d3176614340fc8b3c95a326cc59b44e78c06139c6ea86db0b3e0d6c19687b71975262e107850114c62712273c0371b62180c0c68c5912a2189436d8505051e028434581950a8213546144037806e0a2401b8db10c06139c06e811b023a0a146b589790e0a111c48e846d07f612a4524868715a232ac5238ba116ea098c6f544e79b62247423680370c0625542738705050a)) (q (ReplayFast.packedGroup 6 0x2b2456185a3170e07d4678804911fe0b0a249c3b704da038415580dd065a32841e5851d07fa099c34089bd180a07dc11685b2879700dc1b18947072a0a9c68784b3175610bc46d88d70daa2182155c3b704da03844a3810f10661a0401b8493091e099c25983e30a3a1e6402782ab03ee07d41c3819d0b662b2456189f706562e1c0c385310c9e04fc09c8c3712d626bc52e81d3099e0f2c3ae82e48b67251c1f98d5a8557300456082ab0e45147638d8aa705b63372249c3b704da03844a3810f10661a0401b804f028a061c4cb89951332266c5d08a03180231b456187230de61bb4373849304ce12cc6f083e303ee07d41c3819d144e308430d8a3714a6321427885b312d6334c1c783c70796115c19d80bf04690ede070810f10661a0401b8927009e1cac55f8ac315822fec5c38cab0f86307c06e826d076e099c06f851d0f320ff4297878f09e22d2228ec48f106633c41c1851d141228440b7816914aa001c00784f1054a14bc6428a050f1a213c16f88cf0f3e1d126c5c8a1119d35de0078099054a0bd260fc7c3006e249c340804f0e562b046558ac3170e2b2419585a301c2043c4198187026604fc09c826d04ce2a9c3cc83fd0f1e0e1c5a4ca3116912a9e247851d02460b1c6cd8afe8f8700dc4938681009e1cac55e8bff15863244564832b0b4603840878833028a0d8c0c380dd154e09b413380eb01be1f0c27885c10fc220045bac94110811f0e1338037028a1f0c4a08ca116c70a9c5b54adb87c612ca3e1cc371bc220042e085bf09da1f0c35188fb08ee11c463e4aa7806e0d8c07089270d02013c3958ac90656043c4198145030e03745b48ac3170e32442d186f30dda1b9c4a0826d04ce03ac06f87c309e214a425a88410fc220242de82a70ece152c42f863d0b411f0e4b58c370c3626bc0ce8b748a3b048455d43b781d6099a155c6f3105d038601b8373006e03841db828d006e043c41983b702861bd407080f10d02180c553808100d201d420582ab128e013c3918ac9157a325c5ff84b31792246c24c84b308b6120c12d8399040607fc100839b12d62ec450d8b3710d223f447c87f511510aae37a8681124e114c3618127157e2b0c5608ba117f6324411c823504c607fc15585c10b761e9c6d342ab92d6114c28e851f09de13b4155861b0f860b7a553c1430d02061c4cd8ac31a9220be4a08c448b2b362c218c7470c850ede01b836f006e043c41980e101e209b456d89470c060edc1f9c91b18890ede08788330c06123c01b80e101e209b456d894700fe307c4788ac9157a168c1958bff030e04fc09c83f3076e31121f9c10f106600dc07080f104da01fc564832b030e04e409f86810b462b0c5c38adb128e180c24784b307c607dc1c3819d12d6297464243b78d0237842db84b307c62eac0fa8387082a30dc63e8869078e23f2093c927172d03b642883f281c300dc1b7860301c2246c493882e81c300dc13c807f0c06099c087883302861bd4093868111e22afc5648ac31582013c5fd8c970b460cac5c38cab030e33c407080ed02020c6c18f81bb12d6297455383b70b2a234c4ab884f109a133c4c143b78db6126446f88db076e12cc1f18bab03ee10c40cb823e876f116c241825b073207f41db823e954f25044a385958dea1a043948ac3170e2b241958abf17f6050c0c38cf1009e0c6c18f80ed11a62344427884d113a1cec5da84ed14b63212093c03706e600dc0938aa7051a00dc1b78603091e00dc087883301ba049c5538adb128e01fc2ca8681183e35dc48d88f115922b042d1832b195637840c3813f027212cc46f83e31756212c1c3841516c6224a6bbc6671b11307e3798c4495b701fc340892708a61b0c6ad8abf15922b0c5d08bfb06562e1c345823501ee061c678813f027225ac52e8c8509da186c35388cf11a221343e18744954f180c01b812700fe043c06e883306de099c0a1818713362b0c6b88d5f105f2f2456d4127806e0dbc301810f0b2a03744198681006e102c13686f5028609e4093882f157e2b245618abd1742280464b832b19222ffc0c3804f00d201d455384990966236c6c4845b0906226c48d825b073223e40ff820107362d8e43483e4954f00dc03a806900c6043c41986f501ba114c131823503fe2d8c42042ab9762114c5da82ab154d2d8e41980370fc22fbc17a8da7052e1f0c3d58322905f1c8c6a486c31b11049e205883d024e031c06584af06a5049e04c812700620bd2301c35d006d0fce1f98898821f00dc0878603105e02046bb8c1f16c6099c62c83fd0f321a044a089470de61ca45648ac31582168c5c38cab070e07d42978ae70f1e225c5a4804b10d237126bbc91118b1307e01b882f06c6104256ac4e1001d1c4e389861e905f180c62c84b116c600dc03f8603183e36bc48d8681021e20bc35e804f0e562b242d182671bc22af45ff884315aa1f840ef82db065a003c3d9803d1b3235dc18b80eb01be1bcc20a8bb1143621a423b88fc905f00dc03f80dd024636642478c59058e05bc258882f0699366601b804f0e562b241958187028a31642588d779086139c10f8053054e0bb256ac84315aa139a60fc603006e043c5c280370c0636bc48d804f0d021cac55e8bff15862e1c564832b0b462afc5fd8ba106ba31644a3810f04ce03c422982350472061c5b18199183d) (q (ReplayFast.packedGroup 6 0x8d411c8abd17fe2b0c6488ac9065617ec3f0869709a6180c0a1826d01ee1a2c0cd823b083e11da301c1870b82018c6a64477828604fc09c8c37138a31f410888690597227c47a41139396091c12b40cf81c2023e0478037003617ec1b38bf2811f180c00d85fb10861da43d980cf003617ec0478801006e05143798603009e245c3938ac3192217042758c590ed22ecc42187b30ef2018c2a184d1096a151c08980430b7e2af45ff8ac9192e2afc5d08ac112a21ebc3ce89cd00fa01c434986470dc2167c06e812317ba0ae4165832905460e6420a847701821a946d34477808620041188b2b03d2066c0f08477113e156447d8c3713e911de4b28c2d08ee287a5eec801028a1bcc48b8727158632442e084eb02262b046558c1f05e621943b683e3112d2736301832d003617ec3018c59006e04440918363072e273416582a3073212bc136843303fa342a3bcc1450de6245c3938ac906562f723b4c08f0c06006c2fd884318b200dc02788310ed21de43bd877d12a2051437989170e4e2b2464b8c1f024a0d8c1968b6909620bcc2ed830b073212bc13383e108f635ca60fc6f31002051448b8727158632442df85c1183e152c03180430226150c2a384b509a21a3c03886930c8e1b84280859f14be0374003855901822cac5124c8594ce140260fc6f31002051448b8727158632442df854b15920cac0c380dd15950e5e0568d26811f006c30185fb1086087c2698037011e159c2e4854306c6176a047c21f09a617ec6c1859d024614241cb808f0a7e0ab431a8d43183d31be2d18a2a983f1674631850902452e1623d88fc839702bc5a481cb18f92d26057873b18fa2c8643488f8960f277c5a84aa7815e2ed41a88209176129564288c5c940b2fb44d081ae9407233c473888e8fab21343ea88d2811f17ec047839693eb11dc63e49b98bb617242a148ff89a6360c41f8b210ace176a422c305065920ce13f8b8a8fbb04cc0a1827f13191476650876519e5122617b832c87e3227c6f68757119d08762898560821f0fc46ef40e19066104200dc03700360de4244821d003600dc070810f00fe0a4428e464f864a0bba28ec71b04e60894163816f0a39043e10e801b126a00dc070810f10661a0432786f502861ca4564832b030e037411247c3860e0262327c489043a006c07080370e3609cc11282c702de0a5428e45b38c0a0e6228ec09905de293c192827f0699122600d803706f20384092821d04490eb60038bb1135a286c0e888a106ab219c47c419f8046067c29484ed137108961968ca104e6319418282a3054e0892139c2db0e36003a10ec01b013f0d9c01b401b806e006c03f80810816018c070821d04e6027c06e82ab85b61c6c196800f060a2112139c94705b61264259871b001e120c163839905460bc204fc0e1006e006c040821d04e601d4034810f10661a0404f86c3024e1bd40a18abf15920e0c5d08c971412001c0ff825b046a095c1e3843f08a22852139c125081d087601b801b00fe020403a806901c2043c4198681043a00dc0a2804f0816251c136839509661bd413c845b091a1c8c48d880115922b0c55e8c9719222ffc12d8bef11f6080c0ff851c843b00dc070804f003601fc040840b00ea018c0878833124e356c5648ac3157a325c6488bff013e09e410e89411a760bd210ec3ad03fe342a04fc037170a006e070810f10661a0401b82ab0dea050c00d894706aa2b242d1832b030e03741968ca104e61c6c6328305080212cc1f1809f051a07dc36d8197043910065e4848916ca0ed41cc4273806e043c41982ab02861a0407086f500360d54564832b030e037455e8bff1586324464b894706c609cc1ca85b3051a328419689470db6100458345b3806e043c41981430dea09e420580eb0966116c246825b123620041018bef0b8223ec278851d8f52369a1aac037020b013c391401b806e043c41982ab02861bd40708681124e1ca40278abf15922b0c55e8ac117f6325c2d1832b19222e1c655818719e2006c082810118ae06ec0df84930f320ff429881f70f1e226400f82210c5e2c4452983550e6e308406b80b9113e2a6a249c0dd0706282420780eb01be001a207cb6907d725bc650887b065a0a9c00783b798ca0c14112c963073104164198cf1006e050c08287990a5e14c427684f1003e09e406f80070f1630dc4d68b0f15da0edc12b8203044a0d4416f884f097a1f74467889d07850ede0e883eb079e225a082ccf10706282413c80eb01be001c278852f0b8216ec3c687a71549006e01b810f10660aac0a186f50d02249c3948ac90656061c06e8abd17fe2b0c5c38c910b46325c560804f01c20d8c5b483b7020206ec139828d00360412139c143017202d45f7833704b5041663781048037006c00f81f70a62332c4c18a2907c6221420784b312822004139440f88b6123440088fc876f00dc08788330556050c37a8681124e1ca4564832b030e0374070836316d22b0c55e8bff1922325c205827901d6037c1db83ad128212ca1e5ccbf0b81035e44b80d70a5d0eb60a186f51002342c23d83ac876f050c22d848d04b620041d6c20317de170447d84f1113a369a155c0e1021e20cc3408037076e251c13682ab01ba0cb465082970796123c28e826709661e641fe80eb01be0eb420783bb092627d4172804f0b66) (ReplayFast.packedGroup 6 0xdf413840279baa123c013885d060e003c0bc8afe90bb009c247834d1b0228d416482c7001e00bc3a687af19322dba017c2a70651009e1528329091e0a9465080271bbe28d46f3802f060a31941a083990e9a21746a34ddf993e0d326eac16f02d2003c6ea8dde9bcf0b241774ddf854a32841948027067e327a6eec793151d37561be81629a8f20cc5d58644998b06ec5c646e38cfe06c231dccc50c761a0400d89110d56251c3718ddf00fe356c55f8ac915862f141958c91170e10443798cf11baa099c0a18d47030e037435e4dd58fb203d40c3813f1a39351e3cc808111aa14bc6788187097612e425b84f117fa038c5d887f51769344e0c38d470a5d33161b3863b0d02006c48886ab1bbe01fc6ad8ac915860cac6488b871baa1bcc0a288010b7e170467881870a9e15442bb84f101de332c5c6495f92be2ea246ac799010214c245bccc505d918ee00d8ddd0c76254446a837310861a5c689896f06f20a9c2ed88b69a270de4153832919421d9c1838033025122de194881386820bba31dcddd0036251c45b8ddf1b9a104442188130c76344a6efc01b128e1b8c13c4cdd82d233726eec3670036244435589470dc63754133898b90020514379847b0e4e2b245618abd192e32445ff8a6d04b62fbc2e0847111fa1954025854d0aa221944c54dd59baa210a656c721195a1e3a6edc84f152d37665da8a5b0999375600d89470dc6244435587e1043e1d3c6ea86f7028211ec3938ac9157a25f464b832b17fe096c12e88fb047623f4238889d113e1854432886913562a944e189ad13de083c00280e3017e07440c3833b00fa0b026eac6e304cd373e28480910a8d373631a86929b8f03ac6b149c993921d12072c0e503fe08d20b5c17102d5371635b8acb8dfa2b2a6e0c5031b9e21c26ddcaa310b136c631883a918f5366e0118c389b33066461b4d8398f6081461c4d7f924e356a6bcc84f078535ce332865f0a7d334e3ff80ae93c327842a445c78b3a171c29f4b9f921a198c4854b6f96de0e6255bc08b173d143e0e98cd3135a068400344df94ea2ed226ec50f0c3e137c26e8cf5001d27362ce89cd156d35ae0b9800e965f2cbc5614acb913e080c5504ab795962ada6acc63d0ecd34ee2b3859d0c7718ec30f4ad582da35e2288c08318bd143e287851115aa1d32693c865015d33f6450889f120533ae44f88f888e311c46b54ce38d1e35fa338c4ed0ce214ba65bc20108de096a161c86510d20b0a654c07517611c2e38586891a25321e489823b11f623f464086c9114221a43a28239034e31a261ac13d026e30da5e8c89911261e144384bb384ba06ec65b4ac783ea07c41cf819918d2286c30d84fb176117fe56385028b6b22743fa88fa844b19bc57240e1909e19ec44c409f89da219c2e088fd15162d4204dc23b0ffa2ed201bc84f0c65006e00d85ff006e3162028c691015a151a01bc0370136006c4a5836700a2089401b801b06f2252a028c0370036252c028893f128a026c2ff80dd024a04440918bd1013e0384421891108960de40a1870508da1f8434b874f0e6a0fec34385b50952321c3138cd68e6b0264163821b854e0bba028c01b04d2027c00d894b013600dc02883790449014600d894b128a027c39a8bb3006e24fc488809b0bfe0374088812302de2f440708379058e0c2442187e10d2e1d3c56f82a705de01443868c1f0ece12d42da845b04c2181410d45b58d0e01fc22583fb095229145248a4b17fe3004636899b19e214a40c385b51bc5307e654885e81c3027c0704bdd87a610325e8c09f003617fc39c8bd109a61f6a5e8c09b0246044400d85ff17a2015429f409f8036027c4a5473580361cd23d1c89d0f4623425eac4d30a7d2ece00d826e95bf137428e4ad785ee33820e0c96b038231a24fac897113223b4427884d169126fe3c68bd48ed3233443f88f48bf70bbc17a83d505b1173e44e88d08b331e2c61a83908b23227447d451d907e1664066857088ef173c2c88ade83871c2430f409b937e006c2ff808f9296316200dc08f0136205c00d8ce2819f05d467e40a79842070c39b409b806e023c00d85fb18b20d9c4a0408f803617ec0478c59014e251c4888037019e210c37987e10d2e2e94269809b11e22b0c64889f506e611dc2ce871b0ae111de08884768137006c04780a70bf6210c34b84d318b200dc4a38ad701360dcc38d447786f2176a02cc35300b20d3a053c477019e1bcc01b801b0bf6023c62c89511222210c3f08697174a1d3c269876911e22afc5648ac3157a2e842d1832b19222ffc4fa8bdd014e2ecc092851c976717ec37989f50d0a1b0c5d94bdd8bf61af408885da9767018c6f085fb07fa07dc0fa8199033a08ec1e380a719e603740918603007a04e461b8c7d087e2cae20f8234814f002c00680a693eb150c2a484eb0cb616e4349854b0c6a16623b4c01b0ed21c6c04d4769803617ec421869709a61f8401b8c59122233ac394876904d9273626a877982e6356223bc01b0bf6210c06786f3003617ec0478c5912221a5c26984770e4e1ca447886ab19d6166441f80cd013511de00d85fb011e31644a880cf08ee1a5c26980370de61f84133876995863244564832b02862fbc2a5859d01ba180a23bc0cf006e006c2fd808f18b2254448888430d86114c3798727157e2fec3ea80f11742)))) (q (q (ReplayFast.packedGroup 6 0x72c4a3820b10d211e447c889b116908de0368b468417006c0d0827d0396251c3b1820b0506259c48d868512ca2b242d18389070e2b046558ac3157e2f145d087a50d82225421d88b5113608dc42588df0dbe188456583cb0bee2edc3f0881908f623ea1e5ccab044a2e1c5e2801b07962d7c3eb87c5194e381c5508c2e959721fc42087e111e908de00d88931132219c3c68c59108217dc3f083cb16be23ec3e284730e8a31a44b5819b089a07fc11b48b58036218646b88db0c7a1b7a21dc9470876235c1da884b0652328444c8109022a1e640078c59108233fc25085f70f66348c418443b8876251c5ae832c8ec7037407e8ca1065a0ed421dc42f0f6a22d21dac8d711b60ed43b188608713072c4a38aea84170a0c1f181cb128e082c22d84b284170fd41f6801b12ce068448d827d041625945648c970396251c1c481e30332096412e856b029e38321c4c3ed07ea259c0d0891b04fa006c36087a50396082c4b28abf17422b2464b8389072228dc50d85a3128e10ec565825d03e200fc2b5807915d52b2e10183f507da246c4b28abf0d8206fc0dd856b152e1314319884b1106235c44d88f8887708cc11880fd08ad0e261f18947082a0804239825903c608cc118843b083a037425988fb19420cb46218c650801072e4b381a104fa1e9400d86c1123622540e5820b12ca2afc5648ba1192e0a0c1f683f507123824634820108e610fc11981e304b10e2600d8bfb07da2b2c1fa83fd192a10fc63e8a0d07112b2e3ec8453192927d66348e088f4b006c360891b16a2301410587248397259c44a81a104fa072c105c6850505072e0e5801b0d82246c4b28abf15922b045fd8c971956082c3a78491109a1f4c22888931132232c421886710d21d544738cfd0d2e087c01b81510446096a105cbfb1742006c10589f50f4a224c43488430fc223ec11d88a118d211440d38c950472160401b47a5909e0cbc11d420b97f6006c7048745113a232c427820b0c36219c47a832f8fc2210a105c5531595072e00d86c1123618242fb8d2b0d022afc5618abd15822fec5ff8cab137e072c70487451c2222742a787f50f46106447a88cb1596219c4348970839726fc5ff8bfb13ea1e9419781cb11f221a41058c69087e233a0e5c8a111c6072a197c45110a20cba4fac47908e631a42288851119e239c44947a591f623f411d88a110d212dc63481a7006d082e43f884d109e238c4338bff0fea329c4fa8c1704162a6a0e5cbff11f223f43d28893137e213c5a481cb1bfd2ac644e87c1156138467048745113a2ac62a787f51561383e3fb823a992b12444688c9511a5310e3f088011885320e4348c829c0f07fc1018bb1186e2ed425c852709da2f8c1a88853145132d61fa83ed03d238520d0c94110820a0c404874f1b5e17dc40b81510fc22504575868112ce225400d8e1115922b0c56085a319222e1c1e585bf17fa15442a786b9096e1d144b581a100f228a44c181f692cf1bdc37a8df31282310a44ac8950505259636087248ffb1ff45c248958e861cfc00d8685112a24444a389410d7e1bdc4328725157e2b0c55e8ac1174232445ff8cab12ce1fec70388fd11ea1e1c3c28d4f08f211cc44f80a30c121704099824f0492065454880dd12ca09f24b3cbff10ca259c3f08b851031225644a86f51be6310e2fb8bb6912b225400d86bf1c1e2bac6bf8ac3170e324462186851c2e1dbc3b9886b0a4e14bc0368daf196a17da70bc89500361afc7078aeb1afe2b0c5c38c91157a310c493868519660f8c6d785f709de0f2c678852703ca2a4465a87ff1b0d38562b58232996b17042dc81491969383e621892700361afc34286f70e4a2af45608cab1c1a381e5ff88650dee249c34287fb12c223d423c8473113e25fc27c8e0698871e1457548958d0a383437a889512361fec43288f1157a2b045ff8cab1c2a258244ace0f1c1a1bd43428e1715d6310c3c288d711b6212c3558723158232ac44a8bd91c323102621ce0d15d613bc34289070f0e32fc6214e1983223282621c6f51885385e70686f50d0a218c3b78e169c1f1a1470686f51c1e218c3b788651c2f1dcc3b58e17120e310e62c88410c12205c04181511885385e37a88db0d561c8c5618c910b8205445e488171215383e70686f50d0a383c48d87fb11e22af45608bff195623f470ac8f508b6226c25988d707c6212c4494e0f9c1e383437a801b0d0a310413e86090d8203f43c28723157e2b0c5608ba1170e0f2c6558cf100f2241c46b884b112a07a41fa83ed1c2715ac1184907915e2eac25989071081384639186c104f9383e70686f50f0e0ff4659891b10820d6440b4cb38d0a32cc4784e0d8bee3162705c89b11ad38263e987c10e89381e0df8a90879732441e54e05887608d2700c2351c0208e21e5c4f1029e0f2a701c13501c6061a238c4731435052e400847118fa30dc0a585510b7d38061cf856a9bff19bc2768dfd90ce2a426fdc46d08d6058a69fc1091a7d37e65d08bc50472161c25b81ae9bef13b42dd40bf884602fc1f24df588d2054412d4df38dee1bd46064dab8f56158c6d583029be304d461b4b9f92162e7c43e4deb8fe21fbc0ba42dd923e0b7229cc5390b3d377e0b4800e9bab06742664d478a12003a47fc5e511fd218631e886096df01940388bb0804f09c41bb802710bb) (ReplayFast.packedGroup 6 0x19d425b820b00fe09e2105c187132e26644cd8bc518da2b0c2c3858d0a5214c439187a10ea21db437a8bb514ea29946bd8562835f006c0e481050d7206bc4a0805d034201cc33c820b0e462b24561832b19220d740c38cc100c601f4032876310820f8c5d587e1101220542e0874f054e153c6a7895d065232843b9842f047a32cc49388da841706bc10541c98de207241ce86f1035e250402e81a100362b24561832b192e32440c3827918b201fc0328071037e35d42f78257066e21045f785c1101203042a784f90e9e2e320e4c04f034104160d789410342006c0e48073049a041403f806500e236bc2f7884110121d3c170835114b230dc2668551102a2a1c5e2804f0b0d0b8600d86ad0a9a1c8c63b8814820b09340e481a1030e266c5618104849b06bc3d241dd87d234ba0e4c05d0d0a09e20d7c1a106c606bc4cd8ac300ba35c413c41af835e01740d0835d030e09e402e80630342006c03f81c905e6019c15c8d71100211ec37b8ac91586325c4be8c911a1635d419d8bef0846345a0e4c47b0dee017400d81a1175635c420a8ac915862af464b8c9117fe342c6ba81c71002345c5f741c78bde210c5f987e1043e1d3c11d41af88f61bdc02e81a10036188430b86b900e619e43918abf15922b0c5e2832b192e25f4648835d030e342c031807f00fa01c443d81af1756246c20a8847016203040078587096a09344c585ef19f106be0c3807d00fe01c4031835d08f6006c17a82f3054e0ae427480671002180c5f7833b172a108c423407380ba09e2033c5ef09cd01760e381af00e6017444a86f70342006c07986c108662afc5648ac117420cac655818700ce0b8c170891b0cee226444b88570c6221a470941c783ba071c0d041af83ba06840d781c7828219320d7c1af00e6017444a86f70342006c07986c108662afc5648ac117420cac6558231030e07fc101806705c20b8c61b8351123619b457241af80e6225437b843b03420f2c3fe81af035211c44d2866b04ba096c0ff8201187207240e347fd912a1bdc00d86c1048e2af4219447188f211c2335c13b1be10f2e0ee807300ba225437b81a1003603cc36083a307520e7c1b1891b0e4e2afc5648ac117420cac655823503fe080c1e5864d8286184640c81fa8797061c03382e3186e224444c864d06a10e76336872283bb01740d0836f03b9071e0d78c7b134226941018bed08f2096412d81c71be1077602e81a1010201cc44a86f70876006c07986c106c6077455f8ac915862af45608ba106562e1c5ff8cab030e06dc7018143186e001c51c8a5f15de184432083cb0402080c124824306a21ff411c839d0ad6115c4378917152223f447c84f310090e761ce866a8ffb30e41cf866b92361e6411246418c2a12dc5d44611986e19ac33a835104060f2e11a8231074630e20eec01b0d821a04391407380ba225437b81a100361b0403984bb03b3246c0ec8c890e4d01ce0ee894700ba068403988950dee006c07986c10796266c561843392361c9a1e5c187028633020eec05d034201cc44a86f7003603cc36089170e4e2b24561832b170e061c1b18143103207740fdc5ef1085077600d84bb03b31a0446a405f897614c202ec01b03421b0444a86f71062245c3938ac906562afc5fd8bc5174210ec079805d036e07740c3807503b21f64229805f047208d446986151a3507660d0805d003603cc36088950dee20c448b872715920cac0ee818700ea10ec20581d905e60ae417a81b7158632444be8c97054a07ec23d8cb71a1607fc3c589f907961f845ba833b17de153c18043cb8342006c07986c1112a1bdc41889170e4e2b24195805d036e07740c38075192e342c0ff896b14ee080c23d8abd17fe2afc5e288430c1e0f2c70488650ff90f2e2c6858b097212dc707856283f7102c6ab8383001e374450441dd8876102c0ec82f5052e0bcc41888950342006c0998141028607ec40c8a3505462edc5c541d98036068436088950dee20c448b872715920cac55f8bfb178a28045d0843b01e6018c04c8187026605040a1881903ba0e5c3ec845303f6162c0ec823911a200841e54397860e0ca20fdc14302821b0437b89170e4e2afc5fd8bc514022e8407989650fb2114c2c581d916ba0c8a0eec29705d2338417b83070fb2114c19141b7827601a40c3405f8fb2114c6f6858d0472234c25d8db080bb10ec205801b015a0e5c17a843300ba187c0db8039006a151433281fa80bb02b430e805f0c8218440fd805d03b906de30f81b703f619946178544836f0ecc0db4c2f8eca13a202fc5490a8a17bc3bf805f0a2d10ce21d868e861b0c342194bb789060e62418c01b03421b0444a86f712361c9c564832b128e10ec20580f3108231645ba860f015a0e5c17a877d176e20c43d783b4976f0d242594b759032087c0a0835d030e0a9c565c06305e9225621d81a112822254565840b16ea2504666876296eb0d746224b5d818636aa565c1a106c620ba4b3c6f50e4d25961008e04912b250444a88b5981a210244ac8950342006c3078dae912b250421d81a1003603cc3608c590bde1bd40a1872315920cac0c380631282210440b835d06c6102c3b147a59be62dd23b1c84105ea0a9c404443b851a06821e5c7a912d10e262f78bb684171bd42f78dae839731941a941a192ce068448d827d0f4a)) (q (ReplayFast.packedGroup 6 0x295c4e142c38d1217bc0fd8505012e0b0c2a441fb8bde002c0fd8819043e136c2a185db06c6025a161c4d90c3d0a4e1498034856b151c016853e847f00d4024836106f20db408a8ca105622d6a0fecaa3161d01ee08c832c809307f437a801b006a0fe41b683610102244402486bf12a21c9c40b8ac915862b0463589f7184632445c38cab0f321a04076889700f612a422584390232328414b823f079a1444172423f8f32244450a8b0f0a22072203dc79900de0fe444b846508be285450d8b0f039201ec5d88551029216fc2dd876f1b7d072667880d680df01bc6b0404983fa1bd400d803507f20204488893908da01242548a4d180a0722024c035127211b40c981fd0dea0fe41b683610102244411f813310f20454650832d052e0d0c1a38305067e0e641dd8c6b0f321a043948ac91582325c4fb8cab1432097411288971132106c0dc8863074a28541f089ad08260744037804905c908fe01a893908da07f437a836d06c20204488801b047e182442187e10d2e1d3c15a811912de2adc0ca42b58d82110c21b872715862af46488bff064223f44338869142a31a452f87450a9e09362dc85bf008e140211fc93903fa1bd400d803507f20db41b0808112221e643408729157e2b245618ac1178a27dc5c38cab044a226444b83a510d208fc3608437142a2fb450d89ad160a08f425b8531010601ec03781d10ad6318211fc7991272006c08c8511194214bc298829709e212dc25c82e510b20b0c4f68b04847b216454b875b0eae15342c2420b8e92319466a8329022a0ad20fec03501020d8456941d9860a0e620e4c72711e21b0462f41b58a12068e2a185470c6e1a4c32c851883430cbc47d4105837a0962054c44b18bd02061bc803480e7111450d405d81c62ec201ac1a1006a05040a188190152068401a81410286206400d80730f821f4c0fd884100ba0684040801b0d7e00d409a813b1222250437b872715862af45608b8717fe32ac3cc868103b214bc07684b709762ec45da84710ee208ea039c1a1006a05040a1881900ba006c0398911128207ec35f86f70e4e2b046558abd17fe2afc5e2813502761e6434081d909762ec407684710302041205fc851113101760d080350282050c40c81350276017400d80bf105e1bdc0398911128e1afc36e8abf157a2f145fd8bff108617bc0d18d65036a1f642c68105097611e42398bb11436113c69e41b59482103a0d1c1430282206442185ef128e244441780bf0036116c25682d1020a1f6420782a314820b1c176410599de04d409d858d0b1612dc25d823b17621e9c5da896910ca33aa039c035034205040a18819108100d601a810500e6251c24c81a31792205c2188907173d068e01a810500ba01cc4a38c5904f2068405f801b0dee35c448d8ac915862af41958c9117fe061c03f806500e217bc5ad88410e9e1f845f785c1172a15342a784fd12d61d14598886511ea23f421088a880e7017413c8035105e00d403982d100361afc0d0805d020a02fc37b86dd157e2b245618bc5065632440c3806300fe068c3ec858d096a06d42a1884309d61f842e08818836b1a1400d86bf0dee1b7455f8bc50b162b24195818700e2019403f8ac119562b0c6488c97122e17bc5ca854d0a9e2ec40da8de903ca0fd4238825c836b006c2c5854f0b1a1d5469a8d4f0ff617020d1c40f14820b1c64f847c817f006c06e80f5081d01ce00d8105006a068420280730d0a352c564832b017e12cc4a086f7036a018c0c381a3038f06ec08041b5820a101401a80bf0966250437b801b034201cc3428d4b1592325c195839b036a097423881c70202061a0e3c06500e22ec417982f501622db20dac105080a00d405f84b31282006c0d080730d0a352c564832b157e2fec1cd86bf037a06ec0df81a300e20bcc17a82c705460aa43ec800f12ee02c421e83e4817f006c0d08035020a017403986851a962b2464b832b157e2f14500840507361afc22d8bc90dee096c12e81bd0376068c031807f00e202fc17982f5058e0d2414b82a30552210c07a87d9001e17bc2c583230162153420d88468347006c0c380f50925041602e81a1003604140da8911128e25040d1807d04f1068e36e8ac90656061c70180ef04f22b2464b85a3157e2fec34283fd020207dc0dd82211762096c23881a310a20e8c6678ce8836b06d40d0803500ba09e4082801b18b221042f787e1102e01f46b8868507fa2b24561832b0b46325c64881871c0607d40fb8bef01de06ec110854d1762096c67481a308e106d601a81a1035f006c62c88410c1e2062082c6f70f4900d60d0836300e600d4341810501ba068400d80f51942013c15381af0dee1c8c56481a10036041407a804f00e600d434180dd19420a9c0d786f70e462af45ff8ac3170e324403f89c108f6038c07785a3192e342c12e8d75044206ec0fb8bb1000e297c0da8911128e0fd450d814b12bd06d600d8c591082183c10f41af92822daa01ac1a10036041407a80dd194200d44a0836316c500d603981a10036041407a805d01ba32840278035035e200423d86f71ae2246c4c58abd076a2ffc699403588f61bdc02e8ca1034217bc660863b1ae22b2455e8c9717fe342c0fe823f076600d40da8621038d06be02e81a1003624444c58946820b01740d0801b0392041430b86b9035e) (q (ReplayFast.packedGroup 6 0xaec0df86730ca218dc4a1870310ce1864079801b01ba03c401c89250ec21e941108201111a07cc4db89bd17f62c942e788931bd221344dc42bb8ca218dc4a180f3003603740788039124a1d44294876101d6037c15d86170d92213c0ce867f07e227a426481bb037a132c2e788cf11a622843e3888d14362ed414e8783130e2c746f444cb8cfe06745a28b4313aa168c5178233040215ac44a888d07561d7426544c98cfe0674364801b099201942af8b4513aa168c65a81f28abf19fc427801b124a233c46988a10f8e22342658c6f03e5132633f819d109e1b2449281f1136e2e845fd82330b9e234c10087c7111a2ed43c18be887e32ec401e8272857713243288637128603ac06f82bb0dfa080c1f88bb1027606ec12b43f181ba03cc0788651007218dc4a182bb113e080c37e88810992006c492876101d6037c3d281bb037a1e2c53983f104b611cc238896910a2274c5a188ce87e3227c10186fd0036050c418824f169623ec3f187e90abe2ed454d8b3907e11e96328863712861d8412c825708e611c40bf888d03362eea15dc8810992194431b89430ea2037407980f1007214a43b0801b01d6037c28a8a9706a219ac61b8065122e0aec5a289d50b4608cc0f7820111190aee1a88c37152e27f44f48515124a173c17f87a5111a07bc4de82bb08f211c44bb89710f8e0a744c249178442066c2388254911b0fb41fa8a1a8577168c4de89250b9e22344bb88d311a221a41f68a21109a0aec39d488d924a1f1c5da87e90f06257a440c4c90ca218dc4a180f3003603740788039124a14a43b080eb01be1adc113822d0a2a2a5c1a889e90cd630dc48b825700ca11e4475847308e225c41fa81ef136e2fec4c388cd0f8e0a72264c6510c6e250c079801b01ba03c401c89250ea214a43b080eb01be27644ed8bfb180227cc41888810dfa14541a884c9186e1eec44e85cf00ca233411681f1111a07ba418cbfb0036050c09d866b10620d4435b85ce910303cc06f80eb0ec203740788651007227cc4ef8b5113b630044ec8bfb0c6e250c00d89250ea214a44eb851506a2132461b87bb0fc622742e7806511ea2334116888103e127ce4ed8c0113b22fec5d08c9700362494364884f033a19fc16f8a2b04661f1c26581f1037a2252265c07f00ca28c4265489583e237840dd856a8993276c6008515152e30841a889fd14a630dc17f80650f4a132450d83f5112913264f489db1802277c00d838b08f221a41f68a2105760a645a38bb50d0e1f1c426878909922aa24ebc9df16a227645fd8943003600e44928617113e1adc6f68dc50b9e0fc44f9823b08f2275a4f9c8350035275e00d8925047623d4627847310ca01940dd89d693731e0c5da463781ba03c429487510c6e1d4407880dd0a5226e24f6c1bb04b9275e3a28bb518d22a5c1fa819b04062eea3d2c47304021e9457949c1909e2c7c58849b989662da4168498b90922eac6c34969848a06ec28a86b713e5257e5938b5304761bf454b8cbd13d223dc14e88b911422cb41f68890922f1adc11386c90a2a095217cc2df05f123561f681ee8ae30a9417840398da225242b88038912b066c0f7486f837e0d4240ac8f511ee1c0c40a48318f1625ac539861b0abe371240aca9708e1201618283268ec303cc00d837d0ec11db63ca8971112100e601c876d06591d86078876101e600f400d836b04e51ff643287768f4b277c12a476181ba03c419680dd01e603c432880df01d62ec43b0801b0f4a0e641b583048f4b006c1be8b688edb1b444a488df11b610bc5ab83988ec30eec15786d1129200e42b8c8df11b60cb42b6800b01b2167c2d085f90ec22a1201cc03906590abe21f8451143500e663283070da2252465088df09320abc01c85a1107e15c42f34763886e110c50d465181e6006c1b586508ea303cc33cc36b0035194607980f10a52037432882910c0519d63cf87de8ca303cc06e80f10a520a44155cb690b860aac16d840785a2101a326c76d00862e3231dc3e31756102c20a8685168d180e3018637908a2eaa301cb6905a2170c301832c8b9f1eec2e74603868e0c1c17682a51b3a003a2e1c2c704e515a619f83268a5303cc28cc37d003514462ee8ad51ad5142e0a18141104d13f6269859d0ace26e226ec7930a5d12b6498801a85631bd437284930aca159c00d82b106fa1972158c6f50a12141428384dd001e187c3a685c305623562249c5e50bb21424282859d0b3e135469d800e889f17942b3856519c510f63f787050b8110ee317802318f510ce277850a88531a0c04183fd126207dc60787288847018c2978ab688271bdc37a8826881f177c2f085691a8d0fa61d9861087cb17841e5871287c300342848428879b1afc3ec858c8797151c31b8542876717bc62c8361129601241b18270869303cc13342c390ce194447e41fb83f6141c16185ef08220ecc1a4836302290ece00580090bb60a942fd403b89b60ac401d434993ae210a1a1c35114b21332161c39d058609941b9826685870e7416181fb001600242f7823f0bb60d0c083834903290e76161839d07660a3c01a43b38bde0d0c138835b08210e7616185ef0686025c0fd800b17820d240ca8033006215240fc823f151d0d262eb884286870d7430842c383f6141400585ef0d120b0c30f84d90a92176c1b7802885c3) (ReplayFast.packedGroup 6 0xd7c40f44138d02006c3c987e10e9e0d7c4138413058e1ca455f8ac31742304441d831d0f7e1ac43458cbd19ca32ca256c4e10511108e01685eb003606545e1842306be12b22e6c3691785172e31882388a7f080c34d823489c3006c213c42706ea0472213c427003612241bd84ad805a17ac00d8bc3105606543d98dcb185112261ba801a884f006c1b48826884717ac614818909c10f6e25683db051100b601680890846006c1bd82888847006c01680890b9a108c1b28412884700b404385cd0036025c3f084ad0a7e1a0c0448797007a003403185eb0b960d943948827103e0dc455f8ac915862af4602874f1742168c6088b8717fe09f408781dd1076243c21184b5062a174c24484268ba706742144427884e008c00f81f10462195410082031205109e2b584cf14a6295c52d8bed15da11c4213867511f5173600d802d0a7e09c22e5c01b0b1f0dc408e453f86f6022229ec6c316b100b601685670036003c01584a11ad211de1b88ca087bf0dec00d402d805a238400d837b050500b62f58d690b3e1aac0318097005a1a0c256872b15862e1c1ef8d030a610f7e04b8793003500b60c585eb1ad2167c04b86cd0da2070c63184eb07be35a42cf86d30da2006c1448b9908961e4c6b48063005a003c058859d096a1a1c1fd852d14e2168c6118ba7168d00b6016859c87bf006c496828887b724cc00d40978bd611dc2c780970a12175c2e98d690b3e22042ce42d985b20f6c1ef8260812f163c2f58097185214fc1e58d110c6a14f204bc0971aa514fe29f861e8b8f168c5a9459386ca028a29fc4770b1e17ac63186590a7e151c05184d3103e0d9400d458f88ee17ac2b285d10ace172455b85430a1a0f2c26a84d30b9a187a23bc68f0bd611dc2e5858f0b8e15942b38593156e178428683cb1a85171e2c785cb0bd617742848d690b3d164e2848d690a0e15945bd874c8b1f172c23b868f0bd6164c2ea858f0b8e19646e645d58b9617ac2f085df0a0a15942b3861f156e18d428645cb8bd630a404b811709aa150c2ea85cb092511de2f584770bd6025c0458ab7185235a42b385dd0a0a14dc56245938bd6045c6b485931852311a111c259044607ca35dc6bb11a62a164658a55883a22aa526cc69161528e649e88de8d63080c35882348bc7178c47e48959a4e31f2347c0a10bd61a3c51c84d1112a187a51cc0a10bd615222c7c4d10b1e187c28285dc910313442c788808ebb2ed40578a97162a35e2270c81b0ba213842ce43a790b22a5c58442b380460e9c3ae82b28d5b1ab42a6858a8ff3153c3fc85be946308e411a82110e3a270c0d38a2682230c1c0888326890f22bc243890a945f25ac70445e78bce166a515c89711261e2452a49f3806a023a34cc6990d4a08c24ebc8f510ca219c280455b986e156c05748b1827601940c3440b80b2003c063832c87e30a8c15382d113e50c3e143803506d60ddc187840b14560e5c187c279050e0c3c36180351262102c4588d5d1ab62b2419583f091630a9c143830f006a1d34152840b1aae003c63282a305a20a9c259894d1b4a031c66a430f850e00d420589d706d628bc15282a3054e0b4451882c9146a0b1c174874d0732003c18788b101920c32518c2a3054e0a942058a31060e0c9404c830e9463102c196842d055a0bca517c287006a275c1b5840b072e28ae04c82f493e7207c5c549d7850e0ddc01a49b98e8a26164348c68930324ac5cb49698012003409443f187e20b246b7495f92561b0c393452b8f2629945d884bb0a5636543378502922f00d44a546a38d46232a325c0071762297c5da8501109a219c325888e912b14142a348818ae6187a313c5890b16189c26644df89be158a43ac19d03e120c6363819d0461194650d8a65152e19f4320414186d60d9c01a828101be0dac1b380351296125440087050ca211ec0a08831030e265412384cb14da096c65b82870036037c0c3899518ea170427684f103fe2f842778bef0a9e26646368c01037a1a1c6658de118b920c603f8286811f2f6c04747c397c6021600a80848f4b1b2c3ec88d08ec31b2c11c46238c5a188c447475186d61ada328c36b0ca21ade1b380348ca30dac5ed8367011d18de433870311f90efe43483bf112d00de36480368abf19fc0f845298cfe2a5a27ac8c71131132e10186fd04b50c3e422832d05e60c3c1cc44c981be34220c6c7ef03190fc60998143028220941648ce10f860bca15dc4df0ac1021639b89810109037e079801b06fe037a116c8b30f71089e22f846518f906363828bee82ff0dfc00d40f196d221141cc8a3508060bc202bcb7917ae2e2c02c8c65060a1d341cc88750806015a06fc65101be0a1a075c6b70d922a5a06fc6510c6e250c07980dd0a5203ac06f82bb0c8e219c3818673037e21cc0788bb1027601940c689db04ba095c23c8221112a26d40bf8a90831b191c4398a9302ff13ec27a8adc81e30aec0df86730ca218dc4a1870310ce03cc00d80dd01e200e4492876101d6037c0bf89d913b6277c5fd8c0119562a4c5a8818d03e613944498897045a21342e7864c831b0fd44468471031905fe15d81bf0ce6194431b89430e0603cc00d80dd01e200e449285290ea2170c1f88227045a095c12c8133028605fc22d847308e236a455d834d111a21445d5881f060e2ee41538ddc87e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc3ad8dd882a71f4407e86c10d0a24c43958abf178a162c2c68bfb157a1e243c184cd14a629442a987a90aae308405386630de223645488867115d0026004821881b717c4015826d04e20a2448b80db02a6164c0ca8c2902c206d4152821985de17ec3a585070efa0ad41e5865b0d2506d62f88271122e0d9406d4153851200ac2f8826d0312063c0a940db851200ac13e86c10be209c448b893104da1a143958ac9192e168c55e816701b62f0c0a9c109036a34fa06dc1670d0a00ac3608063031e028c55b83fd01620c1c27281f503ee2d1c0dd8199082a08045f180070dd6263c10c815301b6096c2a5842115352bb605182a705e9245e48b8c5895cb06fc56485a3157e2f1434284e5020207c41fa8d150b191aee42786ba8507153437d85be84db09b414149a78e02269a4b6c86d112d15065da8a7503fe080c2b08df70eb90b0646988d110a221340578c7d0402108412d40c3958632442e0404d92da27fc061833b009a0b02061c0c306010c3e49287c70f1220ea156c25904ba07fc0a9428790ca21a450d8a6516be140213cc2ad0a8109b6143827904da00d406f837d061d189628285090246189256fc201045d2b5609d81351761121e431848695a7095c239820e81a32634068834e8b3713442cd4ac58d9223140758cbd0cde223a55dc231087e0842554cba1178a2fec11c858d05be234c1d48d9a8137383c04d44df978a2fec2c58cef11961ea426f4aa38f5222a2547c859111d28e636587cd0b16154461b8bb118fa0abc69e4a2d8f0e1b4a515cbc517f61634465884d0999285e63a8a78940715342a88bae90c3297c45489d68b8b15242e285448fb3006c4a388608f9f1f643e7801a93830a7c4f28a7285c30b84108492183e607dc02081d2922b1f142a7858a92272ff438086fb152d243e0a885c0920f1864108490390022582416ca35073120ae23e82ef060e176a412c341058e0c9c06e8093148120864898de2826308c40ce82350746240a096c12d001604c2198c3310e9620b23eec44b190d0eb648983ac8f4b244c5a447919226313a325c9130c951de64928a2a8edb24943b642f992260be239ac91314051aee30b86ba8e5b244c64a470b924e32b204fc6ff013d14f6495853c8da7244c6f446cd9272241a34dc75b13811a3e00687348d071c2c38746758bf23682189c313003504ae363812a8cc7114c3d24661828610f232dc65b1939173e48a85ce8c931bfc6ff463f8f2a377231ac74915bd18c60a287dc8c5b11b46de4487927a121a264c4c90035033e41380ce87730ee413245a7924e169a2ffcd09003517ae2228c0a8bc312e43c885308ba71f843f9858f860e0d4a08dc7f102350c5636083148a5b11a40a8825c89bb08e411980b5042112be2fb84e688ef0a8c02b4401847208d40608be287b71dcc3298ca4877b1f24676412b896e19f40ce8a2c82371f843f7877919c102ae0de8a16812f1134049c19b0471021e6348c7d0c361a642aa8d9880ab13ac37285e080571374015402d80360dec138402b805a006c1ed85eb06ca059c0ca802b08ed014e0578b15078500b604b801b0b1e0f6c3cb811b0a5a00b449586c30d0209c41418d5b01060ff45648ac315822fa42d18b87195607d41c384e51b2a14bc3c788970376133c3b985fe805b14b4138858f012e1a041ed801b0bd600b429680551852174c043891f0dca1e5c0ca80630baa13ac2ee85650ace1c643a6800f0cc6014c3c040878e220ef430f8a390c7e20fa02acc290b1e17ac00d8931032a021c25a85eb1852163c0168097003601543728093001a159c32485dd0cc20ef2049c00f01261a0c4878c890e51021e2f587490a5a30a404b801b07b600b42ce8567001e0654029808706ca04ac0558da9095e100465045e78d06020c2eacb2f0e51046e296827c815702ac029898c80ab30a401685eb0236003c02a85e08b9b19f40ce81f68b1f0a24296c3df07b5137600d858f07b70f6c144802d0bd614b426e85d502ce2f0c2e68117021604ac3a482b68baf2c545b983c30c5a0d422eac01b06be13722e6c5eb17860b1c6b444dd89ba14b601680970bd6006c03188e10942056c2b3811b0bba1b9427584e18d061e4c4988b2f11e112b60dd81f482cb05942348166884f1a1c6f443db803617ac2568427095a0f6c5cc85cd08da006c4908955050a00b404b85eb00c6063c25084e10162159c39685dd0bce13ac25a83fb0f261a1c2968a710b46308c5a384370951174e01685eb0236177c2f08cf7001d17361ed870f09c2122426e411b805a17ac0ad811a89c300b42f5818b0236128226ec5eb023a104c5f58c2887b7006c2f583db11c20dd408e85cc87b700b42f5801b07b612b42ef85670942109a256c4ad00350f6e00d83db095b0da40b343db812e1a0c2f5801b07b6109e1ba841287b7025c00d89370dca1ca45618b87005a17ac03184a10ace177427584dc805b025c00d83db0f2600b2209c11d032900b601688250826006c1b48282882700b44108825012e17ac00d836906ca0d7c08e8413051209c434186f70e522b0c5c38531096a2e0c2ce4423803e358a209c11d005a1df404b85eb00c6020c1778195054a30a2016c01b084e09c401685eb0036104c21183651785108e211841389c209f41418097095a006c1ed802d01ba35a408e83710826) (ReplayFast.packedGroup 6 0x2e32210c42102fe09d22f3c7590bcd208627685268917094463e442180360dac0bf826d00fe1a1450e8acf0852006c013848b0d8626041bb8abf15922b0c55e8ac10b862e845fd85a318222e1c5ff8cab1b8e1e4c6cf852f084233c4338882110b60c3c41d87bb176a1d7452d8617099d216e00d88350fca234c426885a9043006c2e787ef061e216c4104421803609b4342802713022b0c5c387930a5e2b046558abd17fe304456485a3157e2fec361848b159e2c4c6be84210b9e1f843a7883b1042213c45c8b5514a629445fb88650dd223d2410c88f119e1cd43b988e510412dd6413817515b129a64198a6919412b3e5678271159e10a400d8b7506d2111c16d8c3f023a2da45be8273108a33544198089058e0e643a6877b03ae01825bac265159f05fc13a817f00362b3c5b6c36b004d2b3e00d879302fe09b43428a1d00fe10a44c084530d862b0c55e8ac106d6170c6088b8717fe32ac5678b1319e219c402987e116d9014e4988793061e2d643dd88c700a52db62478aff04e52c4e4138d7c959f123c22989310f2609b4342894d159e12cc0ba860517552b3e37987ef087e114429e852f0f8e1eec46084ef0e8a23ec47a83c918d128760bf8266926f18143b647df874a22623b6c40308120e62317cb69106510a600d837b08510b2e165876c8bcf2b3c3ef44298a320a2428c802b126e09b41fe86870bce020c00d879712621bd4478842915862b045c38cab1b2a2264011862f0eb60ea46f249378bce006c491c365004d21de27780ae90bb0804239825a8bcf179c28c82888d5f080c54f45e784da1a1442e801b1256020c3cb83fd0a3200ac6af86f515862b042f38429170e32ac27684ef0a62226401188770d361eec3f286af16b1217642e801a9207061c50e883a916f2adc26a887903291d2e11a823904c636e2391c6fd11e90f062f2859e84a31f8c3f480ae816b08e411980b5083e1a8438e40bb8d86094405d826d125e112c3958abf1742060411c425198022b0409340bb8d8607c405d82510ca22e8c39140bb830207c40fb83c10d8602ec5d08abf024d02ee0228231047202ec21f8451055e1c744d8861903a5194606f82430461164e136828d004d139e13686850e562b24195818706d6037c013448b926e164a242cd150c5e30ca18bc10f03ba31a216cc43f0427080411a414b8e0216fa06aca1b0e3a06a42a88df88137248c235890280cf0d744938b6b16da0d9c34286bf07c61cac5618abd19222ffc04d806300fa01c4032806705ea0a8c68784b3165e25041f686f30295026e35f8b6b0d0a1cac55e8bff1592168c1958abf17f62e845b6836706922cbc1f18187066a0d8c19c8133028a04dc09e831712820fb404d85ef1086139c10f88110122176c3a782a705da1214432888301aa208413340d58dca239416c88cf042603540648b12890b23dc47e88a10d3e1b94377871d05b204c4109409b87da2af45ff8ac3170e2afc5e286bf165e33bc04d888511ee23f4450869f0dde194204dcabd17fe2b0c5c3868500be14c45d884b71a4a026a18bc3e316da0d9c25983631a1e12142458b6905460ca406583170e9622dc17a406780c601f403f806696db2dac1fd803496d70d9c1364b639aae35da597c3ef165d2d5e152800e969305d440c8832965f0fd41364b2d97422f1411a85870d4a08422aec8fb0ede23e202fc07900bd083630b8859160a294439b8bed114a15741068aa080bb03bc02e4b1f858e02441794b118a0216ea57aca15147a120256ccb79171519963328260864b34fc67f82c7064a0d32548c0a30bfa2b642094a8b887211146344a69854a377a4c7c7eb0fca02ba46ccbc517f616143ad88ca80e710e4039480796fa207a3d6cbed18a10e4e1c982d719311df635587268ecb0c1c67082e90651196e2a385490a0e196c4214719903e338231cc5f106f60da431c465b843e20643b285fa8c73028c5e1403194b62a5c01884cc8b2724ac01345618b72170405e856089631fac3f28bb48843207c6be440b95da028c17982c9058e1d3469f8cd486870a9c15282a305a2207c1f8833f08150436086830702da0fc419342b58de61b7210cc6ad068616320e0c54f113a2ac43d68b4115161cb446585bf08721be44b841b580d201d450141a380d232a20b0c66f0c9229a20a9c0db00120dc42f8891681d303ec0748bb0807f107447d400984fa028c2f880091852065401580db025e033405882710512054c48b87d10d8203f4136868512621cac55f8ac915862af45608ba1178a168c64b8c11195625942c6858b096a363c2a485430d2613ac2838621034606d40cd8161099a294c52e8a5b17da1cdc0e0888d168e00fc34e8c210de221b4548416192621d043a787890eb61d3440f883b02c2103a0dac96504da1a1411c869908a614540f983e3111a362454b86f71bf9068e07e89650002066407b8019089a07dc0f883ed037e021a0a9c0db0be209c41af89168063066434c40098146036c2f8839d001200c41af8bc28013036c1ce828904da028c01580db0be200240b38bc304e200cc0a941618d0a226444783ed0ede31a457a8719100d054e3e880fd0d8209b434289310e562afc5e2858b0a96363c2c68ac119562b0c60880110016068c17a854909d60f8c2588bab0d263734310863902a62bf441d8899112e)) (q (ReplayFast.packedGroup 6 0x9f223fc98d0e921d1c414435780360ddc029c0a504da02cc214801b06ae00ac08e84c902a209f43f9805300722df423f8b690dea2b245618abd192e25f46488bff0b8216fc277804d127a12345c884b30daa199a026ccb708f6247c26588fb04ba2a8c3d481bd009a2cda029c3570056006c26487f30166029413e815104da12fc1448687124a1e4c37a895f0d8614f455f8ac315821f1c3dd8ba1192230445c38cab134e17042df88e509de014c3ae87450e9615644b580130eb112fe1ab80a505120294136868700361e4c1ab802b01661c14264847b04fa1fcc0a8895f0a7a2afc5648ac3157a1f1c3dd8c9719222e1c5ff823b04b61c1c472819d006e12fc0ff879089930d5c08e80a50852180c155442d90f2062c2b8435780360dac052826d00fe02cc214801b085a13241ab8143030e266c561847f0da2252426786671b0d133e00d80a504da02cc21684c900fe0d5c0a18187133231b46cf8793133a2c044ca8c750fde063421e84ef123220ec3d085e688ff09b44988cb886af10a405282730b8605cc1ab442d8a8210b426784f30166037c00d8143014a09b403f8187132e2e841318999195631b4600847f1286361c3c989250d0e367c1f18671070e1a6c44c447f828609b403f80df030e26646008995048e1fbc382868718ae11fa279c4cf014a0a02267c0b3085a050c052826d00fe006c4958cb915920cac264818688ff1a1c492879301be01fc0c38997132a26644ce8ba1048e30046368cab1602098c6f0852f061e20ec3dd84270b6e098c63e8a1b015e2b1427b84f30e9510b623f8429014a170c40680b30bfe037c21480a50b8609b403f842d030e04cc1abc3f106ad10b6267801b124a1e4c05985ff01be150421480a50b8609b44cb8999133a2e846558b0104c60c3c41d87bb04e6109c01e817307da10b417b8af3111a2b146e38e00899f006c05985ff0a8210a405285c304da1f844248bab099e216e3f18687124a1e4c06f807f030e265c4ca89991742091c6008cab04c6378421384bd0b6f11cc100825503c608ba23fc0b30bfe029423f4541885202942e1826d00fe02cc00d85ff01be114421f847f0a82050c0c38999133a32ac5808793124a1a1c2db89431b0e0f8c5d588991092231c3f0883a8b6f1fbc2db4541885202cc05285ff08fe170c2a0880d9286209c4c544f5924a10fc5a389bb137a304459284f51075150621480a5003602cc2ff80df04da01fc228843f0f261a1c2a085b7030e04cc1f885c306af36a41ab4601837e18dc2e381f08b6f24944cc899d19562c0441d830f0f76231c44c888f07da22522a0c01b085202cc052826d0bfe10fc22885c30fc221245d584bd099f04cc1f882ec897b1a1c492879301be01fc0c384bd133211e44778cab18fa223c4268250897b1f8c34389250f26037c03f8187132a26641238c6d1956132c6cf842707da31f4128884d097a203223fc28d04d90f6e6b28cd082bf09b41f683f5142a11fa052c01b06ea006c1b4817f08520294300408984e602240af841285b716fc2e087a107b50b065b48845073228d41f183fb11c20bca052c42902fe047442280a5016609cc147876d1aad029600d836902fe10a405282db0db604745b4801b0f2600ac059895510f21bd462f8a431096237c46e895312022b62052c01b06ea006c1b4817f014a10a430040a582fe133c63384cf07ce24b400d868102fe00ac05986f512661ca45608cab16262b0c5c38c11157e2e8418c87930d860b0441d830f0f7615040a4814f0b6e216c0578c7d04020b64052823290b71a042778cf100322dfa2dbcc711c01150600d817f005602cc37a89330d021ca45618c110f260b0441d87bb061e133c2528abd17fe2b046558b13158e32445648c970b82096c277854085831b0c26783e7003602cc0bf802b125a1bd449986810e522b0c5c38ac9192e2afc5fd8793106a1f943f582c10b6e2dfc2ea801910b5133e496801b0d0205fc01580b30dea24cc3948ac119562c4c5618b8718222b246118793095203844df846508be31f452c898f10761eec05784ef19e22dfc00c84ce925b006c340817f005602cc37a89330e522b046558b1315862e1c6088ac9192e1e4c21c84a709462e6c44b80e1137e231c41d87e50fd612c40578a5b18fa0f3c12e81490b6e24b45bf80190ba92b1e499846d0fde23f447d8321061e320a50ec875158d180608e8601143a02241394a1d88262fac43c4719858e05cc6ab876d060a00bc38c442195161d12116c35118fa067456f40d197ae2de402b8177060e034c06882c9146a1d34116839884370b2467040b3884209c42108b99016610840158429003628743c9836906ea064c0b1811d108a09fc5c58399146a0d3418384a11656086c5eb4b2b869a31944a986f3159f290c4258b64816710840598b98925b2ec426784f10a4d02ce00d8793125a10840158acf06321a0450e836907f60dd413286c31302284c53d8abf15922b0c560845b10c62e845fd85a3192230445c38cab070e2c4c4df80e111ca02cc41d88d10fc21fbc44d890a81671b0c00d88350f7628f40598b2a91cb01b46b040b3805631c447280b301721b9c1ed85bc947b0f2463e8a15015e28f44328480962721441f78b9a943b10845e048e58056326c63847598d861a1441d85d50a621f1c27784f10846) (q (ReplayFast.packedGroup 6 0x2e42061c0d1011619e4138408b801a0b3c00d805301160df42fe80c310f206542f48ab681a3006c1bd80d08187014c26a800b0bfa030c3d8859c81a305fc006801b06d2014c2fe80a308260d2c43c82a505dd022e006805319420cb438d8cd504e60a8c1538341068e0c142ed8b1f0e9a0e643bd83d700c10036167801b00a6022c2fe800d06ca17a419688b701a61672061c0530bfa33ca006c01b12620b3c061815704da32e455e8bff15863244564897d192e1bd4029808b0bfa00340518413026609f406887f30b8216fc10e87830796150c26982ab16d201345c842ab859e030c0ab826d003624c465c808b00a617f4051827d0dea104c09980d1158632443f985bf001a0f2c2a3854b0dc2133a10ec01b12620b3c061815704da32e45618c9100a6022c2fe80a3082604cc37a80d10fe616fc2a585c11592325c13e8cb7158232ac60885a30d0a20ec3d08b690b3a167c26884d3043a32cc44c87730ca61d5c4ae800500862d1a10ec01b12620b3c1368cb91586324437a87f30b7e304441d87a11592325c65b888d14ea1b845c8847b0439055e045801b06f60da4044411183ba113a068c0530bfa028c20985c310922eac216408980a617f404440c38116006c138837b00a617f416780a30826055c61f84d5054a37242ce408b80360df400d817f06d60aaa016c0d115b10036167801b1262014c275800d0a96030c15885fd005a1bd408888f1158632442dc85bb0fe61fbc0998195156e022c06c85d319c2126c3bf82d6805b030c01682b180360df406140d3860e3642061c00d059e014c06185fd0146104c02d80d3001e0a946e440c380360dac06182b1001a014c18a85db02d21d92158c00d0a9613ac167801b1262014c1588143098232e218acb691066016c069800f054a05ee2b482ee818700342a584eb059e006c4988053015a0f042fe8413178204cc02d80d30dea317c2dd817b116e0c5463a8abd0e4d003600680c307ca0d5a227c4e510e10d5e00d80530b3a14d429b836506ad0f9628c800c82230f7c13640c380360034029837d0bf9003608884eb00a616742cf84d109aa14dc6cb86ab059e006c498800d0fe60f94209813302ae1bd406187268223014c2fe811100360dac5b48ad900b609ca1f2c01b06d6003600682728783006c16ec37f04d908a61f28ad8822313ac167801b1262014c37987ef0782044411480a3082604cc2e08c7711e108a608882cf00361fbc37984eb1262124a088c3c1059e006c3f786f309d624c4029826d015a04442098bc1026637ec62f843d151a31d46488c9718462af45a7826b05ba1c9c4b08229110e12a2088c3c1059e1bcc275801b126204442278c750b3e2af43be4111878213ac167801b0fde1bcc49881110b3d0f06167801b0fde1bcc275893100a617f41e0849391e22b0c64886610b8204cc0a2862e8783014c2fe8533059e006c37984eb12620f042278c75157a1c9c35585a0889f1fbc33085c10266051441983e588122d8a1e0c0530bfa14cc27582cf00361fbc37989310b42044635587271586324433085c10266051441982a302210b3e00d802b06fa014c2f282cf07ca048c04885090782113c566881a889f014c284802b0bca006c2ee836b02e50f9616780530bca0f9427e881a87cb0b3c02983e50926159c22785db0ae21582249c0530bca124c3888bf50a810f9616780530bca14e424987110c3e13442ce42cf80a6179401582cf0246024428481710782318c1f286590c3e014c1e543e580a617946e743c180a61794645417182e605040b842cf80a617941f2816b0aca159c22785390b9217442ed83cb0a861a4c26a84d30cbe003c3a682cf00c105ae02985e500560f042ce84d109aa134c40f81410e2605ac44043e58a0e014c288844f0a720f942b88d410cb915c602985e50a0a14d46e6883e87cb014c28385110ace176c2b285e519420a9c152874d02d60f92288c0530bca00ac249859d0b3e134426a86e10e2618943a885108ac3014c2f2865d07961c4434945418b36187a283c02b00360dac28385b70056006c1b581250ae2014c2f285610ace176c2a083cb1a8619722a0c0530bca141429a85408ae314e42b845b78056006c1b5844f0ae30494283856180a617942cf89cd0db5150636b883e8a73014c2f285650ace176c2864507903e0a9c02984d30bca23fc08886d70bb627821f2c50707c9113e029844e89ef01c40328da6899f014c29c85a0897f156c5d9842988f231f21abc11d00a62cf218fc0530bfa00ac00d81950266056421e88b71a9902965de872a80a7006c029835f014902ce53285d6814b02941ab828906ae00ac21480a5097e014c13680b300361a1437a8793126232e455f8ac315822e846488c11170e32ac47284cf04fa13cc3f08bd710761d3c18e87bf063e1a2c358843316fe17042dc85d5003205246d344f38f263624243c3e3090e2eaa267c01b016602941368357005624c465c8abd17fe2b0c6088c91157e2e843c986f500a61fbc41d831d0f961efc18f84cf0d161ac465e843312c232cc2b0847314ea2232267c0a506ae09f2264c37700350876265821c890f121c44b44bf814a0d5c14480a504da1a1c00d89250f260d5c01580530f9e02cc65c8abf15862e845fd8c11170e20ec47284bf08a61b0c07b80e50faa2ec425844bf814a) (ReplayFast.packedGroup 6 0x2634188882c82470dcc05b4121869e338413f82a919b9014e15182a500a609fc66e85b2816f004c5b4884507323284029ca3504fe0a9c1528cdd10660d345eb881f060e3194029882880c32da40308833065a3284183817916ad018666e82a5100a0c9c5d5833f05d9014e007877b03ae0b34175806080372da400d4013801a2da45a480130c1e1af2009c013128a048442040138026014c4218697016e0a9c08ec8051755014e029801318b2044e4a88c0680a7004c01c8b690052014c42f80890fb5042e006854f113a2aba081c00d0d0e12e44df8cb1199503ae00687f50381037e006899713322f146008b5f18963472009c00d00722da45a4860f0052014c42f80890d2e004c4204089854e1d9a009cb6904fe20f400940539992003201ccb69003600ae34b82a710260c9a00dc27f00272bfc534400d8036003414486790025006e00d83690025007633f86d280270034009828900360dec00d83750112004e009802b00a600342fc817f1286007436888db115a19d428e401d80360ddc00d800d002605fc4a180530bf20df419885c310462f5c2698a890d06307c31e868d0e79004e006801d0512122400e800d00261b4402985f9023a167c41f8db3116d0076009801b02fe0df41bb800d12921b440298039024602445e94013801a004c00e84890511007626480138056006c3f789190216014c00680df050a03ac382811308da112c1fd84a9148e29145248ba1048e2ffc6008cab0c6e23f447d8869113e227400987dd0f121b4c1ef86691521004e4b9889f1142042c01580eb0e0a2b840098b470cfe0d4467e8bf10336261c00e81028027042c01580eb15c20474029800d0bf2018c009819518e204cc4f64113801a0a22075c00d1731037e015801b1232042c029800d0bf20c540a180df0e0a05fc136837d0b8607b457c8b0315ee2bec5d08bfb0656325c63a8bff195622c40c38661031a018c03884eb01d6098c08982970f061e2441c82f30a8e0b7c5d58669082a049442884be852f042c131802b0e0a006c3f7891900a62b9c3a586c9185a23d445d889081d700ac382810b08a210fc1e0856b055e095c5d881bf0ab203aa0f6c17f04da00ac382810b01be050c00d87ef12320c3c0f6878310720a5c0c38997132a26645d08bfb048e31d45ff8c010cc2063415d82df047611cc23c87690216227439d80af0ce6378463e42bb8056042c228843f0576000400281bb09f60f0434e8a1d0a520aba15dc10b087e1144015870500361fbc48c8053097e000c0cc8699057622744eb88fb14ca11c214bc01b03da20e4015810b01be24640bf826d06fa018c038806505e60bbc1f18bab052e105416d885108a2066c4c383ab02ae25ec5438b45139e0634466822f0f5207fc27b42db803607b43c1802b0fde0c3c0bf826d0e0a042c06f81430782286c63e856b0ab62fbc5438a8d1742371464b8257037e03ae075813083db006c01587ef061e05fc13687050216037c0a1891910761eec0f6834b030e265c4ca899917422fec63a8bff1956098c1eb886510ce0b6c5da80eb17390f5e47a88fd114222fc45c84790e6a19cc4bf434b8056050c08580df0e0a05fc13681ed00361eec3f7891900e2019408983d710a2066c1f2834b11222f3c11c43e58056042c029801b10ca219c5da895d01d61d2c21e8c9113a10f5e01587050226006c3dd87ef1232042c1e0856b07ae0d2c11a89cb139e091c655825703ce225a1a5c8c5117e0d2a1ebc02b0e0a042c432886706ae2ed423980eb1acd0f06015870500361fbc48c810b08f221a45d98b0711f9044e08583f507da07a40f2856b022608ba0f6c01b0f7600ac3f789190216114421f88c711820d5c47a834b16a62d341958cab030e07b4447435790ca26e21a5cd8511210c560bf83148663014c2e180c390922eac17982ed013a0a8c203402b80561464061431f89ca31545734315801a09d2061c053001a1a24061427991162d1a0b5c8690155030e029800d0bf214e406188730e1214142b9865d04f205ac5ea881a84f3014c00685f90b2e09e216bc1ef03e20b4e4468673152d030e01584c901850b3e43f881484970924125823a856f07ac0f486d28563095c479825482af098c5df8dec8187055c06142ab886e110c50a421d826a144a0abc053001a17e46e78122824b224c466889d1979045e00a81b082170034140800d00360dfc4aa40c3801a014c56e400d803600341b8800d00360d7c092802b00a6028c2fe80c305560ac410e8117021635a443c82c705a6368c40e84d30a1a27846e68156843b014c09285fd043a030c051819502b222dc099802b0dea006c4988cb9158632442ce854b1a9a16ea158c21d024a00ac06182ab003624c465c8ac31922003415881171ad2014c0518879058e00ac00d8b1f056e12ac23f42b1843a014c051831e855712240064273992616fa10ec125001a006c1ba827082af18d4349412589920032069c2c70592145a068c46118d1030e00d800d06ea09b2006c01b001a04741be800d023a0494068826d051a003408e801b06d6030a068c00d02fe0472061c12300a60244163816f05aa022e13f864f0699003600d808b06ca034404580c3059e09b437a8151001a1f8400d89310d0a1ca45618c910cf209f402985fd0b7e152c1988b690b3e167426884d30dc2)))) (q (q (ReplayFast.packedGroup 6 0x9020efc48d0956323a033c1df02f90036033800c86930d2400645c991b2003202ec05d001903a6074800c81ab035400645c3965a00321e6c3cd00190a1e143800c8b6f2b9400642b5856a003210cc21900190a0e141800c80bf017c00645b38bc200321dec3bd001904ae095800c8b4328ac006459f940600322cec9130019021e043800c8b372aa40064597922a00322c6c9690019162e51c800c8b131ab40064587906200322c2c7f90019160e680800c8b03189c006457f8cc60032295c52b00190f861f0800c8afb2ac4006423d847a00322bdce11001915e6320800c8aef352c006457399de00322b8c72d001915be36e800c8adb3824006456794de00322b2c9a30019158668b800c8ab734d400645599a3a00322abccd900191556613800c8aa715bc006412982520032097c12f00191546683800c8a9f3124006454d95fa00320bec17d00191506309800c8a73183400645378c1e003229acb5f001914ce673800c8a4b329c006452199460032248c4910019147666f800c8a3315dc00645178b020032079c0f3001903d607a800c8a2315f4006450d8b060032283c57f001913f6363800c89f71b1400644b7896e003227bc6b9001913a62bd800c89c7153400644df8d6a003226ac6b30019039e073800c89a7155400644d18aa20032071c0e30019130e261800c897312e400644cf8aa60032264c5570019131e2a7800c81f703ec00640f981f20032262c4c7001903be077800c897712ec00644c1898a003207ec0fd001912fe35f800c89371b0400644938fae0032244c7c9001911fe3e0800c889f1f1400644338f7a0032216c7d10019104e2c2800c880f161c00643e58b1200321efc58d00190f5e365800c87832ddc006434b8b16003219fcbe100190c56271800c861713a400642cd8fa6003215ec7cd00190a5e36f800c840b0d9c4a28c4481bf0d9c05b826901be25140e7c841025b00340968697005e0c1c1a0817d0c9d06d637c86a711f5037e1b380eb01be058649f8c4481d717cc20840df801a09a422586cb016e04b406e830b094a118423380df00fe01a403a818301d6286c6348a15136206a40d189ef039e154415e8df9163a058450287611396275432483151c120a5a0b0c00d0c2a038414b87851c1103ae006844b0d96214407589cf13a632ac5a188cf11ce224c292889081d70034428846708c2112c3658761046a069c0b080eb0f0a13bc4328891163a2c8c5fd8c91119e23ac2e040eb801a01a422586cb184e03ac2a88205036a19bc43384ed112632bc2de41b5801a0a5c646835081d7003403a8069034630dc4b589fd176a271470482fb120e03aa0b0c00d00d201fc3658c270ff61fd44748aa5176a233c4d681a316822ce40e78551040a06d206fc00d08ce118422d844b016e03743658c27025a037c099813f02720b3450d8c69142a0e445d889ef13f2004415e82fb02520c1c1a987e102c227444ea83151c21058600689c70d962ec425d8b2d150e08d46e3821102c2153437c82970b7213bc70442cd801a112c05b80dd0d96309c42882cd139e274c6558b43119e239c44988910cf619bc3c2873a859b0034099845b016e04b41cd8b8b0fc2214409c813f08ce118422586cb01ba1d8411a81a5176230dc4b589f1138a0af41088619199e0a5c59f8e090f0a0b3206fc00d08ce118422580b701ba1b2c6138187132e26544cc832b17422fec63a8cab0ec208d406f834b067e286c50a89b113de073c15e8649062a081a19fc00d08ce118422586cb184e0ea419f88cf0aa223a447585be86970034365844b174208d45fd8001000a0cfc06a861714090cfe006844b0d9617ac0d383a90f82333c5188cbd0cde224a06fc00d133231b460086cb0d0e378467889f501bd0c2e13480b701ba0c2c13742cd89de219455641b5859a29fc2c3409f801a01d4034830b08961b2c61384a9148e29145248ba1178a2fec63a8bff19561d8411a833f013e268c3e087dd0df206d46d8867b1a090cfe00686cb0ff61fd43a2896b0aa208142c385210a461b4a198cbff0586192218ac7850ff613bc3fe4207801a1b2c4bb87c11c122ed463488a1040e376c467431190660d4c204830716c50c2e006844b0d9601fc34383fb0952291c5248a4b17422f14636899b1b8e33c40c3813f027228bc68e42db8cf6213c4df88cb112622741ab41b5801a06d416d42eb801a1acc36288c30c36261447b4161801a13b44d88bb1039e12ec0b042db886616f2166c7fb0fea19240e04297801a25dc55c89a2816f02dc14b8931001a0a5c05b89110b4e246c620860f1169098e14f89e5138502de05b836b04c602dc14b826706ba2da468782bb128e12cc650832d17560ed4185856c85770034079826d0d0a1b043958ac9065601fc0c3813d026e0cd40a28339157a2ffc2d18abf178a019c67780bb03ea1734154894111690aa6161823b0dd22f8a14bc27504c70d9c05b41ed80fe1a140fb41d788622df41968ca10e9a1ed41da41c1801a12e425b8ca4824700342bc857b12ed02de05b812306ee05e60bc817f928e06bc13a4179801a1f3c136807f01ea1a1c2d382750d7e352c66f8abf15922b0c5e28bfb0656168c5c383cd0b16061c25d80bd02aa04fc02380450a5e07d43c2888b0d46137a0aac00d0b1602f43c5899102aa33c469a412586a6) (ReplayFast.packedGroup 6 0x10e41bc8ac319222b241958abf178a061c03180c700ca05a665f86f3097e258447d85c110ce230414340c799a20b1c0b7868f149e1a5c419401b8036031c5ed8dae818f05cc00d826d00b60f5c0798685006a15dc55f8ac917422f145fd832b018e114c3e780f7079a15fc3ea82350d1617fc26684250d4e030417040c79282311466080f3028a0d8c0c380631082202409082a706a9006e00d832c80af2f6c6e1401b86e605cc148801a805b205c02b802d06a60c1c114402d902e05dc18380c716d20c9c153802c803705cc14a817306ce127440b83790622006c0b48b630812100c2e8417382e6071a196c93f17b6316a0b9c37306ce0de40b98b79054625bc66883291942176c163864e839f25bc2ed4173902e073c0b98b6919a20b1c58f80591056103463282a712c5073e5208091058e193c02c4173815a334402bc2c70d1e293c02b41219012203c15385fa80b705cc1b3860302e6016c49a8bdb122224745fc405b8c0605cc0e783f3009e0de41b9819312de33442ed803d058e2c7c17783e3054e1a5c32188430bde18c430f83b716ce0d3c196805b07a603741cc840d085604840b986f30e4e2b2461184a9157a2ffc1908ac119562b0c6488c97157e2f140e78b0d04d6106c22c86690cda19dc2a28561096a101a22cc6f30c4a0e2c434845912c2224c44b8a370fea1d4c4d546258f5a0e94449886310ce1e040e8874d135e1ee4531854b1621187e22d846d15fd184e26385b88c1f1a1403e81f68117176c66882c702de2bfc045802a8c1b1a140fa45939616186c43388970b26224a1f9c3f30c070dfc0b9405380a620ca2ffc72b178e0d2a2fec03d19a1113640f85e505e510be24484331769071e20b828082e705cc0e781c706d6105a0b9c173039e071c1be8416838f073c1404173839e0a0420b8027126209b4342804f06ee1cac5648ac3157a0cac64b8c9117fe05cc37a8143068a11340778185038e10ba226c1431162061c038842f82861fbc330818d0506131c2688c3712d62ccc53389d7115211cc212825a82e7043418685db148205cc16383f11b522a5220bc03504cd0d1649e842e861b201c1a283da839f073c1bc81cf06c60c340e7837d102e24f4420438f833a19fc0fb436f931e31f21aac58d19410c360e78363039e0de40e7830d06fa246c24d80f304da27cc4a3868507fa01f4395836f15922af4609832b0b462ffc379818703ee043c0fa813f027206640ce8bb1186e28ec4d78355027e04e44b58a5d1236126c13686850e562af45ff8abf178a27cc0798b5b10821d3c3f084cd091a131c203435588ae0e3c20b841d06aa074a186c30d011e251466181ce861b0df40e7c1cf06ce0c344f98275089a246c13a85f98d9a1f62226c1cf061a11340a2826d13e6251c13a8685093603cc3958ac915862af41958c9117fe061c1ae8063072a210468784b3175610543f085f90d9a090421883b50b1a17ea2fcc07100ca051437985850b7e170427184d116de001c59a8860889b251c66041cf861a073c0c985f904fe0dcc22645f985220fca226c44d04fe20cc2e98cdd054a20aa227c14308da2c345f781870b820c8431b80410f422572226c6970bca0a9c41543f397b625e20e7c30d13e6251c13a83f3061a251c1c4826d13e609d4342849b0e562afc5648ac3157a2b041958c9117fe32ac0e78b5b108231143a787e1089a179c227812d16f9179e24d8ba11b8e03cc11c868b0de612340c385c10b7e01940f48d4f09c62b9c200448d81e6126c5d08235027e04e45d8878b0e6e2ed44e18a5310ca13344b0841f0b8511364a38275188a1bcc42087e116b61d3c136868509361cac5608cab157a2ffc55f8bc5091e03cc259812d07c62eac03084150b2e11341ab889311ea212c70541cf861a251c622830d128e0e244f98275093603cc13686850e562afc5e2834b09a216241ef8ac119562af45ff8ac906562e840e7868b0472371c246818700ca07a43e1873715ce294c3aa84cc891b126c6e380f3046a134409f85b108021e2c43389c3172625820e7c26d128e09d4342848f09660f8c5d58415039e12342268844891b1bcc24d80f30e562afc5e2834b09a216245608cab17422b24246807100ca2dbc3c58b091436270c43482111966224c2c385938ea62162246c5a3065603cc0c381f703ea04fc0cc8be31762071450d438990320e22186c36b06190e4e1368de108ae0e4c51b800303fe134452b8587099a101a1c9c26d08ae2d1c51b83ed07210c361868933123224441bb842e861b0dac18643418f061e245da430d86fe0c32029c21500a60bba186c59306fe123210aca35058e0b241a085e50e9a0ca43d78393054a0e640078215061917961a0802e8bc30a8c17785d7867a0ca22e9ca35073221142e8c39917160c140638329054a04a2246c27506ee0dac4a4834509662eac182802f091a0b9c40f880506860d3a246c36b12920d142598bab091a21121a2c2d105460ca419e834501851236217826d01e6050c173845b05a212ac1cd82a3091a2b2c0c3448d8e0a050c3f78997132a091c63a8bff1766132c12d8661031a23f400081990402131c616835709fa130433f88530c650b9e2598bab060a085e19482a505ce085c094442f89322f246c38bab060a22bc0178bd71a3e2e7a120cb6919420cb424683b5085e)) (q (ReplayFast.packedGroup 6 0x131c564832b17f61e0c3c483411356296c5b78b31030e1aec26680230176099a0b9c8a112fe11e447e4145947603241a04129855e0fb457340d3976a1334432862281931fbc15e889d098e173c08588cb0696106442880f501e61152056cb01180a02b2063c99b158602b604e8274814f0dfc005409d8d0a15da048c8ab15d1023e3f284c70b79022e25f8966810b138c37c889f036a2a7a03ec2dd001501861be800a80a303cc140400d94ba34a2005c00b13e609d403085ef08220d74006401b913a227c2b1400d801627cc13380f300a2002c03085ef003627cc4218819043e099c03e85db0162016c13686850aee2b242d1800d00c60e3c0fb81f50e9e1f8455e8bff0656061c19a813d055101f6421821f054e204440c83550bf5018600589f304ea016c03087cf01ea014400d800b13e609b434284bf056a17fc55f8ac915862af456084c717f60cac6488bff1956021422987d500fa179a042c00b13e6099a03ec4d1098e1fec2d88bb516de061a030c00b13e609d40058051003627cc136805b097e0ad43798abf157a2e845fd8bff00fa018406e808501162cbc1f6838314122854450843f119e08d4441841f11f1022e005801b13e6014403e808500c2037402d82b5158232ac55e8bff1586324456485a306562afc5e284bf04da1a141c18a07141e284404585890bfe13445b781f503ee0e3c0cc80a681170b3423f856d0ff621942f388c711250216247806114820244045407d80b6006c15a8ac119562b0c6488abf178a1bcc25f800b04da1a1402889f3001a20040a28173059a213444c875506920f7a028c3e90016023c005826d00fa0ff400d805b0d0a12fc15a86f30e162afc5648ac1178a0cac2d18cab0c1e0144079838f0332061c09c813f12d6297426683df080e11fc2b684e31459014600584168073176c36c400b86e6002c0638bdb06ce1042014cdcf0cb5002e02d81a508960f5c07980c717b6006c1bc802908da1c140a1800b07f612a45238a4b19ae2e844cd867311621d2a005c46d06ce1a4405680510a9200e425483e316c60bcc17a800b01a60a9c30e830a807303cc382814308da359c0ff8a47148a292c5d08247133608e4586818700820212014c01b034a03cc02d844b06ce031c1bc83d704de0fec01484a9148e29145258ba1178a2fec5ff899b0472371c248819d0072018c2ed8187016204fc4b58a5d099a101c1ef85af064215b201cc0390bc209fa014c05b04de0fec5ed844b07ae03cc22d846108ce00e4031809d0bb602440148cdd01620c1c386834d06a628d417487e104ee032413081b903b635cc32384b5025226dc5d085c3104a3062094c0f3071e07bc0cc819b18d20e4463e861b138630dc27186f90b8604fc54385be80732f6c62c88430e722f6c2a485470d2e2e9466d84db09ae00e41778cdd0e1a04a406980c90cc906960e7801b034a05040638206839f073c063801b00b60694236870502860de413d83fb0952291c5228a4b17f6091c63a8bff13362c3419081bb037e06f413480630bb6061c05880ef024625ac64285ba84d3050c3828bdb0d12151c275832f0b8108a6310859e839f031c5ed801b039e06940a08410840f2f6c20841cf818e006c0d2814106f2073c0a0827b07f6016c222843917b6081c16186890a8e09a427580e301de061411489b502d109a602d84450872151c2a484eb096a08a453c899504d10b0e1fd846d077606f4434840d161a0bcc4ed82b9143d05a663e8bed186e26840dd816884d30fec0a1870508da050422284391162061c038826909c613444238c371762276c4ef8c7d13e22d440de886906420afc50f4269880e23241f2422982861c14236824718ea2c3412d85bb037a138c2688c1a840f0b545b481c7858e2902045ccd112de0b1c16a808a834b031c134416983de1b8c0fa40c786e6006c02d8951097e330415a8abf15922b0c55e8ba117f6308c5ff8379018e03cc22582350922071c103846108ce32fc0b481a50f4615f20d2c05b097e0ad455f8bfb09222e840798239157a2ffc5e281a50c2e138c2468023080d069609c805b097e0ad455f8bfb092203cc5d0823504722af45ff8a310e3a18540d2848c82d303cc0b4805a840f12fc22584910de6254419084a9165e0f9c1038cbf10ce25820b4c44b056a2b046558ac319222afc5d086f312a212fc252846108ce32fc0b985bf0cda138c2688a30818f031c0b481c78036016c4a88cc10de60ad455e8bff08da0c845618c911592308c64b832b157e2fec25f849109520f9c65f857117de13a422741698036016c4a8836719821bcc15a8abd17fe031c236832102862b2464b826b161a2b0c55f84bf087211140b480e301de16644e189f9041e0bec30c8617113e138c2be87a502df0b342e4416980b6006c15a8abd17fe2b0c6488ac906562afc5e28187008205a2063c01b00b60d9c1bc80c7038e05bc0c0805b0d0a0fec00d895106ce33041bc82b5158232ac5618c910de621043f086970e9e05ca0e3c951097e284c22d88410d2e0a9c4158177858e33420b9c5bf0b82138c2638d4f0da505be00d805b12a20d9c6608379056a2af45ff8ac90b46129c251816f030604e409f80c70d0a18340fb8cbf0de6258447d82c310d2227c28740c7815a031a0b7c01b00b625441b38cc1056a2af45ff84a3088a) (q (ReplayFast.packedGroup 6 0x2c030808f06fe0ddc1b58827179235940b6800f0a96176c1528de702e617b44a1870f0bb212646aa862a82e7029c0058061011e0dfc1bb836b02760a3403e416d82da163a0b8c5ed12861c3c315887d0a0a0f020a5cbfb037104ee41380d8825303cc186410b8c2e135444f85a0819301f45b780c881b305dc06140c994ca29d400587891802029c047807d00b60af4064813b15aa13fc085834b07be158c011889f1196222444581f681931d145328a750192000427f80d90217135427d8cbd06a206fc3398703152503661a585630dfa227c34e86a5119606f412d885108e631a2069c16d02e2003a064ca5b14ea2ec42c081bb0d3a158a063c0d90aa502b62b186190c2e00c2053c00b015a03cc05340ad811e01f4030805b001602b41bf837706d605d424780c9018e034c0c3810b0fc209d403e805b07ae002c15e8685013a253405d85ff157e06740cc80bd178a04a41ef410b891e26346c082c9060e176c0854129813a2b0c6088ac90b460c3c2668a5309661cdc1f180450c19034e030808f00160dfc1bb836b019205d41f880ad00c6379c08587e101a609d2085c48f1b022e2c632840516c21d32069c00b00b60af41eb807d013a2afc5e283df158630445fd8ba10d0a17fc032807110760c3c006834114b62dbc26680c10b0d003644e84c9119625ac00640c982ea0fc45ba8827080a331c6c040ad8016029e1bf8266811f01f4030800b00b6029c056808f01e6042c048c18501e6050c1bb8091019201740dd82810d0a357c37a8100819303cc0778143057a27a451d80d30fde20ec57c8af715f62f145fd8c7517fe32ac0648661031a0a0c28c8129176a21343af849107420a62094c70510ca13e40b988f481a72c5c15e82810d0a357c37a8ac3158204046088cab037e20ec3f58db5096102461bb80f306d620dc04885fd00b902460a18341098e0a046af86f518f1023e056814300fa016c00582bd01a60f5c04887ef036a1344047812910762dbc6868b02811f002c02d82bd015a034c1eb8091036a134403e808f02861e0c3c4834114b62dbc0c38997132a26645e28c7518020f7c33081a5000206ec266867f10e90246005805b057a01f405680d307ae023c0a1836b06ee052c04881cf030e2dbc0ff84d106962a0c53e89d5192e031465582d904620bf40cd81e103d607a44fd8c7d04aa0f2444b41cf8122296c0a5800b00b60af403e80ad01a60f5c047836b014e265c4cc899b133a2f146008ac316020f7c1a58d5f1076138c268894316de073c4c784c3152e361c1f184e4839f0f5c5e283df17420b6459981cf0332130443782d68123052c053800b06d62f2402d82bd00fa02b406983d7011e050c04888b1030e01c40ed834b150629f45e28a7f13aa32ac55f8af916820b646af883b111a250c3f084b1109a232c690889083b72c5c59a82bd09c613444b58a5d039e2be458e883b0fd616a42d684b1109a076c30a867f0785076e58e89d912d6186c28a86731466095c44c886d165e15aa0e7c3d717422fec16c88ab0373232c42785a0811f1d0c3f2808e81232cd41eb82bd132e26745d08bc517f62c0416c834b1076153c27180910961052e02d80d307ae02b40a1800b06d60ddc03e82bd106e1e0c3c4808f06821d1405789ff1666052c0c38b6f03fe13441a58a8313aa031416c82fc82970f5c0a18997132a26645d08bc517f631d460082d906960a0c45584d111962dbc4448278811f050c263834b150629e419589d518ea22c40c38283011e052c038850114be001c512814583fe161a069c0a701a6042e027828081a702b40a1807d00b6002c15e810b0fde06d426384d1028a20ec57c8b0315ee2bec5e2832b18ea32ac1ef88b1030e19840388b6f0c9625ac39f8a5d01a50516005805b057a02b408581b509a2131c0a1807d028a061c5b78340836b063450b834a828b002c3c48783015a042c38287ef0286029c03e805b057a265c4ca8999178a2fec1238c7518020f7c1a581450cc20a0c26384d1138e2dbc0d281bb15a629b20d2cbb112ba008c0df867303e1042e0568143014e01f402d800b057a0a043428d5f0bfe2afc56484e3098e13445e28bfb06560f7c458818700e22dbc4b58b3514ba1aec26685a114aa1542056c0a702160d24056410b809e09d2056c00b034a1fbc053807d00b60af408580ad107504a6005805b057a1fbc41d8af9178a0d2c26884c709c60f7c57d8cab16060cac5fd807d036a061c0388065025106d626884c709c6002c3f7805b057a20ec57d8cab15ee2ffc57c8bfb174201f409f85ab0b5e04a42628dc709822ed41578cbd04760f14555412992d630dc52e80d30986154409483508217002c0d280a700fa016c15e87830f12042c1a081b904ce09d44e38685056a17fc55f84e309a22e845e28b6f07be061c0da813f0ab506e6053807d018e016a0dac0231576108a085c00b0f0606943f780a706d6123c02d82bd0f3a2274263834b150629e453f832b18ea2ffc0858b4105ee232c6c9884f10fe04cc47a808f030e1bfc37c804305890696053834900b6002c03e80a704ea02745618c1115920cac55f8bfb178a1a1425f82bd0bfe138c26384d107be069441d87eb0b62061c038806516de156c59a884d150a15420d2c00b00b60af40538275097e01f404e8abf178a0f7c34285ff09a2) (ReplayFast.packedGroup 6 0xddc1368bab060a10542418353026601c625e845110b501961eb80f300062be45818afb17422f141958cab05b20d2c1ef81b7044a038444c8897097614cc42888690462021c5024061978a170c268840680b708e415983de80a70c1c10d4039827213442dd403184fe20cc10a860480530c1410b8844801b09fc029400b8bde00a2001c05b000624a42d3892513e5000e0058061011e0dfc1bb836b00060374094400380160dac1bb837f00c2032406c803917f62f145d0813b00fa016c00582bd07ae0d2c1ef80030fd21f8c00686190c2e227c465884d00622ed2006c00b0276000c3f188370fd2016c15e8039178a0f5c1ef834b014e2e8416c808f00fa00342b18a7314ea26ac44684c50986042c6268065063d00361eb82d9026a07fc0068995048e0ac40df81bd026100361eb81ff046204d40568187164e078464b82b08007002c02d82bd00722f141eb83df0696029c5d082d917f604ec03e80030e8222742e784cf119611444278173116200340388199030e061411840038016016c15e8039178a0f5c1ef834b174204ec053808f00fa000c41d8b0315f60cac2d18cab1162030c26986990332042a061c0a7001601f4458808f00722e8402d82bd178a0f5c1a583df00060b6409d80ad0ac6042c53980710332130451381bf05ad02b61eb813503fe061c15b823080071e241a08a7514b602b4001818c80730324005836b06ee0dfc030803901b102ae00782c7023500e65a58af90276029c02d800b057a0f5c01c87e3113a20ec0d2800b15f2016c15e813b00721f8c41d8741011e01f40538abf013a17b44cb88b1169603241b580610a96133c055801100e2066406981870bbe052c31081c28073016c1eb813b00160dac1bb80a700fa0af401c834b150629fc4ea8b41018a1fa441b80c30dfa227c35740c387ae0b6458e80c3024a213446588e3111e224433f82d2824b0f5c16c8997116226dc5da874517622dbc0cc8dc7030e114432888d518d103161eb82bd06962a0c4ea82d9132e22c45a58af9136e0c3c41d878306821d144ff80c48073016c1eb80a7001601f44cb88b1169604ec15e80390c32185c37e889f02ae10fc228812502d621344658b4513aa021c23c8b2082d71fa412884290f4904965a58af9057a0c3c0e740398a96016c1eb808f001601f40538abf013a17b44cb88b1136e032409d836b06ee0dfc03082bd00721fa441b80c30ac629cc53b89ab0f1627fc262801100e2066417f83df01a6061c5418a810bbe275457981c30ca2188416b40c3963a27644cb813503fe061c15881e703ca1b4a01cc3d7157e02742f68b1d15f20af4187883b0f060d040618a7514ca0b241a1856309fe02c40ff81b90bb600e431f874d07c62eac2028ca1082a120c0928033036a1712064c13b00160dac1bb837f014e023c03e806100b60af43f0881f0e9e0a9c0b883d7051a17b40648997136e2be45a588b110761e0c0b583410e8a29944ff84ff039e076c1a58a8313aa0b64062c2fd018a01c40cc8187046219442af824a818b2ec456a81ff0189076e1a08a750372158a0e7c6fd113e055c47a843f08a20d5a0dcc3410f062c741eb874f057a02c40ff84d30bb600e431f84db07c62eac2a48415036b19a40da884f0b0e224c4e9886906ae2d0c2288570836b32f454b81bf0e0628ca0b5c00b0fc2016c15e80c915f220ec5a58061011e0dfc1bb836b103e05c41eb813b014e22740b581a5869629e453f8aaf16821e8c4658451109e21fc391881482d7016c09d889d00161f8415e80c915f220ec053807d132e22c45a58061011e0dfc1bb836b103e05c41eb874f099e02ac0388199030e052c427867f0982232c5148b3e829722741eb82bd049608c44e98b430b9e232c22882ce815713243d5889d0f060f5c15e8bb113e20afc0a583df14fe2a045a08af30b9e232c4468451055e21fc23880aa829713244b58a5d1762133c1eb800d099a2d1430a89d508020b6422882af111a11c40b540c980b6002c030808f06fe0ddc1b5881f02e20f5c3f0813b014e01f415e8ba1178a0d2c1ef814b0192000c03881991b8e130434c8451189a158c339860114ea11c2064c14b0016016c15e8bc500c2023c1bf837706d6207c0b883d707be12d41a580a717420b6403e813b051a17b4153874f0fc20324458810b016204d40ff84d30bb6061c118858705de150c0cd81e103d232f426682b909d6294c52d8a5117da0d0423883d10eed042e4b58a5d14ee042c2b140c98296002c02d82bd178a0184047837f06ee0dac40f817107ae0f7c5fd8ba10e9e1f8409d80a700fa26544cc899d048e2c0441d8783068202bc52d80c9031b0514266414b8016016c15e8bc500c2023c1bf837706d6207c0b883d70696029c5d082d917f61d3c3f0813b00fa22742e784cf11961144427814b00e206641188173030e0616328824b0b8e0b5a0b9c995133a2ffc580881510fe153a0a5c05b00160af4030808f06fe0ddc1b5817107ae2fec09d889d1196213c5e2834b099e0f7c0538ba105b21d3c03e800d029601944588a5314b62664610888d180213920b8c2a7021a0c3408f80388277002c1b5837706fe023c03e806100b60af45e488271aca04ec1eb816d0bb6003c1528de702ee05c434281730bfd05c64a1870f02e2243425988b3175505de1ff8dd682e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2060c983ea80bb11b448e83fb01de038c001868700fe040c0478c0118da02040fb81f5028633c438282210376096c02e896b13ba2ed4648857b0f561fd45f7408f88da24741fd80f301de038c001868700fe29244ed84a9017a0604222808f137a2c9405383911436270c02e81bb04aa0974350820e814f06f4434825504ba224c3508703109e2ca2047c1f5037a05a2040c91d07f603cc07780e300061a1c03f8c0118da07dc27281f5044206ec61b8007134a297c5d485170a0e146419f8d150dfa227c2f586a9168501f6012807d0102023a03ec0250006023c01a80c300fa064c053881718822de429b8d6506e63342053c08f00fa030c012803507f624d4001868700fe11b46398373009e2b244b78a130656168c66881870c1a07b41638133028606f41d18309103235943d683dd082a127a03ec0c3004a00d41fd8935000601fc04e84bf02062afc5648ac10656168c61181870c1a02f40de824f014e01f4509847f0f0a1082061c025006a0fec49a80030d0e01fc24d8d5b157e2b245d0832b0b46061c306838704862b540de87630469023e012808f128a030c1408c4507f600944a280030d0e01fc48e846d06e612540a18705030e26544cc899b048e3004525825b03ee315c254841b07461eb2061c025011e25140618c4507f6000c343807f004a11b424a81430e0a061c4ca8999048e300458684cb043a34e2061c025011e2514622800300fe00940478945092a050c0c38995048e1c1442e800300fe00940478945092a050c0c3899918021a1c4ca82470e0a315c6f08c6d18ea0cac4cd8a1b0186031422d8a6d099608740dd81bf152e0cfc4c1812a818b00940478945092a000c03f8143030e0cac4ca824718ea26646008adb0187000c343814300fe1c1462b8de1143617341c384e5168e2a5c5d981ff09a2137c14188e9153902f622f84390951023e0128161000601fc047828112520fec081868708da02b40a18705030e265c4ca899913362f141238bff1802292c12d832109ca315c254841b151611143a280710fea0baa056c02501d501f6001868700fe300465581f5113206f44288bed134201f2053c3fb00061a1c03f81f5037a13940fb8929178a2fec1a583df0bd612ec24284d302d1023e001868700fe00941eb80870be6245c49483fb0896125449f846d0952291c5248ba118020b646b68234810f0f5c001868700fe050c0c3899713322e845e28c0118da0b642b98de119e234c4038cc7d18d202bc2b68065898e0d2a01fc0f304f500961bf836b06fa0194013800304da1a1c03f802501e603d407780e30f260a041a289311a921bdc5618c11170e365425c8517107606043f487e3198a0402014c03f0f5900961bf806516da000c136868700fe01943c9837d06ee0dac1a2891900e21224012828119a231cc01e8ac915862b041958b871956061c6cf805f026a12dc5d88b09085e219444b888f07ea2162012c07108661224032837d06d60ddc1a28919000609b4343807f0f2600a44a486f718e6013c2708ac915862b0427380470b462e1c6558143026a37846cf805f0a76009425b8b0510ca2a3a014c37706d60df404384b300522eaa043c26d00060b4425582a316d2175c03382f080e301941be836b06ee0d1448c800304da1a1c3c9808700e20a02043c00300fe023c2a08c73009e17fc5648ac3010e2d62038c0030f2609b403f806506fa0dac1bb83451232023c032894906fa0dac1bb807105a212ac15180918bae0bb2012c13506ee0df4001807f176a1d1456a852b13d612ec0cc8a7105360092038c2e70966201c5d584050ba62122032c37f00e2000c03280dd06fa02da032c00304da1a1c03f807100ca0af4492879306fa0ddc1b580b704ea0ec42a0809d0bfe159c2a580ce80e30b74001837f00e2029c07a8065057a24943c9837d06d60a045e484bf16b202443f083da814f000c343807f057a24943c982810a82027425f8b590bfe2b245618567010f1f842a5832b170e344a038c00306fe1a1c03f8065057a24943c980f307ae14741be837706d601c40c38997133226745e28c6d16020d2c2a7852f107616a43b88af080e304cc2858ad9080a0a344a18d8680cb01c44a7808700e2253c4a6826d00ca0a02047c7ef0286240a03ec0030d0e01fc6008c6d195607dc02f80e1036101c616e807100fa0dfc1b5848f096501c6032800306fe1a1c03f807d057a24943c982810e3e12fc5ac86f715922b0c3f787e30fd2138464b8b870966367c02f845b097209445528bb5134a297c56a85b713da140a032c0030d0e01fc15e89250f2603cc1eb855709760194038883b15f22c0c5d08bc506560b641a581b7030e223405e8bb080e301941f68b2f00060af43c9807f0d0e03cc1eb8557097614743f187e904a22ed463e8ad5087e216a032c003057a1e4c03f868701e60f5c2ab84bb0a3a249418f806510761f8c3f48bb503822b540ab843f00e1021e4a6827480fb0dfc043837f04da0f5c03e82bd124a000c3c9837f06fa0ddc1b58bab060a09d45ac87e11bd6360203ec37f00fa021e1b580870fc21fbc1be8377175604341828849095602ac1a98343023e15a2043c00304da0af4492879310762c04602809d050101f61f182bd124a000c3c9807d00ca1a1c16e407d80060dac15e89250f2620ec3f0837f06fa) (ReplayFast.packedGroup 6 0x2e3c25082f1058e0cf469f83268073000c0178035129a0f5c1368c25158232ac55e8bff0dee1a14022843f08a212cc1f1808f10d200e2022c43f08a20144027804480cf0af404187970b66094429e4051800600d4144404f800609b41fe8479087e0f5c15e8795009e054c38287ef10762be457b8afb17f62ffc6558ae70596219447388cb109a213c4b885251b89013e3ca82bd07fa114421f847918fa11c4343808317d2040c18f8a9704a220ec27a8af909a63712022c00308f200e65f68a07070100be0018288805b13445d840258b2e22aa009c23103c60952001c01306ba004c1b3801306c60094028802d0006249c48d85f904cd000e0168003016e0374012801300a2013c13680390d021cac5648abd15820cac2d18bff1956061c09b813d06720cd40228947082e0e542c680671bc2343c25983e317560e1c1c78415005e30d44b58c7d0b2621a437488fc808b00940288417000601440098025057500e6001801300fe2daa009c04506e60114001802d004a00e406e8379002500e60228379004a0144022893500061a0401680b70072064c5a4827f0a6e3104379872915922b0c55e832b0b4632445c38bff00d2061c6788133027e04e4027883300621f8434b821507321d3c153834d07760bbc176830701320f8c0be860d03da00a4509819f00062ec461b8bb5135e131c62981d28053128c1d1802880d300b40128045032609fc00180b700c601a4668812d0ba6193c1a74039805a000c05b802500a2011401c8a4100ea254440b849d15fd01a6012802d058e000c05b806300fe293c327827f08f900e602880030d0215dc564832b008a00b40128039030e04cc034807512a2205c24e831080eb009400181af00a101a614a80508073014425f80030d0215dc55f8ba1008a112c11c8235158632445fd8935005a009403f806900ea021c59783e7011a127403e80391b06185c4278c3b01a900e6001861509da1bb401c8c38811b0094001804500a225440d74087800601fc02886810aee2b246118045126a00b401284a908b601f429b811318b501f640c817506210116001802d004a05e40128051008a03cc20b4045804a00b4001804502fd011e374820c808b000c136807f00a21a0401684bf0aee169c55f8ac915862b045e2832b0b462e1c6558573030e01143cc83fd0a5e017c44b860d008e19541e7877302aa074c4d9856c808b00b4012882f04ce09b400180510d0201fc2bb8ac90656061c05d8199032e168c6f0802d016e019c2d38025070628445048abf17f612fc02283e307da0bcc50a8a35082a228421f8399119e212c32240458006014403f86810aee2b241958187097e2afc5e28573158232ac5618b870b4600b42d3860d008a05542b687851aa1014603e837900a101f601680510006009406f891d12520812028c275005b00b41b1802d004a1adc0168367004a00b40a0893f092a09b41408daf01e6021c39986670b2900fe49c81d6805f10c445783b50bf500b6028826d06f200b4028802f01e603d42908cd1054e11da017c05104da009401680f501ba03cc040892901c6000c236802f0d0212fc63986f7157e2b2455e8bfb192e308c5ff803f0952060459783e7016209ac44f88a1183500fe016818100a209b422284391252000c3408c73157a2ffc5618b871592325c55f8bfb0dee12fc236802d01e603bc071826b04ba16644e1820f0c32185c352889f02de23e42ae87a510d211fc50d83ad1196068c025887f0a5d00be028803f005b01441368379004a00b4017895880bb12a41f18b62805f0144136802d00ba00940178133028620641b9826d12de02046688099058e193c670402f80060144136891d00fa1a046398ac9065600b4012805d030e018c1b9808119a221ec163864f005e1a5c67080d30a6e210a016c05d00a209b4012800300fa1a042bb8ac90656027c40b8373005a04cc56c80a7011a3342016c18700c6029c5bc802c814f2da40e38a4e805b00b440b8d6502da29040078b69054a05ec56c409f800601f4340857715920cac0db84bf157e2f142b98ac119562af45ff8c23192e2fec561805104da24a402e846d0dee254404f84a906e6316c59783e7014e060c0588537114202b2058cd45119d02b65c3800318fa2fb44f38a630cd6268414d8579097606b44ad40a780a209b42368929000601f434085771592308c25f8abf178a0cac64b8abd17fe2b0465586f7013e12a41f38b2f07c60dcc0db818704ba01d41d680b116c5027e136846d000615cc4948439088a027c253808f10d20d5c63e847f0cd612ec1ef409f84da111421c846d000606dc494825d094e023c433886916e1023e47c88bd112501f6028827b00bb0174028829104d90176028826d06f2009402e805104da25141b9802500a209b40c9807d080621045b1812d04ed01f60128399060a2114194812d076a10ac2e8405d804a058402880ad04da11b400183d71252112c2aa81430e0a359c100807d165e0f9c02e8187132e26545e28bff064201c203ec44b1252000c04f8c0280bb09b41f38b2f08da0f5c2258929000601a403a8e010ad6272c4e982471686060c6b384cb04aa1c0c0e88695135a213c6c58a1480a30094149805d00fa0de4028405d80fa03cc07a80dd004a0a04040805d127e009403e80dd01ea03cc040805d1889)) (q (ReplayFast.packedGroup 6 0x12a45238a4918462fec6008cab010e01fa0b0c8190186044c051838903f603cc097873119f505761ba800082b70324004826d02b200043e780fd07ae00bc34280a50e5617fc44e889f11422afc5608ba1178a32ac11a82390ae603040cd856314e60e444d5878500a10566000844902ab114c064415397f62e8425f868b047206640cd8c69143629744e380610aa2133205cc0b90825000e0018c668297000c1604143800618e20a0c00302a5036e00180da8013000c004413f80062bb209ec003064901ee001807a8277000c205413980062f7a09bc0031a7d04d600184ae8263000c0b2412d8006082a095c003185104a60018284824f000c0c4412580060572091c0031731046600181188143000c05040a38006028a08fc00303150456001818e820f000c0834113800617d2086c0030c0d042e00185f08213000c305410380061822080c0030bed03fe001819081eb000c5f240f380062f0a077c00311c103ae00184a081c7000c13840df800621e206cc00307710356001815a81a7000c62f40c9800609f2062c00319fd030e0018166817f000c0b140bb8006099205bc00301fd02c60018384815b000c0ac40a980060422053c003143102560018094811f000c1c0408d80060452042c003032901e600184a1060e0d341748b8e80cf12dc33e8530803b01e40368bb08003000c00e82650006000404284bf003a112c033846b011d019e0018085000212fc00e844b011e000c00e8067178101a60018bc080cf02140008951011a027c2308467089612fc00e80991ab62afc5fd8491158232ac55e868107f6019c53d806915ce28f423f897680cf000c3c2879900ce0e14508856c813f000c706408d80060214000844b097e0074046808f94262f02046c003003a02140008bc108c2119c15e844b097e0fec3428127014a2b0444e889f11ce32ac36987830ef102160018b99003b000c000846d003a12fc37b8085011a01f462f408d80060004236801d0dee12fc042808d1ab62af45ff809f014e2b046558681088a10e404783fb0151023e4df8357011d029e3fb8590813f000c04f808518bd027e001809f003a12fc0008085011a356c5608cab157a2ffc5618b871592308c2d18abf17f61a0437b846d07f6284c05e89bf088a023c1ab886710d2227423f807318fa232c47d82db152e283443f87a7070a017c54d8083041205a204fc003003a12fc0008085011a356c5608cab157a2ffc5618c111592308c34086f7057a1e4c5898c6701c2089441d80bd137e1f8c0b5408d92a2023404cc00315d50236001811918be000c25f8c25157a2ffc5618c110dee11b45098445158e18e2042c003003a1bdc0008951097e11b422580851ab62afc5648abd17f6308c5ff8491095202c41f383ef113a228463e8357015e23f419082511c1902160018001003a2544042836915d5021600180010896007437b8951097e11b43938abf15922af45fd8c2317fe124425480b119860f9c1f7889d11420d5c63e88fd141a09441c2407d87f61a14604401d80062554001828500060004225801d0c1611b41fd84a9148e29145248ba117f62ffc6008cab00fa01fc3c28799010a210c3f0821f0c6e0a9c01c8ca0810f1e1434383d70922234c2b882f910fe06f43818dee810b1a1c1c383d709222ffc12380670e0a2b842b681a112d6228411b407f8d0e2fec5d083d715ce014444c889712ee2144432847f0ada31a421382d90246371203ec0030002007430580371982081c39c83b30017000c051800a806f112c1eb846d07f612a45238bfb092229246558a4517fe1c14190803715ce0be423f8bb500fa14a4369407d89c6371201bc46d08960fec2548a4517fe1c14190824715c20f5c5238bfb092229246008ba11846068444e889f14a22b8c3cd807d10861f843ee823b0a2e19fc0ce803680fb0f5c24888d30ae20be460b8889037a077454c80770c99007600e80758006255200ec003000211b400e82850f260f5c22582bd07f612a45238a4917f632ac2e78ded084d0076001828500020f5c22582bd08da0fec2548a47148a29246118bfb048e2ffc6008491003a1e0c03a82f90fe218da00ec003057a000422583d708da0fec2548a4717f6234c4288a4919562e84573801d007218e203ac00307ae173c15e8ded09220b7c65e88d30f060d0444482f913261c0c31b81bf153213943f7804305590006001827d000600041384069965e02fa033c2f90ae207143244001800600bc01a82bd000212fc1368c25157e2fec4698685014a228444f889d158232ac55e8bff1586304460286f705be12444288c1700ce1fbc3f4816b11d2036c2b881bf0f260fb41df8a2080cf0af441d823b0f06222c23c87788073000c1eb80dd1a7e00f43a54001800609f4001802f000200d41384001800609c400182bd00721fc4017826d0d0a26045618c1110762af45ff8c911592325c55f8bc5087e114425f86f7170a00043c980da80031bdc23d81511aea10f45d9800101f20a1a028c3ed1675013e0738bb0808b000c05182ef054e160a01cc00304fa000c138843f08a2011401c800304da0f5c1fe802f006a1a1461286f70f2a2b0c659801d170e21a406d806718f9007615e87050fde20ec57b8afb18222ffc655808511fa23ec31b8869113a007467e4039800600e416884ab0546) (q (ReplayFast.packedGroup 6 0x4e40008091006e009c37b826d11e22af45ff8ac3170e32445648c97157e2e8424d81630c6e23f447d886502aa029c0038201114e096469b8232800f00dc00080270dee024413688f11586324455f8ba1170e04e455e8bff02c618dc47e886502aa029c434849b1592168c34280071412023a003ca1507ea066c0f98239037603e40034155893609b434280090f2605545ac4163806e126c09c8001004e1bdc13688f11592168c55f8ba10d0a11cc23c814318fa2834047414387ea066c0f98245046504e60488143019102463f7813901860b441f884050121050e01b81630002009c37b826d11e22b046558abd17fe2b0c6488ac90b461a1431b88fd11f62194434841d0286023c0538a091416283c50a8a6107ea0e8c1d28de103e6226400e81bb0f1214043098aa482c7116c09c8163019104e63f087ef027205b46b280c318ca03ac09b83f116fa379c3a64163806e0004013847908e61bdc13688f1158232ac5618c911592168c3428143014e023c23c84731412282c5078a1514c20fd41d183a51bc207cc44c801d037e093c0dd87830a0210f20a1c0c307e2023c1cb8a0901d6285419481770736076201bc001012a00dc060c375005d029e26880c0806f000401b8095821225e201bc03700f30a8c0628b68806f01d40538143001a1c143f78095005e00dc0a480790251057650d8391152e2cc425b84fd1546104a03cc7930fde0fec34384a900f229245258865180231b4608838711ca20ec0accbb1085d029e0a18001001a1c143f78095005e00dc08680a300ea056409484a9028a291c5228a4b1742091c5ff8c110c6e320447e88fb107621a42448433135602bc598815d071a080445380a7045a058606e808482bb02ac4548203014d01fe051807f01e5050e000802f006e0254089812907f612a45258c11149232ac6368c01148e2e84522812300ea030c0c981430f261a1c5738897173601441c3886502aa20ec3f087e311c623b40ae815b082a08041cc8a23146a2b5a0aec7e30d0e21546f0885704a22ed4036801d06a22a9c26f84d31541056e4328a1b06ae299425c8b7282ab10cc2178a6516e6145c28881ab038105262688ae1029209ca082c01d168e26ec5c388e500be2ec204ac095000200bc0c9800d0e0a041425387ef006e1e4c0aa8489086601d4221815711fa01e45a68b4f0cde19ec6558c9111220e9c42c84e3160a16e42778a5082af10dc221835680f3178c44b400d817e09fc03c800c82ab041401784a7012a00dc09480750f261fbc41d815506622bda0aac7ef0f2620ec57d8cab18da2c0c2d18af9178a110c21b80010d0e0e1c5cd889700a22394432876318d22ec458580e709a214d41f284b90c510416000802f00ea110c21b809502461c14094810d0326129c3f78037028a055441d848908660d5c47e8b53169a325c6558ae7112e224433f8859074e2c14101810517d9055601780750886048c3828129021a00dc5818c97015604cc06f80111765051605180ab01be02b4152863f05de046e1ea840c8157028c0428137027a2f7458f40958002044c0298137007a03740948123005e01d42218437006e129c0a187930d0e02542448433106a0d5c44b8b1d164e2c6c5d085a317fe0e1c31b88f711fa1a7c4548b31144e05143c540538186201c0798b7d19aa03ac029874c812b000401781130286129c094812300ea110c21b80370f261a1c04a883b15ee2bec5ff8c6d195618dc5cd889700a221943b18c6914ca2c2c5b984b70972216204ac129000200bc08981430d0e1e4c0c984a7024601d42218437018600dc3f087e902aa1d8c63e8a6504a21d3c25c8157178a025406e80a9026e02341f280ab0a96319467a85dc812b03cc66a80eb012a1d3418382c90235055e5358b1d044a2dca0aac3bb037a21a40288399164e0c1465d83d08287050c03fc137011a0b1c2848044806f00bc236812280371e14057400182ae006c03f86f3097e00dc000815508921f3c3408721157e2af45e28bfb17fe234446987d50b6a0c844278571176a1cec32481cd01d215620abc15702aa11b40344157803601fc37984bf006e00040aa84490f9e1a142b780a5157e2b0444e889f17f632ac34284bf14260fec23386d30f0a15c2068c46701a101fe094815500ea000401b844900fe048a01bc155006e055c0818dd2806f04340aa801b02ae048c03a8037025105661fd812882af00041ba8155805e021c00d802f0de612fc13686850e422b0c60880010f9e1fbc41d8793003600bc37984bf04da1a143908ac3182200043e787ef10762afc5fd8bc51742055446985cf01921d4c25f80fd01ee1a2c1e684cd14b60d020aac155000103060a485be810f00d4071401b803600041b680e30182000400d808706da00d2060c0870002006c1b680010036252c1ac8d18810f006c1b880008037006c05d801b010e12fc0ad815908da284c069401b82b600041ad801b010e056c00080fd097e05643e780690d0a1cac2ff80a5157e227c4508ba114022f145fd8b5d047208d407b83cd0aa20c8c2f580c104c6084200dc08702b6000407e84bf02b21f3c37b815706b615bc55f8ba114022f145fd823901ca25941e6834b0afe17ac011855116ba006c4e08322810f048c03a815b00020d6c0ad8159000205740b0812900ff11b400087cf07f6) (ReplayFast.packedGroup 6 0x1d8c63489b114ca2cdc585892102720674115824d0b72101c11e851b148500ae02d8685000200ac01480e307f6126c0c9800308d6027c03f86ef0dd201146ad831315922b0421b84430b4632ac01988690ec600344d8807a8067064c022868507f629ec449878d1096045c1d3808916fa18840198314808b0404051804480ff00ac04887e100fd024602d8685000200ac01480e309361c945608cab157a2ffc56485a3000611ac03e8443086e0fec47d88fd10d2219c3b18c69136224840ce8593114a055c3a7811680f70674490405b8052048a015c00306d2038c014c02b00060d6c01480d3005204a437b802b0006016c40080ac80b7016c080832f0052000402d81290dee01ec3408729157a2ffc0018b8510d211ec47d86371592308c55f8bc501de00ac08b81350e9e0f8c3b684a9082a110c0ab879f015100a601580b10dee01ec34287291592308c64b85a300b6000c23d83fb0952024408c8b7d0052200408b402988f61bdc34287291592168c64b83fb184612a40488abd17fe2b0c6488001170a23ec434841d0f5a00a41d281f71486147c48781178202267a048c037070e02441118437088631fa058c00100b6025203dc00100b600ac001810318b2210c4a287e11be601ec00580d3015b054423d800109361c9c5648ac3157a325c6488bff0a5a32dc26587070b8218dc5c288fb079e012c0e88ad11545002e051813503f2002a022c1350236011203dc00100b600ac0818c59128a210c051828f023221ec03d8b7d0b061ecc5e540a9914a0572048c1470a25011605182ef054a04ac022808500bb142409b405b80060da4015c02b00a7021c017404d970e26ea015c0c900060d7c0154037829a27b2002c005046d00ae01786f700061fc413686850e522af45ff8b8515863244564897d192e0004432802b02a21c1c026843c805700bc37b80030fe209b43428729157a2ffc5c2886910ca11ec31b88fb158232ac5618b87157e2e8424d800902aa1e4c5ac841d0866056c1fa87de8007016c034805b017600dc0008003010e014c0c9805b0056126c2238a130de61a143948abf1742126c00380d11616119c2308a1b178a03f42cb84470d162b04655800107f6164c30c8589047a124c1ab8892805709fc05f883301220854075834d0c9e00aa02dc05b01a6014c01b8cb9158232ac55e8bff1592308c2d18abf178a016c02e8003010e11b4379832107f612a4220843506360c742c480ad09ee02a2056c685000200342c981bd1352183408b81f281532ffc2cb80811086040c2ac853503761922040c7e10d2e23f43a7835680b7017401b8003010e11b402986f3093603f42238727157e2b2455e8ba114022f146118bff12ca0394254844701fa08e41cf859706420f9c6348c7d0e8a27ec249830300b60c8a02ec001006e000c043805d0232020202ec001000600dc043819300ba024605480ad060e09dc422882d19c1017601b800300a61bcc043846d09361c9c564828f184601740b180370006014c379808709361c9c14780910d022b046558003006e021c05884a71412225c43482aa82c7000c01b80530de6021c236849b0e4e2b241478091157a2ffc1908c230f1a058c25480b1110a28244b087f51549058e001803700a61bcc043846d09361c9c14780910f1a2af45ff8097141202c20a5cb63015217a204bc6f306420aac55288690fea2582048c0ef0206210c34b802b0d1e04da03fc1011085014e00181010821009e0dd81f2801b000463485928007000c1ba80c900060004013800d0fde00dc24d800301fa10b41ba8c2504da1a1455f8ac3157a17fc5d08bc518222ffc2638965000e0f7c41d87550fde0d5c3c189610e8a11e4634400d80060004006802786ea009a006c0370936000c07e842d06ea3094136868500122afc5618ac117422f146088cab12ca0ef4003879310760144245400781fa025a001c00d017600dc0068001000e014c069846d000632e4615800d000e0464001846d006e000402986f30fde33545be874d0592254c3428cb915922af42d18bff11f6258444d8869005207dc03183b505dd014e08c8cd516fa1d3416489530186014c403810b19c21e4c18280bb01a61bdc567400d800e00dc048807f001a126c3798727157a2ffc5618c111592308c64b87ef08da284c4b083210c6e12a4434888507de20ec2448433085e0d5c4d882011712318203fc091006e126c00380010186052c03f8d5b1592308c0b184a91426064c1f180ef089a20ca0b1c037000e126c03f8d5b158232ac5618c111592168c3c9814b0186058c003846108ce1e4c01b8681000220ec2528193091210cc5cd8897044a00c44318865147a0e6421783a903aa26c4490414b812200dc24d800708da30945098ac9184612a41f18d57026e052a048c091001b01e4006416391de29ec0344091800e110c21b80370936000437b846d184a2afc5618abd178a32445ff80910fde029c4b083210c6e23ec434876318d2299459b81390b7209342788bb1097603e4203413989c62a8a048cabd17fe2b0c5c38c11000e11b401b86f7018601fc340879301221f843f181390e3204dc5be8cd50e9a0b246708307060a003c3b682a504bd04e63408ac119562b0c5c383fb00a229ec573815a81231e4c31b88fd10d220ec219815a80ff042c03f40078192)))) (q (q (ReplayFast.packedGroup 6 0xbe08c80511941004600080110212370a008c1290246004403a4017802e0a7a013c1a901f603a40d88026802300bc1bd8010809f030c2ef816d00ae154a015c0f9009d0046017836900220dd4000802b0fc2030c03c8ad8803b35940b6813701d603ca008c0c1005e004401587f30fc2064c000805115b2037c0468ca0802300041fd893300561fcc3f582bd07ae112c00e810d00ba00444268491179a2d1459f86730cfe27546118cab09522244232862d10e2066c587823304062892008c01d0146112c1eb82bd07f624cc3f987eb0fca12c44c78a5114b62ccc4f18011044e12a45238a4517422f145fd824705be234403d8003010101ee06e80f9010a133409984130b5a2eca008c44b07ae0fec1cd8851033602ac46980df168a004414e83aa803b112c1eb82bd07f624cc3c98687179a213442884b1131e089c044807b01ce007202dc20309be011c5c08234809b1734026806680af000440e81ca80a3000415282a70546037c5eb8ad88043049c09e4017802e00840fb402b824601d40008057127e00bc1b4800100ae24ec1eb893f057a2444028879310762be457d8bc518da00ac3878113018603d441385df025213ac2a586870a5e0d2c03180dd01e50146000802f00ae24ec49f80510002015c02d893e80af015c091409183fa216203fc3f90d0e307202bc05700fd016e1bd802e80af00bc1bd800100ae016c0848c4080b700bc1b4800101221e4c017893300ae064c1ba807502520fec34380ad0266049c06180df023e024c00882a505e2025c20683bb07b224243728dad0c4202a45258b231736026c0a4805b0951026e054845f0946026c04f883b033612245d640ad800200bc02b819306ea2b645eb82a70bca0e5c07582ee813f26ec04f81f31076093c129809a815332445c389a70b7e23942cf409f93a226ec0f98245045e1434119409b96062bdc2d18c75000a269c2cf85be812f0d1c193409381be0a942b44091805e0da4017805700ea000409480a3021a064c1ba80ab024e037c0488dad0e5e13642a4409180022de408686890e7a1b3c0d9803b17ae24242d2890c80af015c09140898d0e24a422583d717d212a403d8a47149203e40738bfb180223445a388a319d1015e03f802f06d2015c03f407b87f61a1c2548a4714922e845e28c011956000c0028089112d015e15e802f1252015c3c9883b15f632ac6368b031846168c57c8bfb178a01ea044c55910d61592015c2bd005e24a43c9883b15f631b45818c230b462be45fd8bc5005604a2043c28312e10206000853f00a622aa015c929057a112c1eb88d310a21e4c1fd8687095202f4002805f08ca00aa03dc0010f260af449480750252112c1eb83fb0d0e234425480bd000a2c4c02f889b08b611945f3802b8056039c2c54057805e330c03d8001005e0da402b407b821a00bc025805186ea00bc09483fb057a043403a83d70896028c494805100ba20ec57c8b0315ee2c045d08bc517f6308c63a88d30922234425480bd10a2119403d87010df625c203dc00118d22cdc03d808502660a0c2df84c7115501ee1eb80dd007201c44358673037e13e432b405d8146051415182d5018a15a404240518002028c08680f500ba03ca025cbf90003012c000891d005d012e48d8000808f137c271834a80671ca464485b2801b110c0494003886e084a000c03300060d840488069001a000404880ba8003021c019800301061e6434083f90002126c6ad8a7b157e2b245618ac110d2219443385a3170e32ac1c381f5071e37842d9852f11320e9c0258046801b02440348051010e1a140198103012202ec24d872b157a2ffc5618c91017e1844379800d0642284c21b844310861f8434b808112c21d3c2638867012e297c126400d810e1bcc34280330206024405d849b0e562b046558ac319222b242d1800307f2119c23084a3001a29ec57388ef012a285404489ad00f5025656485a3157e2e840cd8de10472018c0b0400d8066118423380870de61a1408180910176126c3958ac119562b0c6488ac90b46000c1fc82e30f0e210c1c78de10fc203440068a670c32138c1264091800600cc1b08095010e00cc0018051047e012400080910d560db4405857511bd025604380030066126c1b08091810e00cc236800300a208fc02486f707f2000406f80990d021e646ad8abd15820db40c98bff19562264425812d11ae2d9444d8305085623ec3f08352811300cc0688a670c36138c044873f04990226585800300660fe4000861b10b2138c44888650499021e0008051012901fe0848c5880cb19ec27e85cb1131016e21b81050ec5014e219806480a300cc1bd8002808b0e3c6f08858806700bc043803306e2000a019c0530192000c000892300061e5413683fd005e1a1424d872b158232ac44b886500a222645738ac3170e2b242d18abf00021bdc0198083070e16cc087860d071e0e9c0dd820c806700bc37b80030f2a09b41fe868509361cac5608cab112e2194028889915ce2b0c6088c91157e2e8400080db0fde20ec244842f14ca093427485250d16215c2c38201005100ae0828a1a8053305422b4003805202ec01480e300060d6c0148069000200a4071805b0936000c23583fb0d0a00ac40086f300fa1c9421b8443157e2b245618abd178a168c6488bff01360c84145886910ce) (ReplayFast.packedGroup 6 0x153c3f084f308a615fc35880e511562cc41c8878b07da001200fc19d0c3500761ba8013800200443428013003e0ff400e8035009224d445a80990dea32e40418799148632cc2ea8ac9158600cc27785a3170e00e40fb8067161e0ea46dd401d800200740178029179100be000801112621a14009879507fa007c00e80c909361cac5608cab1132212c01780db0dea32cc4318ac90b4600dc5618c11192224f40218077009a1f8431587170c3a0a5c46f404d8002004437a80c9127a24c4053883b176210bc46f877310d616e4114829680870044000801307fa24c43ca801d003e032401780db0dea32cc431868509361cac56485a3006e2b0c6088c91157e24f408781dd03ee13941c781990b3e15ac02187e10fd6242c438889b161e2a845124043907616e424484330ee62572017c0110026020c3ca893107fa007c342849b009a1cac5648ac31582168c5c38cab021e14bc2d9889711321dcc048803880530d94009401f8022004c34284bf003e00d449582bd0e562afc5648ac315822f142d18c1119560ff43ca878f112e226401b883b0ede213c0178029028212c44c78a5b162a00e403b855b1762133405c4039802200041fe8685022100a600080110d0a12fc3958ac1195603b41fe889915862e1c56485a3157a020c014805f0a6213940ee81f712ae121461e86eb09a6228c54d402f802200d415e84bf12561a143958ac318221e5441d8ac119560ff444b876f1592168c01b878f157e2f145d0802f028212c43f2802b0e8a0b641ef855b00320c5a017c01100021dbc56485a307fa00dc3ca8ac3170e1a1404184e503ba00bc6e0852e806f0044342806b095900be5618b870b661e5c0378567005612c200fc011002624bc1fb801d009202745648c23017a007c04c8029802202745608cab15862e1c56485a30d0a020c3cc81dd03ee038402f80ed1861007e00883f7125e02745648c23017a168c55f8ba1097e1a142258a130286330c232807f000a286c0df8011097e112c015874a803b0dec009c01100021a1400e801f006a24f4064849b005e24c43958abf15862b045d08b87195600dc004879300be00e412080dd026e03fc093803d007e010c5d8814703fe004c11a846f08ea00a2021c01109121e4c4988685161210bc02188971132015643588590c2e0172021c001127a090408a805480270044244849b0d0a24c43958ac3170e1e4c02f8ac119562b2464b8abf174235d45d986eb008601741f6856b0025017600887931262225c44c8773074e12dc5bf405580020f8c5ec82f480870044000843309121e4c498842f015e02ca01fc011158232ac24d868507ea1f7c04a40398022000400e801f006a00dc00487930192126c34289310e562b046558ac3170e30445648c970b4600bc49e883b0fc21fb43f38339066e121c01c84b300c6077a01bc0110002007c00e80c9093600d434289310e562b046558ac319222b242d1802f127a054437a87f30b821614053803f006e116c25983e3175618ec457804311ae212c44c88930ca6015201bc011003e00d400e80c9093600bc3f986f50d0a24c43958ac3192205442e080a7007e0a0c2df85851592325c65b8c110b462afc5e28ba11aea00dc12e8be300aa20ec24484e912ba08e41c9877303ca32ca02ac7890f06257201fc0110d0a24c43958ac3170e1e4c27784f116b2017c0ac402f80020d1200fc01d003e017408c83690043000401f401f80a2017408c8ca0803b00840648021023200741b4802f0206028c0428133003e07ec095401f80220fec2348927097e1a1437a808b14262b245618ac10872111464b8c91195635d46fa852d0b0a06f45f6839118d201cc4c48b31003e231c2b68a430ed6224a00fc0010022249c0458abf17f62f1425f86bb152e15842c482090826007c05b402f803a0da40178101000200741b48db7005f0044000892707f61a1425f8d7f158232ac4df8ac319222b2464b84691426111421c81510dea16146ba852d037a28546348b0f0e8a2f443ff80868043004400e868500ba00d44c08ac915862b042d18c97170e32ac010802f0fe61fb43f3810b0f26017c1998339066e35d401c806d00aa29945d8802b16e607fc4ba84d30381015600880010fda249c58b8db51b1900e60088d750d0a1e4c02f8de100ea3652017c001002200d43428981158630446488ac9192e2afc5fd82bd124e12fc187883b0f261e0c0a081510dea16141418cb7015e2ed459986bb11562a5c0528d7508a211d463e40218022007402e80350d0a26045618b87182232445648c970b462afc5fd8bc517420af401087e10fe61fb43f381410f26017c19c8337005e01540088d75097e037401c83df08a201d60e086eb176501560428beb025500be008868500be018c0758de10a5e035402a8bb2804300040088035057a249c187883b0f261e0c0a080a302a21bd42c282830b8202bc5da84eb1666151c1e586bb0d26191c54b401d805e0044342805d006a260455f8ac315822fec6088cab003a0084000801117920144062880517560bd409d80eb0a7205b2010c001002201444138bd70a7204fc062811c803b004400082bd1792249c25f802110761f84047801d1412282c3f287eb15662ad44d5884d0922232c1e1841d0c3222aa010c001179201443c98021023a04ea02ec28f0021)) (q (ReplayFast.packedGroup 6 0x8e411a8ac119562b0c6488ac918461a0400e801307160fbc0d383a9095222643c6878500362a945da8a3f15de120440182490b39004e0088007000a126c49a8d5b157e00840348011000e001449a849b1ab62b24611800f088e12a407e8abf178a165c5d08239158232ac2328227142a006c58780650026005450240218022001c000800f01fa126c5e2859717f624d41f38c69166e007c3e7857f008e22aa00fc001003a2562007c011003e00140348005001e034a009c007002200043408ac119562b0c5c389350391003e0088007000224d40098ac119562b0c5c38c911592308c64b86f5003a009c0a884691bea14b41b08cb70b0a00a41ca893901321a0400784a9004204dc01e802b07760f3c1cc8893115e212c46b402b8022001c00284430d021d8c63e856b1362006c25d882103a1003e0088007000a1a042c283ef07ce31f450d89b10036003c25c85310a4e010427681d0801f1614669800e80371e3400d40298022001c37a893500262b2464b802708d22b845618c9102a2161465b8c2312fa2afc5fd844b092212a41f783e718fa27ec05783010ffe0cec3ba85c0804f000400e89590022001c00e80250092330c0038011089624d40098ac918460fe42548465017a2afc5fd8491158232ac5618b87178a2e84340879900de03b40708897143600ac358807110d62a5a012c0050002205c02880250eda125c1828ca100b204da012c0050295007e24d8016803b001c1b48019800e0dd41bd8001000a03bc02880f1024e04dc1638a4f05e22de449b4017800a034a009c967002100360028068800f09b4002c00501c6001405d8013000e112c006800980020022003c00100220014009849b001a1c540808c0d000e284c1b6836108b6013a009c00706da0004008849b0d0a24d43958ac119562b0c5c38ac90b46003400383f70026112c21b8443127202643cc808300fe29ec44c85b3079e2934022401380220004006849b0d0a24d43958ac119562b0c5c38ac913ee168c00383f7000a284c1b0845b017e205c4c682b900261e64041807f070e0b94678810f0b660a844f583c71632035a009c103108500361bd8007800a001c071400982023102003c005017600040048007088e112c1b48c4101fe0082004c009000e0da400081011b6d0026003835b000a02ec0008011000e0da449a80050d0a126c509872b08ba118c55f8335066e002408180a31882054c06e8085024a04844214009802224d4342849b0e562b0c6488ac90b462afc5d08a1307f600141c3800903363784006806d01ce30dc4d789c51242186426e40098022126c0028c691436004c37386ed0011004e2e085bf09e200b2007c5c10b0a21da003c005001e001c22380ba800f00040078005017e1274003882706a60dd408080cf0f6e031a003c005017600040088013001e001449a83fb0d0a126c07e8a130e562afc5648ac117422f142d18cab000e03dc34582350b2e107c57a83c70792183453d88930ea6005c4ac8d4f0f9e08643768a92802f004424d85230f0a2724030401386ea003e0088001000a02fc24e8057001e005c0098539104e2bfc4c6813705922df43a64013802200040288013072e03ac0078005002e1e4c05f849d126a0fec34280bb010a126c22584370886037409b808d01b21cac53d854d15fe00c45618ac117ae0e645c38cab0e9e0eec5cd8c7d17da02bc582805480270004008800f000a005c3c9849d00261c544138b750176126c53d88630c560c640c940178002127405f8817106604f45b44013800a004c05d400f8002001424e80bf00ae014405182f505de04f41ea82c7059210343a683af00760e5c00740138022000449a868509361cac5608cab15862e1c55f8ba11426001405f83fb0f2614e44728a7b007e0f2457a841f046a03740158085162e018c0e44009803e02d2002c011000a002401a836d002500260008011000a00d40048101181a005c3728019014607ec095840f010a0f8414781068033000400880170de21bac0098005006a00240808c4108921f3c25f89351ab6284c55f845f08ca2fec6964017800200440098005006a00240808c4108921f3c25f8c0d126a0fec342872500fa2afc564845b08be1194234813114022fec2d183530922234c17b8851109e089c50d89e70032005c19140098022001401a8013003a0d6c004401d802200040028035126a32e45648c230b462afc5fd8bc507f6004c34284bf0f9e112405288d3017a284c428884f08ca0e4450d8b310032162401240198022001401a83fb00261a1407e8026801300044ac800580260d7c00e80c900260dc40008011002603f424d842d12621a143958abf178a0f7c5d08965000e2b046558ac318222b2464b85ff003a001400486f500a61344014883b0b6200bc00c8bb302be32cc44c83c90eb60dba017c0110002007400280090d0a004c2168931093603f42ff872b1586304455f8bc500a61344014883b0b621fac37a83df174225940038ac9192e168c5a38c5702be31a45d984c50e8900a6008801301fa126c21689310d0a1cac55f8bc507be2e844b280071592168c3c48783068202bc52d8c7d07da06f45a381f300323752002c0110002004c07e849b085a24c4342872b157e2f141ef8ba112ca001c5608cab1586304456485a317f600743c984bb16b2) (q (ReplayFast.packedGroup 4 0x2fec5d08005000600e4000802d005603f44b28015008a08e40198035005e1f3c2bf80070012002e024804b025e03340658013006e0d4a004c7cf158232ac55f8bfb178a00441a580430f52003a002c003004a01040184003804e00145648c23007e00a4019801d0006005c010801f07c6011a002c03d0052009c00280410131000e0018008800b0014001800a8093000c1ce4011879a0042003c5eb000d011e0018134808b1ac40084043800a10ea020c049002100fe1b08006807b356c00840018002000c413403b800a028201cc003020100de0008904806b000c0794033800a03ba018c001000622d2017c001188100b600180c28057111c003402986b6001a013c369000d008e24d80108043112c003401f8952001a00ec469000d006e00389350021004e2ef8003800a000c069400f8022000400386190d0224d446988d110a222ac5988b330722006c1f3896c800700440028001000e00740098103126a003c07e84470936310400687cf01161bd402d8abf15922e845e28bfb192e08e407280030b2e0f342bf85eb0b36008c455814f0b322cc2009c007001e0d6c009401586da001a009c011000e003c07e8447093624d46ad8abf174208d45fd8013084a15fc00f40138022001c000849b001e03f449a8d5b157e2f142cb84471742) (ReplayFast.packedGroup 1 0x5c011801b001a000c00c8003000a005c003803d007200b401d8085002e00040054007957e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  intro h24 h40 h60 h80 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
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
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2807,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z621,Z3528,Z621,Z621⟩,Z1426,Z2071⟩,⟨⟨Z160,(R u60 Z3055 60),Z160,Z160⟩,⟨(R u80 Z819 80),Z3677,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1579,(R u60 Z2240 60)⟩,⟨⟨Z269,Z3239,Z269,Z269⟩,⟨(R Z1067 u17 17),Z3831,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1789 u33 33),Z2400⟩,⟨⟨(R u24 Z356 24),Z3351,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u24 Z1222 24),Z1943,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z676,Z3566,Z676,Z676⟩,(R u25 Z1460 25),Z2117⟩,⟨⟨Z185,Z3109,Z185,Z185⟩,⟨(R Z908 u17 17),Z3713,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1606,(R u41 Z2289 41)⟩,⟨⟨Z291,Z3273,Z291,Z291⟩,⟨Z1114,Z3861,Z1114,Z1114⟩,Z1833,(R Z2456 u40 40)⟩,⟨⟨Z474,Z3412,Z474,Z474⟩,(R u25 Z1293 25),(R Z1975 u118 118),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z2888 u88 88) u116 116) u118 118),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z724,Z3612,Z724,Z724⟩,Z1511,(R u105 Z2152 105)⟩,⟨⟨(R u1 Z212 1),Z3167,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z960 u17 17),Z3760,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1728,Z2344⟩,⟨⟨Z308,Z3299,Z308,Z308⟩,⟨Z1187,Z3877,Z1187,Z1187⟩,Z1866,(R u49 Z2491 49)⟩,⟨⟨Z520,Z3441,Z520,Z520⟩,(R u25 Z1344 25),(R Z2002 u40 40),Z2742⟩⟩,⟨⟨⟨Z139,(R (R Z2996 u121 121) u124 124),Z139,Z139⟩,⟨Z776,Z3645,Z776,Z776⟩,Z1557,(R u105 Z2207 105)⟩,⟨⟨Z250,Z3211,Z250,Z250⟩,⟨(R u24 Z1006 24),Z3792,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1757,(R Z2378 u109 109)⟩,⟨⟨Z333,Z3322,Z333,Z333⟩,⟨(R u24 Z1206 24),Z3903,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z1896 u33 33),(R u113 Z2556 113)⟩,⟨⟨Z567,Z3467,Z567,Z567⟩,Z1392,Z2028,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2815,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z633,Z3546,Z633,Z633⟩,Z1434,Z2075⟩,⟨⟨Z173,(R u60 Z3066 60),Z173,Z173⟩,⟨(R u80 Z823 80),Z3684,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1584,Z2254⟩,⟨⟨Z276,Z3258,Z276,Z276⟩,⟨Z1072,Z3848,Z1072,Z1072⟩,Z1798,Z2413⟩,⟨⟨(R u80 Z381 80),Z3372,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u24 Z1227 24),(R Z1947 u40 40),(R u60 Z2639 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2834,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z681,Z3575,Z681,Z681⟩,(R u89 Z1484 89),(R u41 Z2123 41)⟩,⟨⟨Z189,(R Z3130 u57 57),Z189,Z189⟩,⟨Z923,Z3719,Z923,Z923⟩,(R Z1629 u16 16),Z2300⟩,⟨⟨Z295,(R u60 Z3277 60),Z295,Z295⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z3865,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,(R Z1840 u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨⟨(R Z480 u9 9),Z3420,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u25 Z1298 25),Z1989,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z2892 u88 88) u116 116) u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z738,Z3616,Z738,Z738⟩,Z1515,(R u41 Z2171 41)⟩,⟨⟨(R u65 Z225 65),Z3178,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z969,Z3764,Z969,Z969⟩,(R Z1734 u33 33),Z2348⟩,⟨⟨Z315,Z3306,Z315,Z315⟩,⟨Z1192,Z3881,Z1192,Z1192⟩,(R Z1870 u116 116),(R u113 Z2507 113)⟩,⟨⟨Z530,Z3449,Z530,Z530⟩,(R u25 Z1354 25),Z2015,Z2746⟩⟩,⟨⟨⟨Z148,(R u60 Z3006 60),Z148,Z148⟩,⟨(R u80 Z807 80),Z3652,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1561,Z2223⟩,⟨⟨Z257,Z3226,Z257,Z257⟩,⟨Z1018,Z3808,Z1018,Z1018⟩,(R Z1763 u97 97),Z2385⟩,⟨⟨Z340,Z3326,Z340,Z340⟩,⟨(R u24 Z1210 24),Z3909,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1913,Z2575⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,Z1402,Z2059,Z2792⟩⟩⟩,⟨⟨⟨⟨Z35,Z2819,Z35,Z35⟩,⟨(R Z644 u9 9),Z3551,(R Z644 u9 9),(R Z644 u9 9)⟩,(R Z1445 u124 124),Z2080⟩,⟨⟨Z177,(R u60 Z3074 60),Z177,Z177⟩,⟨(R u80 Z827 80),Z3699,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1588,Z2267⟩,⟨⟨Z283,Z3264,Z283,Z283⟩,⟨Z1083,Z3853,Z1083,Z1083⟩,Z1809,Z2425⟩,⟨⟨(R u80 Z394 80),Z3385,(R u80 Z394 80),(R u80 Z394 80)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1957,Z2644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z693 u16 16),Z3591,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1492 89),(R u41 Z2127 41)⟩,⟨⟨Z194,Z3140,Z194,Z194⟩,⟨Z928,Z3735,Z928,Z928⟩,(R u80 Z1651 80),Z2333⟩,⟨⟨Z299,(R u60 Z3281 60),Z299,Z299⟩,⟨Z1148,Z3869,Z1148,Z1148⟩,(R Z1844 u40 40),(R u80 Z2471 80)⟩,⟨⟨(R Z484 u9 9),Z3428,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1318 89),Z1993,(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z2959 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z742,Z3620,Z742,Z742⟩,Z1519,(R u41 Z2183 41)⟩,⟨⟨(R u65 Z232 65),Z3182,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z979,Z3771,Z979,Z979⟩,Z1749,Z2369⟩,⟨⟨Z320,(R Z3313 u124 124),Z320,Z320⟩,⟨(R Z1197 u88 88),Z3885,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1875,(R u49 Z2523 49)⟩,⟨⟨(R Z536 u9 9),Z3455,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1366,Z2019,Z2750⟩⟩,⟨⟨⟨Z152,(R Z3025 u57 57),Z152,Z152⟩,⟨(R u80 Z811 80),Z3660,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1568,Z2232⟩,⟨⟨Z261,Z3230,Z261,Z261⟩,⟨(R Z1039 u116 116),Z3821,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1772,Z2389⟩,⟨⟨Z344,Z3332,Z344,Z344⟩,⟨(R u24 Z1214 24),Z3916,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R (R Z1923 u97 97) u109 109),(R u49 Z2587 49)⟩,⟨⟨(R Z587 u16 16),Z3505,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1408,Z2063,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z667 u73 73) u109 109),Z3559,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u25 Z1452 25),(R u41 Z2090 41)⟩,⟨⟨Z181,(R u60 Z3078 60),Z181,Z181⟩,⟨(R Z904 u17 17),Z3706,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1596,(R u41 Z2281 41)⟩,⟨⟨Z287,(R u60 Z3269 60),Z287,Z287⟩,⟨Z1095,Z3857,Z1095,Z1095⟩,Z1818,(R Z2431 u109 109)⟩,⟨⟨Z470,Z3394,Z470,Z470⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1971 u118 118),(R u60 Z2648 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u24 Z2853 24),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z697 u16 16),Z3602,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1504,(R u105 Z2146 105)⟩,⟨⟨(R u1 Z201 1),Z3163,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z936,Z3752,Z936,Z936⟩,Z1724,Z2340⟩,⟨⟨Z304,Z3292,Z304,Z304⟩,⟨(R u24 Z1158 24),Z3873,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1855,(R u80 Z2480 80)⟩,⟨⟨Z512,Z3434,Z512,Z512⟩,(R Z1340 u94 94),(R Z1998 u40 40),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2971 u57 57),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z747 u16 16),Z3637,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1525,(R u105 Z2197 105)⟩,⟨⟨(R u65 Z239 65),(R Z3207 u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z988 u81 81),Z3778,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1753,Z2374⟩,⟨⟨Z329,Z3318,Z329,Z329⟩,⟨(R u24 Z1202 24),Z3897,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1886,(R u49 Z2528 49)⟩,⟨⟨(R Z561 u73 73),Z3462,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u89 Z1371 89),Z2024,Z2754⟩⟩,⟨⟨⟨Z156,(R (R Z3047 u121 121) u124 124),Z156,Z156⟩,⟨(R u80 Z815 80),Z3671,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1572,Z2236⟩,⟨⟨Z265,Z3234,Z265,Z265⟩,⟨Z1058,Z3827,Z1058,Z1058⟩,Z1782,Z2396⟩,⟨⟨Z350,Z3337,Z350,Z350⟩,(R u24 Z1218 24),Z1933,(R u113 Z2612 113)⟩,⟨⟨(R u80 Z610 80),Z3521,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u60 Z1412 60),Z2067,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2809,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z622,Z3536,Z622,Z622⟩,Z1428,Z2072⟩,⟨⟨Z161,(R u60 Z3056 60),Z161,Z161⟩,⟨(R u80 Z820 80),Z3679,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1581,Z2241⟩,⟨⟨Z270,Z3243,Z270,Z270⟩,⟨(R Z1068 u17 17),Z3832,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1791 u33 33),Z2401⟩,⟨⟨(R u24 Z359 24),Z3361,(R u24 Z359 24),(R u24 Z359 24)⟩,(R u24 Z1223 24),Z1944,(R u60 Z2633 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z677,Z3569,Z677,Z677⟩,(R u25 Z1464 25),(R u41 Z2119 41)⟩,⟨⟨Z186,Z3115,Z186,Z186⟩,⟨Z920,Z3715,Z920,Z920⟩,(R u24 Z1608 24),(R u41 Z2293 41)⟩,⟨⟨Z292,Z3274,Z292,Z292⟩,⟨Z1120,Z3862,Z1120,Z1120⟩,Z1834,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z475,Z3415,Z475,Z475⟩,(R u25 Z1294 25),(R Z1976 u118 118),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z2889 u88 88) u116 116) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z735,Z3613,Z735,Z735⟩,Z1512,(R u105 Z2153 105)⟩,⟨⟨(R u1 Z213 1),Z3168,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z962 u17 17),Z3761,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1729,Z2345⟩,⟨⟨Z309,Z3300,Z309,Z309⟩,⟨Z1188,Z3878,Z1188,Z1188⟩,(R Z1867 u116 116),(R u49 Z2495 49)⟩,⟨⟨Z521,Z3445,Z521,Z521⟩,(R u25 Z1345 25),Z2004,Z2743⟩⟩,⟨⟨⟨Z141,Z2999,Z141,Z141⟩,⟨(R u80 Z804 80),Z3647,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1558,(R u105 Z2208 105)⟩,⟨⟨Z251,Z3222,Z251,Z251⟩,⟨(R u24 Z1008 24),Z3793,(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R Z1760 u97 97),(R Z2379 u109 109)⟩,⟨⟨Z334,Z3323,Z334,Z334⟩,⟨(R u24 Z1207 24),Z3904,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z1897 u33 33),(R u113 Z2557 113)⟩,⟨⟨Z568,Z3488,Z568,Z568⟩,Z1394,Z2029,Z2789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z634,Z3547,Z634,Z634⟩,Z1437,Z2076⟩,⟨⟨Z174,(R u60 Z3067 60),Z174,Z174⟩,⟨(R u80 Z824 80),Z3686,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1585,Z2258⟩,⟨⟨Z277,Z3259,Z277,Z277⟩,⟨Z1076,Z3849,Z1076,Z1076⟩,Z1800,Z2414⟩,⟨⟨(R u80 Z384 80),Z3375,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u25 Z1256 25),(R Z1948 u40 40),Z2640⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z688,Z3578,Z688,Z688⟩,(R u89 Z1486 89),(R u41 Z2124 41)⟩,⟨⟨Z191,(R Z3131 u57 57),Z191,Z191⟩,⟨Z924,Z3722,Z924,Z924⟩,(R u80 Z1638 80),Z2329⟩,⟨⟨Z296,Z3278,Z296,Z296⟩,⟨(R (R Z1144 u88 88) u118 118),Z3866,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,(R Z1841 u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨⟨(R Z481 u9 9),Z3422,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1314,Z1990,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2946,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z739,Z3617,Z739,Z739⟩,Z1516,(R u41 Z2172 41)⟩,⟨⟨(R u65 Z226 65),Z3179,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z970,Z3765,Z970,Z970⟩,(R Z1735 u33 33),Z2349⟩,⟨⟨Z316,Z3310,Z316,Z316⟩,⟨Z1193,Z3882,Z1193,Z1193⟩,Z1871,(R u113 Z2511 113)⟩,⟨⟨Z531,Z3451,Z531,Z531⟩,(R u25 Z1355 25),Z2016,Z2747⟩⟩,⟨⟨⟨Z149,(R u60 Z3007 60),Z149,Z149⟩,⟨(R u80 Z808 80),Z3653,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1562,Z2228⟩,⟨⟨Z258,Z3227,Z258,Z258⟩,⟨Z1029,Z3810,Z1029,Z1029⟩,Z1765,Z2386⟩,⟨⟨Z341,Z3327,Z341,Z341⟩,⟨(R u24 Z1211 24),Z3910,(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R (R Z1918 u97 97) u109 109),(R u49 Z2577 49)⟩,⟨⟨Z580,Z3496,Z580,Z580⟩,(R u60 Z1403 60),Z2060,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z646,Z3553,Z646,Z646⟩,(R Z1446 u124 124),Z2082⟩,⟨⟨Z178,(R u60 Z3075 60),Z178,Z178⟩,⟨(R u80 Z828 80),Z3701,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1589,(R Z2272 u124 124)⟩,⟨⟨Z284,(R u60 Z3265 60),Z284,Z284⟩,⟨Z1084,Z3854,Z1084,Z1084⟩,Z1810,Z2426⟩,⟨⟨(R u80 Z397 80),Z3388,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u89 Z1272 89),Z1959,(R u60 Z2645 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2840,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z694 u16 16),Z3595,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1497 u94 94),Z2143⟩,⟨⟨(R u1 Z195 1),Z3146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z930 u81 81),Z3738,(R Z930 u81 81),(R Z930 u81 81)⟩,(R (R Z1654 u88 88) u94 94),Z2337⟩,⟨⟨Z300,(R u60 Z3282 60),Z300,Z300⟩,⟨(R u24 Z1152 24),Z3870,(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z1845,(R u80 Z2476 80)⟩,⟨⟨(R Z508 u73 73),Z3430,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u89 Z1322 89),Z1994,(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z2960 60),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z743,Z3632,Z743,Z743⟩,Z1520,(R u41 Z2184 41)⟩,⟨⟨(R u65 Z233 65),Z3184,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z980,Z3773,Z980,Z980⟩,Z1750,Z2370⟩,⟨⟨Z323,(R Z3315 u124 124),Z323,Z323⟩,⟨(R Z1198 u88 88),Z3886,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1879,(R u49 Z2524 49)⟩,⟨⟨(R Z538 u9 9),Z3456,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1368 89),Z2020,Z2751⟩⟩,⟨⟨⟨Z153,Z3042,Z153,Z153⟩,⟨(R u80 Z812 80),Z3665,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1569,(R u60 Z2233 60)⟩,⟨⟨Z262,Z3231,Z262,Z262⟩,⟨(R (R Z1040 u88 88) u116 116),Z3823,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z1773,Z2390⟩,⟨⟨Z345,Z3333,Z345,Z345⟩,(R u24 Z1215 24),Z1924,(R u49 Z2589 49)⟩,⟨⟨(R Z588 u16 16),Z3506,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u60 Z1409 60),Z2064,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3560,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1453 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z182,Z3105,Z182,Z182⟩,⟨(R Z905 u17 17),Z3708,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1597,(R u41 Z2282 41)⟩,⟨⟨Z288,(R u60 Z3270 60),Z288,Z288⟩,⟨(R u24 Z1109 24),Z3858,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z1821,(R Z2432 u109 109)⟩,⟨⟨Z471,Z3395,Z471,Z471⟩,Z1288,Z1972,Z2651⟩⟩,⟨⟨⟨Z87,(R Z2861 u40 40),Z87,Z87⟩,⟨(R u80 Z708 80),Z3603,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1508,(R u105 Z2148 105)⟩,⟨⟨(R u1 Z205 1),Z3164,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z956,Z3756,Z956,Z956⟩,Z1725,Z2341⟩,⟨⟨Z305,Z3293,Z305,Z305⟩,⟨Z1174,Z3874,Z1174,Z1174⟩,Z1859,(R u80 Z2481 80)⟩,⟨⟨Z517,Z3436,Z517,Z517⟩,Z1341,(R Z1999 u40 40),Z2736⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2989,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z748 u16 16),Z3639,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1553,(R u105 Z2198 105)⟩,⟨⟨Z244,(R (R Z3208 u94 94) u118 118),Z244,Z244⟩,⟨Z989,Z3782,Z989,Z989⟩,Z1754,Z2375⟩,⟨⟨Z330,Z3319,Z330,Z330⟩,⟨(R u24 Z1203 24),Z3898,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z1887,(R u49 Z2530 49)⟩,⟨⟨(R Z562 u73 73),Z3463,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1378 89),Z2025,Z2756⟩⟩,⟨⟨⟨Z157,(R (R Z3048 u121 121) u124 124),Z157,Z157⟩,⟨(R u80 Z816 80),Z3672,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1573,(R u60 Z2237 60)⟩,⟨⟨Z266,Z3235,Z266,Z266⟩,⟨(R Z1063 u17 17),Z3828,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1783,Z2397⟩,⟨⟨Z352,Z3338,Z352,Z352⟩,(R u24 Z1219 24),Z1934,(R u113 Z2613 113)⟩,⟨⟨Z615,Z3522,Z615,Z615⟩,(R u60 Z1413 60),Z2068,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z627,Z3543,Z627,Z627⟩,Z1431,Z2073⟩,⟨⟨Z165,(R u60 Z3061 60),Z165,Z165⟩,⟨(R u80 Z821 80),Z3680,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1582,(R u60 Z2242 60)⟩,⟨⟨Z272,Z3247,Z272,Z272⟩,⟨Z1070,Z3842,Z1070,Z1070⟩,Z1796,Z2402⟩,⟨⟨(R u24 Z365 24),Z3366,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u24 Z1224 24),(R Z1945 u40 40),(R u60 Z2636 60)⟩⟩,⟨⟨⟨Z61,Z2832,Z61,Z61⟩,⟨Z679,Z3570,Z679,Z679⟩,(R u25 Z1466 25),(R u41 Z2121 41)⟩,⟨⟨Z187,Z3119,Z187,Z187⟩,⟨Z921,Z3716,Z921,Z921⟩,(R u24 Z1611 24),(R u41 Z2294 41)⟩,⟨⟨Z293,(R u60 Z3275 60),Z293,Z293⟩,⟨Z1127,Z3863,Z1127,Z1127⟩,Z1838,(R Z2458 u16 16)⟩,⟨⟨Z476,Z3417,Z476,Z476⟩,(R u25 Z1295 25),Z1977,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2890 u88 88) u118 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z736,Z3614,Z736,Z736⟩,Z1513,Z2169⟩,⟨⟨Z218,Z3175,Z218,Z218⟩,⟨Z967,Z3762,Z967,Z967⟩,Z1730,Z2346⟩,⟨⟨Z310,Z3304,Z310,Z310⟩,⟨Z1189,Z3879,Z1189,Z1189⟩,(R Z1868 u116 116),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z522,Z3446,Z522,Z522⟩,(R u25 Z1352 25),Z2010,Z2744⟩⟩,⟨⟨⟨Z146,(R u60 Z3004 60),Z146,Z146⟩,⟨(R u80 Z805 80),Z3649,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1559,(R u105 Z2211 105)⟩,⟨⟨Z255,Z3223,Z255,Z255⟩,⟨Z1013,Z3801,Z1013,Z1013⟩,(R Z1761 u97 97),Z2382⟩,⟨⟨Z335,Z3324,Z335,Z335⟩,⟨(R u24 Z1208 24),Z3907,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1900,(R u113 Z2558 113)⟩,⟨⟨Z573,Z3491,Z573,Z573⟩,Z1399,Z2057,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z638,Z3548,Z638,Z638⟩,(R Z1443 u124 124),Z2077⟩,⟨⟨Z175,(R u60 Z3068 60),Z175,Z175⟩,⟨(R u80 Z825 80),Z3688,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1586,Z2260⟩,⟨⟨Z281,Z3261,Z281,Z281⟩,⟨Z1077,Z3850,Z1077,Z1077⟩,Z1801,Z2415⟩,⟨⟨(R u80 Z388 80),Z3376,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u25 Z1257 25),(R Z1950 u40 40),(R u60 Z2642 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z689,Z3579,Z689,Z689⟩,(R u89 Z1490 89),(R u41 Z2125 41)⟩,⟨⟨Z192,Z3133,Z192,Z192⟩,⟨Z926,Z3724,Z926,Z926⟩,Z1639,Z2331⟩,⟨⟨Z297,Z3279,Z297,Z297⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z3867,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,Z1842,(R u80 Z2465 80)⟩,⟨⟨(R Z482 u9 9),Z3424,(R Z482 u9 9),(R Z482 u9 9)⟩,(R u89 Z1316 89),Z1991,Z2705⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 Z2957 60),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z740,Z3618,Z740,Z740⟩,Z1517,(R u41 Z2173 41)⟩,⟨⟨(R u65 Z227 65),Z3180,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z971,Z3767,Z971,Z971⟩,(R Z1736 u33 33),Z2366⟩,⟨⟨Z317,(R Z3311 u124 124),Z317,Z317⟩,⟨(R Z1195 u88 88),Z3883,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1873,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z532,Z3452,Z532,Z532⟩,(R u25 Z1356 25),Z2017,Z2748⟩⟩,⟨⟨⟨Z150,(R u60 Z3009 60),Z150,Z150⟩,⟨(R u80 Z809 80),Z3654,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1563,(R u60 Z2229 60)⟩,⟨⟨Z259,Z3228,Z259,Z259⟩,⟨(R (R Z1037 u88 88) u116 116),Z3813,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z1770,Z2387⟩,⟨⟨Z342,Z3328,Z342,Z342⟩,⟨(R u24 Z1212 24),Z3911,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R Z1919 u97 97) u109 109),(R u49 Z2578 49)⟩,⟨⟨Z585,Z3498,Z585,Z585⟩,(R u60 Z1404 60),Z2061,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z658,Z3555,Z658,Z658⟩,Z1447,(R u41 Z2085 41)⟩,⟨⟨Z179,(R u60 Z3076 60),Z179,Z179⟩,⟨(R u80 Z829 80),Z3703,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1593,(R Z2275 u124 124)⟩,⟨⟨Z285,Z3266,Z285,Z285⟩,⟨(R Z1093 u81 81),Z3855,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1813 u97 97),Z2428⟩,⟨⟨(R Z402 u88 88),Z3392,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u89 Z1273 89),Z1965,(R u60 Z2646 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u24 Z2844 24),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z695 u16 16),Z3598,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1502,(R u105 Z2144 105)⟩,⟨⟨(R u1 Z199 1),(R (R Z3157 u109 109) u121 121),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z933 u81 81),Z3739,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1712,Z2338⟩,⟨⟨Z302,(R u60 Z3283 60),Z302,Z302⟩,⟨(R u24 Z1156 24),Z3871,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1846,(R u80 Z2477 80)⟩,⟨⟨(R Z509 u73 73),Z3432,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1323 89),Z1995,(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u60 Z2961 60),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z745 u16 16),Z3633,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1521,(R u41 Z2185 41)⟩,⟨⟨(R u65 Z237 65),Z3196,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z981,Z3774,Z981,Z981⟩,Z1751,Z2372⟩,⟨⟨Z326,(R Z3316 u124 124),Z326,Z326⟩,⟨(R Z1199 u88 88),Z3893,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1880,(R u49 Z2525 49)⟩,⟨⟨Z544,Z3458,Z544,Z544⟩,(R u89 Z1369 89),Z2021,Z2752⟩⟩,⟨⟨⟨Z154,Z3043,Z154,Z154⟩,⟨(R u80 Z813 80),Z3668,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1570,Z2234⟩,⟨⟨Z263,Z3232,Z263,Z263⟩,⟨(R (R Z1041 u88 88) u116 116),Z3825,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z1774,Z2391⟩,⟨⟨Z346,Z3334,Z346,Z346⟩,(R u24 Z1216 24),Z1929,(R u49 Z2591 49)⟩,⟨⟨(R Z590 u16 16),Z3514,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u60 Z1410 60),Z2065,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3561,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1454 25),(R u105 Z2101 105)⟩,⟨⟨Z183,Z3107,Z183,Z183⟩,⟨(R Z906 u17 17),Z3710,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1599,(R u41 Z2287 41)⟩,⟨⟨Z289,(R u60 Z3271 60),Z289,Z289⟩,⟨(R u24 Z1110 24),Z3859,(R u24 Z1110 24),(R u24 Z1110 24)⟩,Z1822,(R Z2434 u109 109)⟩,⟨⟨Z472,Z3397,Z472,Z472⟩,(R u25 Z1289 25),(R Z1973 u118 118),Z2681⟩⟩,⟨⟨⟨Z88,Z2874,Z88,Z88⟩,⟨(R u80 Z712 80),Z3608,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1509,(R u105 Z2149 105)⟩,⟨⟨(R u1 Z207 1),Z3165,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z957 u17 17),Z3758,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1726,Z2342⟩,⟨⟨Z306,Z3294,Z306,Z306⟩,⟨Z1185,Z3875,Z1185,Z1185⟩,Z1862,Z2482⟩,⟨⟨Z518,Z3437,Z518,Z518⟩,(R u25 Z1342 25),(R Z2000 u40 40),Z2737⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2990,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z749 u16 16),Z3641,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1555,(R u105 Z2199 105)⟩,⟨⟨Z247,(R (R Z3209 u94 94) u118 118),Z247,Z247⟩,⟨(R u24 Z995 24),Z3784,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1755,(R Z2376 u109 109)⟩,⟨⟨Z331,Z3320,Z331,Z331⟩,⟨(R u24 Z1204 24),Z3901,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z1891,(R u49 Z2532 49)⟩,⟨⟨(R Z564 u73 73),Z3464,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1380 89),Z2026,Z2757⟩⟩,⟨⟨⟨Z158,(R (R Z3049 u121 121) u124 124),Z158,Z158⟩,⟨(R u80 Z817 80),Z3674,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1574,Z2238⟩,⟨⟨Z267,Z3236,Z267,Z267⟩,⟨(R Z1064 u17 17),Z3829,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1784,Z2398⟩,⟨⟨Z353,Z3339,Z353,Z353⟩,(R u24 Z1220 24),Z1941,(R u113 Z2614 113)⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,(R u60 Z1414 60),Z2069,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2813,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z628,Z3545,Z628,Z628⟩,Z1432,Z2074⟩,⟨⟨Z172,(R u60 Z3062 60),Z172,Z172⟩,⟨(R u80 Z822 80),Z3682,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1583,(R u60 Z2243 60)⟩,⟨⟨Z275,Z3252,Z275,Z275⟩,⟨Z1071,Z3843,Z1071,Z1071⟩,Z1797,Z2405⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3370,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u24 Z1225 24),(R Z1946 u40 40),(R u60 Z2637 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z680,Z3574,Z680,Z680⟩,Z1471,(R u41 Z2122 41)⟩,⟨⟨Z188,Z3121,Z188,Z188⟩,⟨Z922,Z3718,Z922,Z922⟩,(R u24 Z1617 24),(R u41 Z2295 41)⟩,⟨⟨Z294,(R u60 Z3276 60),Z294,Z294⟩,⟨(R (R Z1142 u88 88) u94 94),Z3864,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R Z1839 u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨⟨Z478,Z3418,Z478,Z478⟩,(R u25 Z1296 25),Z1988,(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2891 u88 88) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z737,Z3615,Z737,Z737⟩,Z1514,Z2170⟩,⟨⟨(R u65 Z221 65),Z3176,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z968,Z3763,Z968,Z968⟩,Z1731,Z2347⟩,⟨⟨Z314,Z3305,Z314,Z314⟩,⟨Z1190,Z3880,Z1190,Z1190⟩,(R Z1869 u116 116),(R u113 Z2506 113)⟩,⟨⟨Z529,Z3447,Z529,Z529⟩,(R u25 Z1353 25),Z2014,Z2745⟩⟩,⟨⟨⟨Z147,(R u60 Z3005 60),Z147,Z147⟩,⟨(R u80 Z806 80),Z3651,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1560,Z2221⟩,⟨⟨Z256,Z3224,Z256,Z256⟩,⟨Z1017,Z3806,Z1017,Z1017⟩,(R Z1762 u97 97),Z2384⟩,⟨⟨Z336,Z3325,Z336,Z336⟩,⟨(R u24 Z1209 24),Z3908,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1901,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z574,Z3493,Z574,Z574⟩,(R u60 Z1401 60),Z2058,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2818,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z643 u9 9),Z3550,(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1444 u124 124),Z2078⟩,⟨⟨Z176,(R u60 Z3073 60),Z176,Z176⟩,⟨(R u80 Z826 80),Z3697,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1587,Z2264⟩,⟨⟨Z282,Z3262,Z282,Z282⟩,⟨Z1078,Z3852,Z1078,Z1078⟩,Z1808,Z2416⟩,⟨⟨(R u80 Z390 80),Z3384,(R u80 Z390 80),(R u80 Z390 80)⟩,(R u25 Z1261 25),Z1955,(R u60 Z2643 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2838,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z692 u16 16),Z3589,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1491 89),(R u41 Z2126 41)⟩,⟨⟨Z193,Z3135,Z193,Z193⟩,⟨Z927,Z3733,Z927,Z927⟩,(R u80 Z1642 80),Z2332⟩,⟨⟨Z298,Z3280,Z298,Z298⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z3868,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R Z1843 u40 40),(R u80 Z2468 80)⟩,⟨⟨(R Z483 u9 9),Z3427,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1317 89),Z1992,(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u60 Z2958 60),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z741,Z3619,Z741,Z741⟩,Z1518,(R u41 Z2174 41)⟩,⟨⟨(R u65 Z231 65),Z3181,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z972,Z3769,Z972,Z972⟩,(R Z1737 u33 33),Z2367⟩,⟨⟨Z318,(R Z3312 u124 124),Z318,Z318⟩,⟨(R Z1196 u88 88),Z3884,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1874,Z2522⟩,⟨⟨(R Z533 u9 9),Z3454,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u25 Z1357 25),Z2018,Z2749⟩⟩,⟨⟨⟨Z151,Z3018,Z151,Z151⟩,⟨(R u80 Z810 80),Z3656,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1567,(R u60 Z2231 60)⟩,⟨⟨Z260,Z3229,Z260,Z260⟩,⟨(R (R Z1038 u88 88) u116 116),Z3820,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,Z1771,Z2388⟩,⟨⟨Z343,Z3331,Z343,Z343⟩,⟨(R u24 Z1213 24),Z3915,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R (R Z1922 u97 97) u109 109),(R u49 Z2586 49)⟩,⟨⟨(R Z586 u16 16),Z3500,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u60 Z1407 60),Z2062,Z2795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3557,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1448 25),(R u41 Z2086 41)⟩,⟨⟨Z180,(R u60 Z3077 60),Z180,Z180⟩,⟨Z883,Z3704,Z883,Z883⟩,Z1594,(R u41 Z2277 41)⟩,⟨⟨Z286,Z3267,Z286,Z286⟩,⟨(R Z1094 u81 81),Z3856,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1817 u97 97),(R Z2430 u109 109)⟩,⟨⟨Z459,Z3393,Z459,Z459⟩,(R u89 Z1277 89),Z1968,Z2647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u24 Z2847 24),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z696,Z3601,Z696,Z696⟩,Z1503,(R u105 Z2145 105)⟩,⟨⟨(R u1 Z200 1),Z3158,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z934 u81 81),Z3741,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1723,Z2339⟩,⟨⟨Z303,Z3284,Z303,Z303⟩,⟨(R u24 Z1157 24),Z3872,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1848,(R u80 Z2479 80)⟩,⟨⟨(R Z510 u73 73),Z3433,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1324 89),Z1996,(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z2962 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z746 u16 16),Z3635,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1522,Z2195⟩,⟨⟨(R u65 Z238 65),(R (R Z3206 u94 94) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z986 u81 81),Z3776,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1752,Z2373⟩,⟨⟨Z328,Z3317,Z328,Z328⟩,⟨Z1200,Z3896,Z1200,Z1200⟩,Z1881,(R u49 Z2527 49)⟩,⟨⟨Z555,Z3460,Z555,Z555⟩,(R u89 Z1370 89),Z2022,Z2753⟩⟩,⟨⟨⟨Z155,(R (R Z3046 u121 121) u124 124),Z155,Z155⟩,⟨(R u80 Z814 80),Z3670,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1571,(R u60 Z2235 60)⟩,⟨⟨Z264,Z3233,Z264,Z264⟩,⟨Z1042,Z3826,Z1042,Z1042⟩,Z1775,Z2392⟩,⟨⟨Z348,Z3335,Z348,Z348⟩,(R u24 Z1217 24),Z1931,Z2600⟩,⟨⟨(R Z591 u16 16),Z3515,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1411,Z2066,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z671,Z3564,Z671,Z671⟩,(R u25 Z1459 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z184,Z3108,Z184,Z184⟩,⟨(R Z907 u17 17),Z3712,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1602,(R u41 Z2288 41)⟩,⟨⟨Z290,Z3272,Z290,Z290⟩,⟨(R u24 Z1111 24),Z3860,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1828,Z2435⟩,⟨⟨Z473,Z3399,Z473,Z473⟩,(R u25 Z1291 25),(R Z1974 u118 118),(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2887 u116 116) u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z722 u94 94),Z3610,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1510,(R u105 Z2151 105)⟩,⟨⟨(R u1 Z211 1),Z3166,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z959 u17 17),Z3759,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1727,Z2343⟩,⟨⟨Z307,Z3298,Z307,Z307⟩,⟨Z1186,Z3876,Z1186,Z1186⟩,(R Z1865 u116 116),(R u49 Z2490 49)⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,(R u25 Z1343 25),(R Z2001 u40 40),Z2738⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2995 u121 121) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z760 80),Z3644,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1556,(R u105 Z2200 105)⟩,⟨⟨Z249,(R (R Z3210 u94 94) u118 118),Z249,Z249⟩,⟨Z999,Z3787,Z999,Z999⟩,Z1756,(R Z2377 u109 109)⟩,⟨⟨Z332,Z3321,Z332,Z332⟩,⟨(R u24 Z1205 24),Z3902,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z1894 u33 33),Z2548⟩,⟨⟨Z565,Z3465,Z565,Z565⟩,(R u89 Z1381 89),Z2027,Z2759⟩⟩,⟨⟨⟨Z159,(R u60 Z3054 60),Z159,Z159⟩,⟨(R u80 Z818 80),Z3675,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1575,(R u60 Z2239 60)⟩,⟨⟨Z268,Z3237,Z268,Z268⟩,⟨(R Z1065 u17 17),Z3830,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1788 u33 33),Z2399⟩,⟨⟨Z354,Z3341,Z354,Z354⟩,(R u24 Z1221 24),Z1942,(R u113 Z2617 113)⟩,⟨⟨Z620,Z3525,Z620,Z620⟩,Z1425,Z2070,Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
