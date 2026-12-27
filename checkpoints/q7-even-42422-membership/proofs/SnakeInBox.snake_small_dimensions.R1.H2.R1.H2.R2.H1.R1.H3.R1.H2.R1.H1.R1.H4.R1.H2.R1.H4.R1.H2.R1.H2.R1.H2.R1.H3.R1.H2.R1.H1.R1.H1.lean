import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123709890928797) (lf 57349) (lf 57349)) (node (lf 31338296188949) (lf 68727731871803) (lf 31338296188949) (lf 31338296188949)) (node (lf 91277957943850287122169894) (lf 3244349) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 96718788228421268288176160)) (node (node (lf 10268778631) (lf 876645) (lf 10268778631) (lf 10268778631)) (node (lf 103914386186389) (lf 140204578824415) (lf 103914386186389) (lf 103914386186389)) (node (lf 8855301943827363070096) (lf 3490145) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328519692063703115)) (node (node (lf 112710479126669) (lf 16846250187) (lf 112710479126669) (lf 112710479126669)) (node (lf 53330676293649) (lf 3318163) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737953443865) (lf 3473789) (lf 35737953443865) (lf 35737953443865)) (lf 1513271053890715664)) (node (node (lf 79724123619464) (lf 17248952497) (lf 79724123619464) (lf 79724123619464)) (node (lf 11342749833) (lf 3490077) (lf 11342749833) (lf 11342749833)) (lf 106115557187741) (lf 123709622509721))) (node (node (node (lf 78582687194285503361908741) (lf 69825498701911) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 828746454143238280) (lf 68727732084829) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8781505959783715651726) (lf 3211591) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1153027620096901296)) (node (node (lf 2885787659) (lf 1876165) (lf 2885787659) (lf 2885787659)) (node (lf 52229017165851) (lf 70927023808577) (lf 52229017165851) (lf 52229017165851)) (node (lf 7852171285) (lf 3457383) (lf 7852171285) (lf 7852171285)) (lf 7315497035)) (node (node (lf 43431850270727) (lf 68726792429645) (lf 43431850270727) (lf 43431850270727)) (node (lf 99517413531813) (lf 3211529) (lf 99517413531813) (lf 99517413531813)) (node (lf 136901614182553) (lf 1425454) (lf 136901614182553) (lf 136901614182553)) (lf 7852433429)) (node (node (lf 10182981059645284720644) (lf 139104933028021) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 10994736881380318601226) (lf 3211559) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 9298023808194401697948) (lf 6376104027))) (node (node (node (lf 1543626759) (lf 123710025195679) (lf 1543626759) (lf 1543626759)) (node (lf 10404224882845128286218) (lf 141304224768189) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 62125695672361) (lf 3260753) (lf 62125695672361) (lf 62125695672361)) (lf 1026937276964839556)) (node (node (lf 7453250302387237781643) (lf 16040911047) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 87421577519247) (lf 141304359002337) (lf 87421577519247) (lf 87421577519247)) (node (lf 7986421815) (lf 3539313) (lf 7986421815) (lf 7986421815)) (lf 1695823)) (node (node (lf 87420906365063) (lf 69826438324271) (lf 87420906365063) (lf 87420906365063)) (node (lf 56627600613383) (lf 3408145) (lf 56627600613383) (lf 56627600613383)) (lf 94905178124558541550600218) (lf 7986683991)) (node (node (lf 1237015) (lf 13798705064517816729654) (lf 1237015) (lf 1237015)) (node (lf 59927477723179) (lf 3391789) (lf 59927477723179) (lf 59927477723179)) (lf 69823216705567) (lf 16846151899))) (node (node (node (lf 7305658333200028598407) (lf 1843297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33537051025429) (lf 69827243663455) (lf 33537051025429) (lf 33537051025429)) (node (lf 132504104607919) (lf 3277145) (lf 132504104607919) (lf 132504104607919)) (lf 14564253893)) (node (node (lf 42334217674757) (lf 1974441) (lf 42334217674757) (lf 42334217674757)) (node (lf 53328528793629) (lf 141303956119745) (lf 53328528793629) (lf 53328528793629)) (node (lf 16577388711) (lf 3449251) (lf 16577388711) (lf 16577388711)) (lf 1071970524325265550)) (node (node (lf 7600842271574581174410) (lf 140203773485263) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1035927981531652230) (lf 3375385) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 33539064438813) (lf 14430036119)) (node (node (lf 118209782161559) (lf 113643749955258445950812216) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915460010125) (lf 3326259) (lf 103915460010125) (lf 103915460010125)) (lf 140200551866543) (lf 68725987057741)))) (node (node (node (node (lf 1106053) (lf 139103053717709) (lf 1106053) (lf 1106053)) (node (lf 48932092846101) (lf 13946306040904549089338) (lf 48932092846101) (lf 48932092846101)) (node (lf 97318524510351) (lf 3408193) (lf 97318524510351) (lf 97318524510351)) (lf 141300197744829)) (node (node (lf 9731907717) (lf 1925349) (lf 9731907717) (lf 9731907717)) (node (lf 121508719730843) (lf 9445881521099734106302) (lf 121508719730843) (lf 121508719730843)) (node (lf 168229171806260) (lf 3195235) (lf 168229171806260) (lf 168229171806260)) (lf 120410416455883)) (node (node (lf 112711552835717) (lf 68727060930667) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741763391493) (lf 3416479) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115288719529) (lf 3383707) (lf 106115288719529) (lf 106115288719529)) (lf 185823505596500)) (node (node (lf 96766755176584) (lf 68727597867093) (lf 96766755176584) (lf 96766755176584)) (node (lf 1400875) (lf 3440927) (lf 1400875) (lf 1400875)) (lf 106115557138605) (lf 15101272277))) (node (node (node (lf 13221568645) (lf 69825498701855) (lf 13221568645) (lf 13221568645)) (node (lf 972878684850667656) (lf 68727731888189) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 26941189365801) (lf 3342663) (lf 26941189365801) (lf 26941189365801)) (lf 55531042021381)) (node (node (lf 5033517067) (lf 1892455) (lf 5033517067) (lf 5033517067)) (node (lf 34636696870927) (lf 70926889590897) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416622741) (lf 3457387) (lf 12416622741) (lf 12416622741)) (lf 6241755149)) (node (node (lf 25840603750411) (lf 110016824868412175078228012) (lf 25840603750411) (lf 25840603750411)) (node (lf 125906229502117) (lf 3326217) (lf 125906229502117) (lf 125906229502117)) (node (lf 9150449853405433495704) (lf 1835104) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16443449557)) (node (node (lf 117108525703317) (lf 1117027413064843444) (lf 117108525703317) (lf 117108525703317)) (node (lf 102815948431499) (lf 3375401) (lf 102815948431499) (lf 102815948431499)) (lf 1564735) (lf 6376087627))) (node (node (node (lf 4765048839) (lf 140202833862863) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 1153060609606975708) (lf 87421711769739) (lf 87421711769739)) (node (lf 35737416572945) (lf 3227987) (lf 35737416572945) (lf 35737416572945)) (lf 56630151012359)) (node (node (lf 42332338626571) (lf 16712081639) (lf 42332338626571) (lf 42332338626571)) (node (lf 122606218043535) (lf 141304358969537) (lf 122606218043535) (lf 122606218043535)) (node (lf 3691307031) (lf 3309941) (lf 3691307031) (lf 3691307031)) (lf 100949364644899552838074382)) (node (node (lf 113810124972175) (lf 61029808201775) (lf 113810124972175) (lf 113810124972175)) (node (lf 56628540137479) (lf 3522833) (lf 56628540137479) (lf 56628540137479)) (lf 16845873339) (lf 6376054807)) (node (node (lf 30238247673863) (lf 136905775308983) (lf 30238247673863) (lf 30238247673863)) (node (lf 59927477723173) (lf 3522861) (lf 59927477723173) (lf 59927477723173)) (lf 69823216607263) (lf 16846119067))) (node (node (node (lf 22541666164743) (lf 8657838173) (lf 22541666164743) (lf 22541666164743)) (node (lf 51131384569883) (lf 69826975227967) (lf 51131384569883) (lf 51131384569883)) (node (lf 132503030833321) (lf 3391835) (lf 132503030833321) (lf 132503030833321)) (lf 14564253833)) (node (node (lf 81000834017446539126980612) (lf 7449976939) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35736342749201) (lf 9482770506747171569856) (lf 35736342749201) (lf 35736342749201)) (node (lf 35737953558569) (lf 3162491) (lf 35737953558569) (lf 35737953558569)) (lf 6510207053)) (node (node (lf 9346855575561) (lf 140203773452463) (lf 9346855575561) (lf 9346855575561)) (node (lf 31338833174537) (lf 3490073) (lf 31338833174537) (lf 31338833174537)) (lf 35738221977629) (lf 66526963769431)) (node (node (lf 819742003801809030) (lf 136905775554777) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 846773498580123788) (lf 3522869) (lf 846773498580123788) (lf 846773498580123788)) (lf 140200551833759) (lf 51132995575837)))) (node (node (node (node (lf 1089541) (lf 9298167940976811344076) (lf 1089541) (lf 1089541)) (node (lf 84628054252200188107210760) (lf 139105067163835) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 131403384971431) (lf 3522881) (lf 131403384971431) (lf 131403384971431)) (lf 141300197728441)) (node (node (lf 92919001391241) (lf 7852630117) (lf 92919001391241) (lf 92919001391241)) (node (lf 846763051944411276) (lf 9408965512754617893054) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12483739828) (lf 3342691) (lf 12483739828) (lf 12483739828)) (lf 120410282221707)) (node (node (lf 7527046280383705464964) (lf 68726792478765) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55528088969221) (lf 3490053) (lf 55528088969221) (lf 55528088969221)) (node (lf 136901614297241) (lf 3506559) (lf 136901614297241) (lf 136901614297241)) (lf 14631485652)) (node (node (lf 46731190542357) (lf 66528305913909) (lf 46731190542357) (lf 46731190542357)) (node (lf 58827831877675) (lf 3178785) (lf 58827831877675) (lf 58827831877675)) (lf 139101174472877) (lf 14564368537))) (node (node (node (lf 11074183301) (lf 69825364418639) (lf 11074183301) (lf 11074183301)) (node (lf 32437673631771) (lf 68727329235005) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622121) (lf 3260747) (lf 35737416622121) (lf 35737416622121)) (lf 1459221260487139332)) (node (node (lf 11476770955) (lf 7986798631) (lf 11476770955) (lf 11476770955)) (node (lf 52228882882575) (lf 70926889525313) (lf 52228882882575) (lf 52228882882575)) (node (lf 16443220149) (lf 3211631) (lf 16443220149) (lf 16443220149)) (lf 112713566560397)) (node (node (lf 43432789794823) (lf 62129856929839) (lf 43432789794823) (lf 43432789794823)) (node (lf 1026919682362613892) (lf 3457291) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4094124059) (lf 2080894) (lf 4094124059) (lf 4094124059)) (lf 14832803989)) (node (node (lf 99516339626117) (lf 69827109511255) (lf 99516339626117) (lf 99516339626117)) (node (lf 129205167055019) (lf 3506473) (lf 129205167055019) (lf 129205167055019)) (lf 35738356211759) (lf 6107521051))) (node (node (node (lf 11208302727) (lf 122610245034143) (lf 11208302727) (lf 11208302727)) (node (lf 102815008776331) (lf 1139548161054572732) (lf 102815008776331) (lf 102815008776331)) (node (lf 97318524526761) (lf 3391829) (lf 97318524526761) (lf 97318524526761)) (lf 1468229559387742214)) (node (node (lf 15944059559941) (lf 1892521) (lf 15944059559941) (lf 15944059559941)) (node (lf 999886538786652302) (lf 141304224751857) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819308727) (lf 3228023) (lf 12819308727) (lf 12819308727)) (lf 131406606491851)) (node (node (lf 113811198697611) (lf 132507192090831) (lf 113811198697611) (lf 113811198697611)) (node (lf 96218610196615) (lf 3277077) (lf 96218610196615) (lf 96218610196615)) (lf 12550758555) (lf 14967054551)) (node (node (lf 47832447049751) (lf 1144050110474928310) (lf 47832447049751) (lf 47832447049751)) (node (lf 90673421238059478307651620) (lf 3457327) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140200686117051) (lf 68725987057755))) (node (node (node (lf 22541666230281) (lf 141302345490649) (lf 22541666230281) (lf 22541666230281)) (node (lf 51131384569869) (lf 115457138711704186634747966) (lf 51131384569869) (lf 51131384569869)) (node (lf 106114751733905) (lf 3211615) (lf 106114751733905) (lf 106114751733905)) (lf 1613961)) (node (node (lf 112709673787531) (lf 8255299691) (lf 112709673787531) (lf 112709673787531)) (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279136297) (lf 3244411) (lf 66524279136297) (lf 66524279136297)) (lf 6510206993)) (node (node (lf 26940249612301) (lf 9372022478413690945710) (lf 26940249612301) (lf 26940249612301)) (node (lf 10920688686960707141640) (lf 3244315) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 68723839311901) (lf 53332287332377)) (node (node (lf 1253401) (lf 17249018041) (lf 1253401) (lf 1253401)) (node (lf 25841409253391) (lf 3506487) (lf 25841409253391) (lf 25841409253391)) (lf 9371810785588751548574) (lf 123709890977997)))) (node (node (node (node (lf 4630585349) (lf 53332690034767) (lf 4630585349) (lf 4630585349)) (node (lf 101715094462601) (lf 1135045110511911098) (lf 101715094462601) (lf 101715094462601)) (node (lf 131404458746023) (lf 3227973) (lf 131404458746023) (lf 131404458746023)) (lf 9445602264933595545776)) (node (node (lf 6198790635083801870468) (lf 7852564517) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8117414155484147122316) (lf 70927023841377) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825639445) (lf 3457381) (lf 3825639445) (lf 3825639445)) (lf 129206509461643)) (node (node (lf 25839664226315) (lf 62129722662957) (lf 25839664226315) (lf 25839664226315)) (node (lf 10773132750418941878276) (lf 3383707) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 101716973658265) (lf 1277980) (lf 101716973658265) (lf 101716973658265)) (lf 7852466261)) (node (node (lf 46732801187861) (lf 64328208916533) (lf 46732801187861) (lf 46732801187861)) (node (lf 58827026554891) (lf 3227941) (lf 58827026554891) (lf 58827026554891)) (lf 139100905971869) (lf 136904298930329))) (node (node (node (lf 1105927) (lf 105785658228184424664186958) (lf 1105927) (lf 1105927)) (node (lf 50031738724379) (lf 114852675792889672658288700) (lf 50031738724379) (lf 50031738724379)) (node (lf 62126769446959) (lf 3359055) (lf 62126769446959) (lf 62126769446959)) (lf 15369674949)) (node (node (lf 13624270987) (lf 2023655) (lf 13624270987) (lf 13624270987)) (node (lf 86441664369572614550798358) (lf 70926620958785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9002857885867424645268) (lf 3441009) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 990904631520952460)) (node (node (lf 81605370723237347941498886) (lf 69826572574799) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 25841275035655) (lf 3260685) (lf 25841275035655) (lf 25841275035655)) (lf 8254906427) (lf 9003002018649834291348)) (node (node (lf 954848893111279748) (lf 69826975162455) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1417261) (lf 3260715) (lf 1417261) (lf 1417261)) (lf 69823350956079) (lf 14832853195))) (node (node (node (lf 13355835527) (lf 140202699579551) (lf 13355835527) (lf 13355835527)) (node (lf 981886983818403978) (lf 70927023595583) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106114751783081) (lf 3359063) (lf 106114751783081) (lf 106114751783081)) (lf 13893165191)) (node (node (lf 42333143965709) (lf 2040037) (lf 42333143965709) (lf 42333143965709)) (node (lf 8191210140077751713934) (lf 141304224686273) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292327) (lf 3342711) (lf 12819292327) (lf 12819292327)) (lf 122609439662223)) (node (node (lf 113811198828687) (lf 132507192058031) (lf 113811198828687) (lf 113811198828687)) (node (lf 127005338427527) (lf 3227927) (lf 127005338427527) (lf 127005338427527)) (lf 1548349) (lf 14967038151)) (node (node (lf 100615985504407) (lf 66528440164409) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390292645) (lf 3195187) (lf 97318390292645) (lf 97318390292645)) (lf 106115691307167) (lf 68725718605853))) (node (node (node (lf 84122371432583) (lf 140752589668572) (lf 84122371432583) (lf 84122371432583)) (node (lf 85837127663781805736280076) (lf 141304358985919) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7084346957107568115856) (lf 3375457) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50033081294923)) (node (node (lf 86321394720901) (lf 109412288176133265261412394) (lf 86321394720901) (lf 86321394720901)) (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524816023605) (lf 3375485) (lf 66524816023605) (lf 66524816023605)) (lf 7583932433)) (node (node (lf 97316511015053) (lf 13577380161132323242032) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653543) (lf 3375389) (lf 11879653543) (lf 11879653543)) (lf 68723570745373) (lf 12691792317210438565912)) (node (node (lf 31337759301641) (lf 69827377979483) (lf 31337759301641) (lf 31337759301641)) (node (lf 34637770711055) (lf 3473723) (lf 34637770711055) (lf 34637770711055)) (lf 1581121) (lf 121510733389981))))) (node (node (node (node (node (lf 90117) (lf 139103322218701) (lf 90117) (lf 90117)) (node (lf 48930482233365) (lf 69827243499579) (lf 48930482233365) (lf 48930482233365)) (node (lf 91277957880799342247591950) (lf 3211583) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 96718788228421268019740704)) (node (node (lf 11342520455) (lf 876647) (lf 11342520455) (lf 11342520455)) (node (lf 121506572230805) (lf 140204578693311) (lf 121506572230805) (lf 121506572230805)) (node (lf 450613) (lf 3514795) (lf 450613) (lf 450613)) (lf 12175328513094859710474)) (node (node (lf 112711552868493) (lf 16846250155) (lf 112711552868493) (lf 112711552868493)) (node (lf 87046200935750735069642768) (lf 3326211) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66524816023593) (lf 3506557) (lf 66524816023593) (lf 66524816023593)) (lf 712789)) (node (node (lf 792713258540826760) (lf 140753663541424) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416589993) (lf 3522845) (lf 12416589993) (lf 12416589993)) (lf 139101174472891) (lf 16711885015))) (node (node (node (lf 9463472261) (lf 53332690001951) (lf 9463472261) (lf 9463472261)) (node (lf 972861642219094152) (lf 68727732084797) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8781505959783715618958) (lf 3227975) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1613893)) (node (node (lf 1812062219) (lf 1876133) (lf 1812062219) (lf 1812062219)) (node (lf 17044242358287) (lf 70927023743073) (lf 17044242358287) (lf 17044242358287)) (node (lf 93091568025198314593222676) (lf 3539303) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755205)) (node (node (lf 25840603766799) (lf 68726792429613) (lf 25840603766799) (lf 25840603766799)) (node (lf 95119098552453) (lf 3227913) (lf 95119098552453) (lf 95119098552453)) (node (lf 9150449853405433594024) (lf 1572928) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 102762974726248130400518164)) (node (node (lf 10182981059645553156100) (lf 139104664461493) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 102816082665643) (lf 3260711) (lf 102816082665643) (lf 102816082665643)) (lf 9298023808194401632412) (lf 6241869899))) (node (node (node (lf 2617368583) (lf 123710025162959) (lf 2617368583) (lf 2617368583)) (node (lf 10404368998033204142090) (lf 139105067049149) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 35737416605713) (lf 3293521) (lf 35737416605713) (lf 35737416605713)) (lf 1630279)) (node (node (lf 1155085) (lf 16040911015) (lf 1155085) (lf 1155085)) (node (lf 122606218076311) (lf 141304359002305) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309031) (lf 3178869) (lf 4228309031) (lf 4228309031)) (lf 7449862223)) (node (node (lf 96216999387271) (lf 61030076637231) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239724199943) (lf 3440913) (lf 30239724199943) (lf 30239724199943)) (lf 12819341499) (lf 5973401623)) (node (node (lf 17044108140551) (lf 13798732086115580952630) (lf 17044108140551) (lf 17044108140551)) (node (lf 59926403964941) (lf 3440941) (lf 59926403964941) (lf 59926403964941)) (lf 34638307647519) (lf 14967070875))) (node (node (node (lf 1122313) (lf 6510338141) (lf 1122313) (lf 1122313)) (node (lf 51129237069845) (lf 69827243663423) (lf 51129237069845) (lf 51129237069845)) (node (lf 132503030849681) (lf 3293529) (lf 132503030849681) (lf 132503030849681)) (lf 1630405)) (node (node (lf 42334217805837) (lf 2039977) (lf 42334217805837) (lf 42334217805837)) (node (lf 18144022437905) (lf 141303419248833) (lf 18144022437905) (lf 18144022437905)) (node (lf 16577388695) (lf 3473785) (lf 16577388695) (lf 16577388695)) (lf 1071978770998050958)) (node (node (lf 7600842271574581174406) (lf 140203773485231) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1384489) (lf 3408153) (lf 1384489) (lf 1384489)) (lf 68723570860077) (lf 16577650839)) (node (node (lf 100615985488007) (lf 13872528070710259286072) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936768500368374268044) (lf 3391797) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 140200551866527) (lf 53332555702301)))) (node (node (node (node (lf 1138821) (lf 121510330736797) (lf 1138821) (lf 1138821)) (node (lf 84626873552489231146975240) (lf 140204713140459) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105015240155303) (lf 3440961) (lf 105015240155303) (lf 105015240155303)) (lf 141300197744825)) (node (node (lf 92919001325701) (lf 1925351) (lf 92919001325701) (lf 92919001325701)) (node (lf 103914386137229) (lf 9445881521099733975230) (lf 103914386137229) (lf 103914386137229)) (node (lf 1499317) (lf 3228003) (lf 1499317) (lf 1499317)) (lf 129206509478091)) (node (node (lf 112711552966797) (lf 62129722712141) (lf 112711552966797) (lf 112711552966797)) (node (lf 55528357437477) (lf 3424517) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288719513) (lf 3408255) (lf 106115288719513) (lf 106115288719513)) (lf 1761493)) (node (node (lf 1220629) (lf 68727597867061) (lf 1220629) (lf 1220629)) (node (lf 32438747504683) (lf 3473695) (lf 32438747504683) (lf 32438747504683)) (lf 106115557138589) (lf 136904298930389))) (node (node (node (lf 10000375941) (lf 69825364451407) (lf 10000375941) (lf 10000375941)) (node (lf 972878684850651272) (lf 70926889492541) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737416622125) (lf 3162443) (lf 35737416622125) (lf 35737416622125)) (lf 1459221260487196741)) (node (node (lf 80396297311661228071944203) (lf 7986864231) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 52228882915343) (lf 70926889590881) (lf 52228882915343) (lf 52228882915343)) (node (lf 16443187381) (lf 3244397) (lf 16443187381) (lf 16443187381)) (lf 7315496973)) (node (node (lf 43432789794827) (lf 1957999) (lf 43432789794827) (lf 43432789794827)) (node (lf 125905692565637) (lf 3358987) (lf 125905692565637) (lf 125905692565637)) (node (lf 9150449853405299277976) (lf 1966192) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14564368533)) (node (node (lf 99516071190661) (lf 1135041811574325428) (lf 99516071190661) (lf 99516071190661)) (node (lf 129205167038635) (lf 3408169) (lf 129205167038635) (lf 129205167038635)) (lf 35738356244527) (lf 8255168603))) (node (node (node (lf 79187223900077411688054791) (lf 123710025097375) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102815008792731) (lf 1153060609606975676) (lf 102815008792731) (lf 102815008792731)) (node (lf 62126769446953) (lf 3277139) (lf 62126769446953) (lf 62126769446953)) (lf 1468229559387799623)) (node (node (lf 24740957888523) (lf 1974503) (lf 24740957888523) (lf 24740957888523)) (node (lf 122608365592727) (lf 141304358904033) (lf 122608365592727) (lf 122608365592727)) (node (lf 7986405415) (lf 3342709) (lf 7986405415) (lf 7986405415)) (lf 122609439695047)) (node (node (lf 113811198713999) (lf 69826438094895) (lf 113811198713999) (lf 113811198713999)) (node (lf 10847144912192706764806) (lf 3178773) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12819325099) (lf 7986667591)) (node (node (lf 47832447000599) (lf 140204310192311) (lf 47832447000599) (lf 47832447000599)) (node (lf 59926403915789) (lf 3359023) (lf 59926403915789) (lf 59926403915789)) (lf 96114251522628260181950494) (lf 9224371956933029609626))) (node (node (node (lf 13745036271621) (lf 106390194929471084095537184) (lf 13745036271621) (lf 13745036271621)) (node (lf 33537050976269) (lf 69826975096895) (lf 33537050976269) (lf 33537050976269)) (node (lf 106114751766673) (lf 3473755) (lf 106114751766673) (lf 106114751766673)) (lf 1630345)) (node (node (lf 81000834017453136196747268) (lf 8255283307) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 53328528793617) (lf 9482770504547611443392) (lf 53328528793617) (lf 53328528793617)) (node (lf 35737953558553) (lf 3187075) (lf 35737953558553) (lf 35737953558553)) (lf 7583948877)) (node (node (lf 1140973581) (lf 131407143362735) (lf 1140973581) (lf 1140973581)) (node (lf 31338833158153) (lf 3522841) (lf 31338833158153) (lf 31338833158153)) (lf 68723839311925) (lf 53332287348761)) (node (node (lf 963870386419859607) (lf 136905775325369) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 846771849111306380) (lf 3359031) (lf 846771849111306380) (lf 846771849111306380)) (lf 140200551768223) (lf 68725718556701)))) (node (node (node (node (lf 872488965) (lf 9298167940976811344028) (lf 872488965) (lf 872488965)) (node (lf 84628054252200188107194376) (lf 140204578791643) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015105904783) (lf 3547567) (lf 105015105904783) (lf 105015105904783)) (lf 141300197728433)) (node (node (lf 10268844169) (lf 7315693637) (lf 10268844169) (lf 10268844169)) (node (lf 990878240020267148) (lf 2105473) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1482805) (lf 3375461) (lf 1482805) (lf 1482805)) (lf 129206375243915)) (node (node (lf 7527046286980775231620) (lf 59930564993069) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55528894341157) (lf 3514795) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288703145) (lf 3539327) (lf 106115288703145) (lf 106115288703145)) (lf 1744981)) (node (node (lf 46732801155093) (lf 68727329300565) (lf 46732801155093) (lf 46732801155093)) (node (lf 58826892337163) (lf 3211553) (lf 58826892337163) (lf 58826892337163)) (lf 139101174472861) (lf 136903762026649))) (node (node (node (lf 13221666949) (lf 52232641437727) (lf 13221666949) (lf 13221666949)) (node (lf 50029859676187) (lf 68726792364093) (lf 50029859676187) (lf 50029859676187)) (node (lf 26941189333009) (lf 3293515) (lf 26941189333009) (lf 26941189333009)) (lf 14295867589)) (node (node (lf 13624254603) (lf 6912794663) (lf 13624254603) (lf 13624254603)) (node (lf 52231030431767) (lf 70926889394241) (lf 52231030431767) (lf 52231030431767)) (node (lf 12148056213) (lf 3285391) (lf 12148056213) (lf 12148056213)) (lf 121509793849485)) (node (node (lf 43433863536647) (lf 69826572574823) (lf 43433863536647) (lf 43433863536647)) (node (lf 1026919682631049348) (lf 3490059) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8254890043) (lf 16443416773)) (node (node (lf 117108525670533) (lf 69827109511223) (lf 117108525670533) (lf 117108525670533)) (node (lf 129204361715851) (lf 3522857) (lf 129204361715851) (lf 129204361715851)) (lf 35738356211743) (lf 8255135771))) (node (node (node (lf 13355786375) (lf 140202699612319) (lf 13355786375) (lf 13355786375)) (node (lf 120409073901723) (lf 1153060609204125884) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751783085) (lf 3424597) (lf 106114751783085) (lf 106114751783085)) (lf 12027736550504854511622)) (node (node (lf 24740152582149) (lf 16712081637) (lf 24740152582149) (lf 24740152582149)) (node (lf 999903581552459926) (lf 141304224751841) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639143) (lf 3252619) (lf 12416639143) (lf 12416639143)) (lf 122609439694991)) (node (node (lf 96217938911367) (lf 132507192090799) (lf 96217938911367) (lf 96217938911367)) (node (lf 127005338443943) (lf 3293461) (lf 127005338443943) (lf 127005338443943)) (lf 16845856939) (lf 14564384967)) (node (node (lf 10256777044238889312262) (lf 2039929) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 90673421184014633310388236) (lf 3506479) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 106115691372719) (lf 53332555816989))) (node (node (node (lf 9739988966106397196292) (lf 141302345474265) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 85835946946058649289785356) (lf 115457138711704186634616894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 132504104607913) (lf 3244383) (lf 132504104607913) (lf 132504104607913)) (lf 1777801)) (node (node (lf 95118293049483) (lf 7449960491) (lf 95118293049483) (lf 95118293049483)) (node (lf 53328528777241) (lf 3195139) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524279136281) (lf 3277179) (lf 66524279136281) (lf 66524279136281)) (lf 7583948817)) (node (node (lf 3288473613) (lf 1974385) (lf 3288473613) (lf 3288473613)) (node (lf 10920724719606218145800) (lf 3277083) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 33538661785629) (lf 66526426865689)) (node (node (lf 13745439023113) (lf 9445854497302812229816) (lf 13745439023113) (lf 13745439023113)) (node (lf 61026049810471) (lf 3522871) (lf 61026049810471) (lf 61026049810471)) (lf 9371810785588751483038) (lf 139103322218715)))) (node (node (node (node (lf 1409392645) (lf 69825498701915) (lf 1409392645) (lf 1409392645)) (node (lf 119307280507017) (lf 1144052309766652090) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010555477762724118670) (lf 3260741) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1153027620231151800)) (node (node (lf 1138699) (lf 6778560549) (lf 1138699) (lf 1138699)) (node (lf 990895282651824268) (lf 70927023841345) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7852236853) (lf 3506533) (lf 7852236853) (lf 7852236853)) (lf 1053962173263995018)) (node (node (lf 43431850270731) (lf 68727060930637) (lf 43431850270731) (lf 43431850270731)) (node (lf 10773348923201055662084) (lf 3457287) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 136901614280857) (lf 1294366) (lf 136901614280857) (lf 136901614280857)) (lf 5973385237)) (node (node (lf 46732801122309) (lf 13724918087123332661300) (lf 46732801122309) (lf 46732801122309)) (node (lf 10994736881380318609451) (lf 3260709) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 139100905906333) (lf 16711884953))) (node (node (node (lf 1006706695) (lf 105785658223678075989245982) (lf 1006706695) (lf 1006706695)) (node (lf 32437673615371) (lf 114852675792889672121417788) (lf 32437673615371) (lf 32437673615371)) (node (lf 62125695688721) (lf 3178833) (lf 62125695688721) (lf 62125695688721)) (lf 14295801989)) (node (node (lf 11476885643) (lf 1892551) (lf 11476885643) (lf 11476885643)) (node (lf 86441664369572614550798350) (lf 70926084087873) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1499191) (lf 3457393) (lf 1499191) (lf 1499191)) (lf 112713499443340)) (node (node (lf 87420906365067) (lf 69826572574767) (lf 87420906365067) (lf 87420906365067)) (node (lf 56628003282983) (lf 3244303) (lf 56628003282983) (lf 56628003282983)) (lf 3959775259) (lf 1761367)) (node (node (lf 954862087519273109) (lf 69826975162423) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 24741897609229) (lf 3309867) (lf 24741897609229) (lf 24741897609229)) (lf 69823350956063) (lf 16846135515))) (node (node (node (lf 11208417415) (lf 140202699514015) (lf 11208417415) (lf 11208417415)) (node (lf 981886983952621706) (lf 69827243729007) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 97318524493969) (lf 3424599) (lf 97318524493969) (lf 97318524493969)) (lf 14430036103)) (node (node (lf 42334217707533) (lf 1876137) (lf 42334217707533) (lf 42334217707533)) (node (lf 18144022470681) (lf 141304224555201) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819292311) (lf 3375481) (lf 12819292311) (lf 12819292311)) (lf 131405532684431)) (node (node (lf 6420178585566483398790) (lf 140203907735759) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1035927981531660455) (lf 3277079) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738222026797) (lf 16577716439)) (node (node (lf 118208171548823) (lf 66528305946681) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318390292621) (lf 3227955) (lf 97318390292621) (lf 97318390292621)) (lf 140200686117039) (lf 53332555767885))) (node (node (node (lf 92918464454791) (lf 140752589668568) (lf 92918464454791) (lf 92918464454791)) (node (lf 85837127663780156267462668) (lf 141304358887615) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8855301943827497320616) (lf 3408225) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 58829174317131)) (node (node (lf 95117487743109) (lf 16846282987) (lf 95117487743109) (lf 95117487743109)) (node (lf 35736342700049) (lf 3260675) (lf 35736342700049) (lf 35736342700049)) (node (lf 31339638497305) (lf 3391869) (lf 31339638497305) (lf 31339638497305)) (lf 7584096273)) (node (node (lf 97316511015049) (lf 17248952559) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524455) (lf 3391773) (lf 12416524455) (lf 12416524455)) (lf 95509714830349899919687724) (lf 12691900403601495457816)) (node (node (lf 48929945346057) (lf 69827377979451) (lf 48929945346057) (lf 48929945346057)) (node (lf 61027123585063) (lf 3506491) (lf 61027123585063) (lf 61027123585063)) (lf 96716463925156082222497824) (lf 139103053766813))))) (node (node (node (node (node (lf 90119) (lf 123709890863261) (lf 90119) (lf 90119)) (node (lf 31337759285257) (lf 13946306041455445753914) (lf 31337759285257) (lf 31337759285257)) (node (lf 91277957943850287122169870) (lf 3350935) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 96718788228420168508112928)) (node (node (lf 84122371432581) (lf 194620672491620) (lf 84122371432581) (lf 84122371432581)) (node (lf 103914386186381) (lf 140204310388927) (lf 103914386186381) (lf 103914386186381)) (node (lf 483381) (lf 3539297) (lf 483381) (lf 483381)) (lf 12175328519691929477130)) (node (node (lf 95118293049477) (lf 15772246187) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 66524816023577) (lf 3539325) (lf 66524816023577) (lf 66524816023577)) (lf 745557)) (node (node (lf 96766755192972) (lf 2007157) (lf 96766755192972) (lf 96766755192972)) (node (lf 11879653513) (lf 3359007) (lf 11879653513) (lf 11879653513)) (lf 103916399599773) (lf 14564384921))) (node (node (node (lf 10000343173) (lf 69825498701903) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850667668) (lf 68727732019293) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8781505959233624260750) (lf 3260743) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 46734412128261)) (node (node (lf 2885804043) (lf 16443547845) (lf 2885804043) (lf 2885804043)) (node (lf 34636696870935) (lf 70927023743041) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685090997) (lf 3391851) (lf 12685090997) (lf 12685090997)) (lf 7315497029)) (node (node (lf 43432789811215) (lf 59930162339885) (lf 43432789811215) (lf 43432789811215)) (node (lf 125905692598437) (lf 3260681) (lf 125905692598437) (lf 125905692598437)) (node (lf 9150449853405433594008) (lf 1671244) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14832836821)) (node (node (lf 86321931657349) (lf 1135043461982748884) (lf 86321931657349) (lf 86321931657349)) (node (lf 96218878664843) (lf 3309863) (lf 96218878664843) (lf 96218878664843)) (lf 9298010295745849426076) (lf 8255152219))) (node (node (node (lf 2617434119) (lf 140202833862871) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 141304224522429) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 62126769446957) (lf 3162451) (lf 62126769446957) (lf 62126769446957)) (lf 56630687948871)) (node (node (lf 15944059559947) (lf 16577781927) (lf 15944059559947) (lf 15944059559947)) (node (lf 122606218076303) (lf 141304358969585) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309015) (lf 3228021) (lf 4228309015) (lf 4228309015)) (lf 6375989263)) (node (node (lf 113809185431687) (lf 69826438291535) (lf 113809185431687) (lf 113809185431687)) (node (lf 56628540203047) (lf 3457297) (lf 56628540203047) (lf 56628540203047)) (lf 12685107371) (lf 6376054855)) (node (node (lf 30238650343447) (lf 140204444672215) (lf 30238650343447) (lf 30238650343447)) (node (lf 59926672416781) (lf 3457325) (lf 59926672416781) (lf 59926672416781)) (lf 69823216672815) (lf 16846119115))) (node (node (node (lf 13745036271623) (lf 6510338137) (lf 13745036271623) (lf 13745036271623)) (node (lf 33537051025421) (lf 69827243532351) (lf 33537051025421) (lf 33537051025421)) (node (lf 106114751766697) (lf 3342681) (lf 106114751766697) (lf 106114751766697)) (lf 13356277897)) (node (node (lf 80999653353768227677749252) (lf 1117024664420122792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35736342749209) (lf 9482770506747171700960) (lf 35736342749209) (lf 35736342749209)) (node (lf 9076653869361651826838) (lf 3506553) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1071978770998018190)) (node (node (lf 7600842271574514024582) (lf 131407411798191) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31338833174565) (lf 3424537) (lf 31338833174565) (lf 31338833174565)) (lf 68723570860061) (lf 9076798002144061472918)) (node (node (lf 118208171532423) (lf 13872528070710125068344) (lf 118208171532423) (lf 118208171532423)) (node (lf 846773498580123812) (lf 3424565) (lf 846773498580123812) (lf 846773498580123812)) (lf 105015642808479) (lf 68725987057693)))) (node (node (node (node (lf 1138823) (lf 139103053717661) (lf 1138823) (lf 1138823)) (node (lf 84628054144109948558278664) (lf 140204713140443) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 131404458762415) (lf 3473729) (lf 131404458762415) (lf 131404458762415)) (lf 141300197744817)) (node (node (lf 10268778629) (lf 15705358564) (lf 10268778629) (lf 10268778629)) (node (lf 121506572181645) (lf 9445881521099197104318) (lf 121506572181645) (lf 121506572181645)) (node (lf 1532085) (lf 3260771) (lf 1532085) (lf 1532085)) (lf 113813212455051)) (node (node (lf 6346382602072256233604) (lf 62129722712109) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29139809902597) (lf 3449251) (lf 29139809902597) (lf 29139809902597)) (node (lf 136902151184567) (lf 3441023) (lf 136902151184567) (lf 136902151184567)) (lf 1794261)) (node (node (lf 15944596496389) (lf 66528306045013) (lf 15944596496389) (lf 15944596496389)) (node (lf 25841543503883) (lf 3490079) (lf 25841543503883) (lf 25841543503883)) (lf 139101174472885) (lf 123709622493337))) (node (node (node (lf 11074117765) (lf 52232909873183) (lf 11074117765) (lf 11074117765)) (node (lf 1269787) (lf 68727329366109) (lf 1269787) (lf 1269787)) (node (lf 26941189365777) (lf 3195211) (lf 26941189365777) (lf 26941189365777)) (lf 1459212463857246212)) (node (node (lf 9597722763) (lf 7449927719) (lf 9597722763) (lf 9597722763)) (node (lf 52231030431771) (lf 70926889590849) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058213) (lf 3309933) (lf 12685058213) (lf 12685058213)) (lf 100344827939107644646129676)) (node (node (lf 43433863536651) (lf 69826572574827) (lf 43433863536651) (lf 43433863536651)) (node (lf 1026919682631073957) (lf 3391755) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1531963) (lf 2031736) (lf 1531963) (lf 1531963)) (lf 14832804037)) (node (node (lf 117108257235077) (lf 2023543) (lf 117108257235077) (lf 117108257235077)) (node (lf 129204227498123) (lf 3424553) (lf 129204227498123) (lf 129204227498123)) (lf 35738356244511) (lf 6376087579))) (node (node (node (lf 9597689991) (lf 140202833862815) (lf 9597689991) (lf 9597689991)) (node (lf 120407194837147) (lf 9445872513900345000124) (lf 120407194837147) (lf 120407194837147)) (node (lf 62125695639569) (lf 3293523) (lf 62125695639569) (lf 62125695639569)) (lf 1468220762757849094)) (node (node (lf 42333143932939) (lf 16175128745) (lf 42333143932939) (lf 42333143932939)) (node (lf 122608365592719) (lf 141304358904001) (lf 122608365592719) (lf 122608365592719)) (node (lf 7986405399) (lf 3162487) (lf 7986405399) (lf 7986405399)) (lf 131405532717255)) (node (node (lf 96217938911371) (lf 110621361574202983892762670) (lf 96217938911371) (lf 96217938911371)) (node (lf 10847144912193109417990) (lf 3195157) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12819325083) (lf 7986667543)) (node (node (lf 30238650327047) (lf 1144050661371723990) (lf 30238650327047) (lf 30238650327047)) (node (lf 59927477723149) (lf 3408175) (lf 59927477723149) (lf 59927477723149)) (lf 106115691405487) (lf 1810525))) (node (node (node (lf 22541129293829) (lf 123710025212121) (lf 22541129293829) (lf 22541129293829)) (node (lf 51129237020685) (lf 69826438225983) (lf 51129237020685) (lf 51129237020685)) (node (lf 132504104607917) (lf 3539291) (lf 132504104607917) (lf 132504104607917)) (lf 1777861)) (node (node (lf 86321394720907) (lf 7315742795) (lf 86321394720907) (lf 86321394720907)) (node (lf 53330676293663) (lf 9482761497348356702400) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023607) (lf 3195259) (lf 66524816023607) (lf 66524816023607)) (lf 5302231057)) (node (node (lf 1140973577) (lf 140203773255855) (lf 1140973577) (lf 1140973577)) (node (lf 89462576903014139050622984) (lf 3162395) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738221912093) (lf 66526426882073)) (node (node (lf 963870386017198214) (lf 141303956283577) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 846773498580074636) (lf 3424567) (lf 846773498580074636) (lf 846773498580074636)) (lf 7084410014100092207262) (lf 68725718491165)))) (node (node (node (node (lf 1409359877) (lf 9298154428528259072156) (lf 1409359877) (lf 1409359877)) (node (lf 101715094462613) (lf 140204578791611) (lf 101715094462613) (lf 101715094462613)) (node (lf 131404458746027) (lf 3178821) (lf 131404458746027) (lf 131404458746027)) (lf 141300197695665)) (node (node (lf 11342585993) (lf 7315693605) (lf 11342585993) (lf 11342585993)) (node (lf 990895282651873428) (lf 70927023841401) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094107701) (lf 3391845) (lf 4094107701) (lf 4094107701)) (lf 129207314800843)) (node (node (lf 1171471) (lf 68727060930661) (lf 1171471) (lf 1171471)) (node (lf 55528357404677) (lf 3547567) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115288703129) (lf 1179664) (lf 106115288703129) (lf 106115288703129)) (lf 6241853525)) (node (node (lf 29139004465157) (lf 68727329300533) (lf 29139004465157) (lf 29139004465157)) (node (lf 32438747488267) (lf 3178789) (lf 32438747488267) (lf 32438747488267)) (lf 103915996946589) (lf 16711950553))) (node (node (node (lf 13221798021) (lf 69825364418591) (lf 13221798021) (lf 13221798021)) (node (lf 32437539397643) (lf 114852675792889672658419804) (lf 32437539397643) (lf 32437539397643)) (node (lf 62125695688745) (lf 3342667) (lf 62125695688745) (lf 62125695688745)) (lf 15369609413)) (node (node (lf 10403045515) (lf 13208400242012120989734) (lf 10403045515) (lf 10403045515)) (node (lf 86440483642843358226989070) (lf 70926621089889) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16443154597) (lf 3375473) (lf 16443154597) (lf 16443154597)) (lf 121509793800333)) (node (node (lf 43433863667727) (lf 62129856897103) (lf 43433863667727) (lf 43433863667727)) (node (lf 1368103) (lf 3178765) (lf 1368103) (lf 1368103)) (lf 4228341803) (lf 14295802005)) (node (node (lf 117110136348821) (lf 66528440279127) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053944578930204810) (lf 3195179) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 69823350956087) (lf 104576584825608357357895706))) (node (node (node (lf 10134610055) (lf 140202699579599) (lf 10134610055) (lf 10134610055)) (node (lf 837756402579759242) (lf 2089087) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 97318524526737) (lf 3490133) (lf 97318524526737) (lf 97318524526737)) (lf 14430101703)) (node (node (lf 42332338626565) (lf 1974501) (lf 42332338626565) (lf 42332338626565)) (node (lf 999903581552459918) (lf 141304224751809) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12416639127) (lf 3277175) (lf 12416639127) (lf 12416639127)) (lf 131405532717199)) (node (node (lf 113810124955783) (lf 140203907735783) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617059360903) (lf 3326229) (lf 100617059360903) (lf 100617059360903)) (lf 16845856923) (lf 16577667287)) (node (node (lf 10256777044239291965446) (lf 66528440393817) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 90673421238059478307651596) (lf 3522863) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 106115691372703) (lf 68725718605901))) (node (node (node (lf 9740061023700435124228) (lf 1153045214564942040) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 85837127537679366701088780) (lf 115457138711704186097745982) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 132503030800529) (lf 3293535) (lf 132503030800529) (lf 132503030800529)) (lf 118760544960648)) (node (node (lf 112710479093899) (lf 8255266859) (lf 112710479093899) (lf 112710479093899)) (node (lf 35736342732817) (lf 3219847) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737953542185) (lf 3309947) (lf 35737953542185) (lf 35737953542185)) (lf 7584096333)) (node (node (lf 82208726765350394861289480) (lf 7584211053) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 10920724719606218129416) (lf 3293467) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 68723570810925) (lf 66526963769369)) (node (node (lf 31337759301653) (lf 2056315) (lf 31337759301653) (lf 31337759301653)) (node (lf 34637770743823) (lf 3391803) (lf 34637770743823) (lf 34637770743823)) (lf 9371810785588483047582) (lf 123709890977949)))) (node (node (node (node (lf 2483134469) (lf 53332690034719) (lf 2483134469) (lf 2483134469)) (node (lf 119309428007063) (lf 2072701) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781505959783715651750) (lf 3293509) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1153027620231151792)) (node (node (lf 1006739467) (lf 13134604257418382180388) (lf 1006739467) (lf 1006739467)) (node (lf 1302559) (lf 70927023808625) (lf 1302559) (lf 1302559)) (node (lf 3557072917) (lf 3539301) (lf 3557072917) (lf 3557072917)) (lf 1053962173398212746)) (node (node (lf 17043571204103) (lf 68727060930605) (lf 17043571204103) (lf 17043571204103)) (node (lf 10773348927599102173188) (lf 3490055) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115288604825) (lf 1376296) (lf 106115288604825) (lf 106115288604825)) (lf 7852499029)) (node (node (lf 10182836931263069331460) (lf 13724936101521842143284) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 10994736874783114616842) (lf 3309861) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 7084401006900703232156) (lf 9150593986187843240088))) (node (node (node (lf 1543577607) (lf 123710025195727) (lf 1543577607) (lf 1543577607)) (node (lf 50029859659787) (lf 114852565098911132447113276) (lf 50029859659787) (lf 50029859659787)) (node (lf 35737416605737) (lf 3211601) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941)) (node (node (lf 13624369291) (lf 1892519) (lf 13624369291) (lf 13624369291)) (node (lf 86441664369572614550765582) (lf 141304359002361) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228325431) (lf 3482023) (lf 4228325431) (lf 4228325431)) (lf 120960038027404)) (node (node (lf 96216999387275) (lf 62129856700463) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239321546759) (lf 3326223) (lf 30239321546759) (lf 30239321546759)) (lf 8254873643) (lf 6376071255)) (node (node (lf 954862087250813060) (lf 69826975031351) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 59926403964965) (lf 3326251) (lf 59926403964965) (lf 59926403964965)) (lf 34638576082975) (lf 14832853147))) (node (node (node (lf 13355901063) (lf 9371954918371161194654) (lf 13355901063) (lf 13355901063)) (node (lf 1286173) (lf 69827243728991) (lf 1286173) (lf 1286173)) (node (lf 132503030849705) (lf 3539287) (lf 132503030849705) (lf 132503030849705)) (lf 15503777927)) (node (node (lf 24740957888517) (lf 2040049) (lf 24740957888517) (lf 24740957888517)) (node (lf 18144022470673) (lf 141303956250849) (lf 18144022470673) (lf 18144022470673)) (node (lf 16577454263) (lf 3408249) (lf 16577454263) (lf 16577454263)) (lf 1071978770998051014)) (node (node (lf 7600770206283894702214) (lf 140203907735727) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1035923583082487942) (lf 3293463) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738222026781) (lf 14967038103)) (node (node (lf 100615582834823) (lf 13872528070710259515480) (lf 100615582834823) (lf 100615582834823)) (node (lf 95119232770189) (lf 3277107) (lf 95119232770189) (lf 95119232770189)) (lf 140200686117023) (lf 68725987057749))) (node (node (node (lf 9731907719) (lf 140752589652184) (lf 9731907719) (lf 9731907719)) (node (lf 85837127663781805736230924) (lf 141304358756543) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8855234388183685070992) (lf 3440993) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979623499)) (node (node (lf 112709673787525) (lf 16040943819) (lf 112709673787525) (lf 112709673787525)) (node (lf 53328528744465) (lf 3285391) (lf 53328528744465) (lf 53328528744465)) (node (lf 66524279119913) (lf 3416479) (lf 66524279119913) (lf 66524279119913)) (lf 1513262256589733904)) (node (node (lf 97316510998665) (lf 16175194289) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879653541) (lf 3440925) (lf 11879653541) (lf 11879653541)) (lf 95509714816837451367415836) (lf 15101272279)) (node (node (lf 48932092846103) (lf 68727732002907) (lf 48932092846103) (lf 48932092846103)) (node (lf 61026049777679) (lf 3522875) (lf 61026049777679) (lf 61026049777679)) (lf 96718788228421268288241712) (lf 123709890928845))))) (node (node (node (node (node (lf 141837671120900) (lf 139103322218653) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945329673) (lf 13946297033705294348346) (lf 48929945329673) (lf 48929945329673)) (node (lf 91277957943850287122137102) (lf 3375425) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 106115691421873)) (node (node (lf 92918464454789) (lf 1892581) (lf 92918464454789) (lf 92918464454789)) (node (lf 121506572230797) (lf 9445881521099734106334) (lf 121506572230797) (lf 121506572230797)) (node (lf 483383) (lf 3162467) (lf 483383) (lf 483383)) (lf 12175328519692063694858)) (node (node (lf 112710479093893) (lf 1126030764498567338) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140078370853) (lf 3391749) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279021593) (lf 3359103) (lf 66524279021593) (lf 66524279021593)) (lf 745559)) (node (node (lf 96766755192968) (lf 68727597867109) (lf 96766755192968) (lf 96766755192968)) (node (lf 6789194545579406164104) (lf 3408159) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139100906021021) (lf 136903762043033))) (node (node (node (lf 11074084997) (lf 53332689936415) (lf 11074084997) (lf 11074084997)) (node (lf 7969822186296669536392) (lf 68727732019261) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1450033) (lf 3293511) (lf 1450033) (lf 1450033)) (lf 55530505150469)) (node (node (lf 2885902347) (lf 16443547813) (lf 2885902347) (lf 2885902347)) (node (lf 52228882915351) (lf 70927023611969) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622757) (lf 3441003) (lf 12416622757) (lf 12416622757)) (lf 7315628109)) (node (node (lf 43433863553039) (lf 68726792233005) (lf 43433863553039) (lf 43433863553039)) (node (lf 99517413499013) (lf 3293449) (lf 99517413499013) (lf 99517413499013)) (node (lf 9150418326558640242840) (lf 1687630) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14564368581)) (node (node (lf 99516339658901) (lf 1135043461982748852) (lf 99516339658901) (lf 99516339658901)) (node (lf 129204361732267) (lf 3326247) (lf 129204361732267) (lf 129204361732267)) (lf 9298023808193998979228) (lf 6241869851))) (node (node (node (lf 4764917767) (lf 123710025162911) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426501148682) (lf 139104664395965) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 62125695672337) (lf 3195219) (lf 62125695672337) (lf 62125695672337)) (lf 47834057990151)) (node (node (lf 24740152582155) (lf 15503777959) (lf 24740152582155) (lf 24740152582155)) (node (lf 105014031999119) (lf 141304358969569) (lf 105014031999119) (lf 105014031999119)) (node (lf 7986470967) (lf 3277173) (lf 7986470967) (lf 7986470967)) (lf 7449731087)) (node (node (lf 96217938927759) (lf 69826438291503) (lf 96217938927759) (lf 96217938927759)) (node (lf 56628003266567) (lf 3490065) (lf 56628003266567) (lf 56628003266567)) (lf 12685107355) (lf 7986733143)) (node (node (lf 47830836387863) (lf 140204444672183) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538124849165) (lf 3506477) (lf 33538124849165) (lf 33538124849165)) (lf 69823216672799) (lf 14698504347))) (node (node (node (lf 22541129293831) (lf 6510321753) (lf 22541129293831) (lf 22541129293831)) (node (lf 51129237069837) (lf 69826975227999) (lf 51129237069837) (lf 51129237069837)) (node (lf 97318390276241) (lf 3359067) (lf 97318390276241) (lf 97318390276241)) (lf 1777863)) (node (node (lf 81000833945388945089052676) (lf 1925227) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 53328528793625) (lf 9482770506747171700928) (lf 53328528793625) (lf 53328528793625)) (node (lf 1515577) (lf 3539321) (lf 1515577) (lf 1515577)) (lf 8781650092016033906830)) (node (node (lf 1187857) (lf 140203773452495) (lf 1187857) (lf 1187857)) (node (lf 22542605918217) (lf 3473689) (lf 22542605918217) (lf 22542605918217)) (lf 35738221977645) (lf 1777753)) (node (node (lf 118209782210711) (lf 16712130805) (lf 118209782210711) (lf 118209782210711)) (node (lf 792728653582860428) (lf 3506485) (lf 792728653582860428) (lf 792728653582860428)) (lf 140200551833775) (lf 68725718556749)))) (node (node (node (node (lf 9262121092) (lf 139103053652125) (lf 9262121092) (lf 9262121092)) (node (lf 84628054252200188107210772) (lf 140204713140411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 131403519221903) (lf 3506497) (lf 131403519221903) (lf 131403519221903)) (lf 106115557171377)) (node (node (lf 11342520453) (lf 1876069) (lf 11342520453) (lf 11342520453)) (node (lf 121508719730837) (lf 9445881518900173848766) (lf 121508719730837) (lf 121508719730837)) (node (lf 1532087) (lf 3309923) (lf 1532087) (lf 1532087)) (lf 129207314784459)) (node (node (lf 7526974222789667537028) (lf 68726792478797) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (node (lf 101717107875993) (lf 3473791) (lf 101717107875993) (lf 101717107875993)) (lf 1794263)) (node (node (lf 29139004497941) (lf 66528306044981) (lf 29139004497941) (lf 29139004497941)) (node (lf 58827026571307) (lf 3522847) (lf 58827026571307) (lf 58827026571307)) (lf 106115557073053) (lf 16711885013))) (node (node (node (lf 13221601413) (lf 69825364451359) (lf 13221601413) (lf 13221601413)) (node (lf 17044376608779) (lf 68727329366077) (lf 17044376608779) (lf 17044376608779)) (node (lf 62125695688749) (lf 3244363) (lf 62125695688749) (lf 62125695688749)) (lf 1459221259950268420)) (node (node (lf 10403029131) (lf 7986798663) (lf 10403029131) (lf 10403029131)) (node (lf 34636696838159) (lf 70926889525345) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058197) (lf 3342701) (lf 12685058197) (lf 12685058197)) (lf 121509793849541)) (node (node (lf 25840603750407) (lf 62129856929871) (lf 25840603750407) (lf 25840603750407)) (node (lf 1026915284316102788) (lf 3440907) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4094124075) (lf 2064508) (lf 4094124075) (lf 4094124075)) (lf 16443482325)) (node (node (lf 117110136316053) (lf 69827109511271) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816082649227) (lf 3457321) (lf 102816082649227) (lf 102816082649227)) (lf 69823350956091) (lf 8255135819))) (node (node (node (lf 10134560903) (lf 140202699612367) (lf 10134560903) (lf 10134560903)) (node (lf 102814874558603) (lf 1153060609606779068) (lf 102814874558603) (lf 102814874558603)) (node (lf 62126769446929) (lf 3342675) (lf 62126769446929) (lf 62126769446929)) (lf 1468229558850871302)) (node (node (lf 42334217674763) (lf 2040039) (lf 42334217674763) (lf 42334217674763)) (node (lf 855771350710796430) (lf 141304358772929) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 93696104730989123407757334) (lf 3211639) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 113813078204559)) (node (node (lf 113810124955787) (lf 140203907735787) (lf 113810124955787) (lf 113810124955787)) (node (lf 100617059377319) (lf 3227925) (lf 100617059377319) (lf 100617059377319)) (lf 16845889723) (lf 103367511432038939215052822)) (node (node (lf 47830836371463) (lf 1117028512710705334) (lf 47830836371463) (lf 47830836371463)) (node (lf 90671650296583557193433100) (lf 3440943) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 106115691405471) (lf 53332555817037))) (node (node (node (lf 22541666164741) (lf 141302345490653) (lf 22541666164741) (lf 22541666164741)) (node (lf 51131384569877) (lf 115457138711704186634747998) (lf 51131384569877) (lf 51131384569877)) (node (lf 132503030833297) (lf 3342685) (lf 132503030833297) (lf 132503030833297)) (lf 14564237449)) (node (node (lf 95117487743115) (lf 7315742763) (lf 95117487743115) (lf 95117487743115)) (node (lf 18143888220177) (lf 3162371) (lf 18143888220177) (lf 18143888220177)) (node (lf 31339772715033) (lf 3219847) (lf 31339772715033) (lf 31339772715033)) (lf 7584096335)) (node (node (lf 1140957193) (lf 9372026984762366017710) (lf 1140957193) (lf 1140957193)) (node (lf 10920724719606218145828) (lf 3195163) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 68723839311917) (lf 66526963769429)) (node (node (lf 963870386419851398) (lf 16712114361) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1433647) (lf 3473719) (lf 1433647) (lf 1433647)) (lf 9371810785588751548590) (lf 105181121517887267174711324)))) (node (node (node (node (lf 2483101701) (lf 1826911) (lf 2483101701) (lf 2483101701)) (node (lf 119307280507029) (lf 1144052860663316666) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015105872015) (lf 3195205) (lf 105015105872015) (lf 105015105872015)) (lf 869299194305118384)) (node (node (lf 11342651529) (lf 7852564549) (lf 11342651529) (lf 11342651529)) (node (lf 990895282651873420) (lf 70927023841393) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639461) (lf 3424613) (lf 3825639461) (lf 3825639461)) (lf 120410416439435)) (node (node (lf 17043571204107) (lf 62129722662989) (lf 17043571204107) (lf 17043571204107)) (node (lf 55528894275589) (lf 3358983) (lf 55528894275589) (lf 55528894275589)) (node (lf 136902151184565) (lf 1245208) (lf 136902151184565) (lf 136902151184565)) (lf 5973385285)) (node (node (lf 46731190509573) (lf 68727329169461) (lf 46731190509573) (lf 46731190509573)) (node (lf 58827831894059) (lf 3195173) (lf 58827831894059) (lf 58827831894059)) (lf 139100905971885) (lf 15101272217))) (node (node (node (lf 7231862348606289805445) (lf 69825364353055) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029725442059) (lf 114852675792889672658419772) (lf 50029725442059) (lf 50029725442059)) (node (lf 35737416622097) (lf 3391821) (lf 35737416622097) (lf 35737416622097)) (lf 13758931077)) (node (node (lf 11476787339) (lf 1958119) (lf 11476787339) (lf 11476787339)) (node (lf 86441664234464075638292494) (lf 70926621089857) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16443154581) (lf 3408241) (lf 16443154581) (lf 16443154581)) (lf 120960038027460)) (node (node (lf 81605370651179753903570950) (lf 62129856897071) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 30239724216359) (lf 3244301) (lf 30239724216359) (lf 30239724216359)) (lf 4228341787) (lf 16443416725)) (node (node (lf 810733705035423876) (lf 66528440148023) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1053944579064422538) (lf 3244331) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 35738356146207) (lf 14967087323))) (node (node (node (lf 11208351879) (lf 122609976598687) (lf 11208351879) (lf 11208351879)) (node (lf 981871590655615114) (lf 70927023726687) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 132503030849709) (lf 3539285) (lf 132503030849709) (lf 132503030849709)) (lf 15503843527)) (node (node (lf 24740957921293) (lf 16175112361) (lf 24740957921293) (lf 24740957921293)) (node (lf 999903581552427150) (lf 141304224686305) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16577405111) (lf 3309943) (lf 16577405111) (lf 16577405111)) (lf 131406606491847)) (node (node (lf 113811198697607) (lf 132507192058063) (lf 113811198697607) (lf 113811198697607)) (node (lf 127005875364007) (lf 3211543) (lf 127005875364007) (lf 127005875364007)) (lf 9224227824150619963546) (lf 14564384919)) (node (node (lf 87421443301511) (lf 66528440393785) (lf 87421443301511) (lf 87421443301511)) (node (lf 90673421238059478307602444) (lf 3162419) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 140200686117047) (lf 51133398229021))) (node (node (node (lf 9740061028098481635332) (lf 123709958095064) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 85837127663781805736280084) (lf 115457138711701987074490430) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 132504104607889) (lf 3318163) (lf 132504104607889) (lf 132504104607889)) (lf 1663051)) (node (node (lf 112711552835723) (lf 7181262891) (lf 112711552835723) (lf 112711552835723)) (node (lf 53328528777233) (lf 3227907) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737953542169) (lf 3342715) (lf 35737953542169) (lf 35737953542169)) (lf 6510190609)) (node (node (lf 79724190736521) (lf 7584194609) (lf 79724190736521) (lf 79724190736521)) (node (lf 11342766245) (lf 3326235) (lf 11342766245) (lf 11342766245)) (lf 68723570810909) (lf 12691900407449987498068)) (node (node (lf 48929945346069) (lf 69827377979499) (lf 48929945346069) (lf 48929945346069)) (node (lf 61026049810447) (lf 3440955) (lf 61026049810447) (lf 61026049810447)) (lf 9371806279240076607646) (lf 139103053766861)))) (node (node (node (node (lf 2483200005) (lf 53332690001999) (lf 2483200005) (lf 2483200005)) (node (lf 119309428007061) (lf 68727732084845) (lf 119309428007061) (lf 119309428007061)) (node (lf 8781442908838841073806) (lf 3342661) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1153027620231119024)) (node (node (lf 1812045835) (lf 2007269) (lf 1812045835) (lf 1812045835)) (node (lf 34636831121435) (lf 70927023808609) (lf 34636831121435) (lf 34636831121435)) (node (lf 7852171301) (lf 3424615) (lf 7852171301) (lf 7852171301)) (lf 1679437)) (node (node (lf 25839664226311) (lf 62129722466349) (lf 25839664226311) (lf 25839664226311)) (node (lf 10773348927599370608644) (lf 3178761) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 136902151184537) (lf 1409068) (lf 136902151184537) (lf 136902151184537)) (lf 7852433477)) (node (node (lf 10182981046451145187332) (lf 139104933028053) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 10994736881380184383498) (lf 3326245) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9298023808194401697964) (lf 1794139))) (node (node (node (lf 2617319431) (lf 140202833862875) (lf 2617319431) (lf 2617319431)) (node (lf 50031738740763) (lf 114852675792886373586534460) (lf 50031738740763) (lf 50031738740763)) (node (lf 26941055115281) (lf 3244369) (lf 26941055115281) (lf 26941055115281)) (lf 117111747289221)) (node (node (lf 13624500363) (lf 16577847527) (lf 13624500363) (lf 13624500363)) (node (lf 86441664369572064459407374) (lf 141304359002353) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825655847) (lf 3506545) (lf 3825655847) (lf 3825655847)) (lf 120960037978252)) (node (node (lf 113809185431691) (lf 69826438324303) (lf 113809185431691) (lf 113809185431691)) (node (lf 56628540153895) (lf 3375377) (lf 56628540153895) (lf 56628540153895)) (lf 8254873627) (lf 5973401671)) (node (node (lf 954862087519248516) (lf 13798732086666477748310) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 33538124898317) (lf 3375405) (lf 33538124898317) (lf 33538124898317)) (lf 69823216705583) (lf 14967070923))) (node (node (node (lf 13356032135) (lf 9371950412022486253726) (lf 13356032135) (lf 13356032135)) (node (lf 15944730714125) (lf 69827243728959) (lf 15944730714125) (lf 15944730714125)) (node (lf 106114751783057) (lf 3178841) (lf 106114751783057) (lf 106114751783057)) (lf 1035945575865442438)) (node (node (lf 42333143932933) (lf 16712081577) (lf 42333143932933) (lf 42333143932933)) (node (lf 35736342749213) (lf 141303956250817) (lf 35736342749213) (lf 35736342749213)) (node (lf 12282290327) (lf 3424633) (lf 12282290327) (lf 12282290327)) (lf 999912930287337614)) (node (node (lf 7600842263877932630150) (lf 132507191861423) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1035927981128999046) (lf 3326231) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 68723839311931) (lf 16577650887)) (node (node (lf 118207768879239) (lf 13872528070710259515448) (lf 118207768879239) (lf 118207768879239)) (node (lf 103915460059277) (lf 3309875) (lf 103915460059277) (lf 103915460059277)) (lf 105015911243935) (lf 53332555767837))) (node (node (node (lf 92919001325703) (lf 843877) (lf 92919001325703) (lf 92919001325703)) (node (lf 86322065875085) (lf 140204578889951) (lf 86322065875085) (lf 86322065875085)) (node (lf 8855301943827497287824) (lf 3473761) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50032947060747)) (node (node (lf 95118293082253) (lf 16040943787) (lf 95118293082253) (lf 95118293082253)) (node (lf 53330676293657) (lf 3293443) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279119897) (lf 3441021) (lf 66524279119897) (lf 66524279119897)) (lf 1513271053890732048)) (node (node (lf 792713258540826760) (lf 141303419363505) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416524453) (lf 3473693) (lf 12416524453) (lf 12416524453)) (lf 106115557187757) (lf 136904298930391)) (node (node (lf 18143619751945) (lf 68727732002875) (lf 18143619751945) (lf 18143619751945)) (node (lf 91276186993368266130636814) (lf 3178813) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 96718788228421268288241696) (lf 139103322218709))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc2638488969b097c68c818b018608b414988010fea1c4468d8847098234b455688051a4a0a442ac87cd013e006c5a58af116da0904296853f169a30245848cfb1476249c68f80e50b2a0bec5c9c4911a2e079c3c082d309a208925a6c09f04be2d2c5788b6d048214dc5a68af51726346c68c818b018608b414988010fea1c441488559003637d417d81711a2e17f43c081db09ce08926fac861060637ac28285fc9bdf1304696825f1a32062c061822d052620043fa8711100a349450e85f9052215643e6809f00360b9414f82e91a2e0674072878116960ee44938af116da2f5c6f58dc5048a14b42cf84a5044a1d7443d4dc5955a1ecc11f8a3b091233ec2768b09181217f2260c25f1a32062c061822d052620043fa87110f1613046e28a9b1a62211443d4ded89a212426e2cdc504be027c00d8def15e22db46f68b3715f237ce5a781a3033a1c1417282429bdb37bc5788bd716da3714260825f1a32062c061822d05261fd43c589d310021c4450e82910ab21f3404f801b1be61c143d981a316a62c046648df519f62c246048ded05ca0a7c174823f1a2e34542448df91bd617f26fcc4e709d208ac6fbc0911a3937d651c8a3b1122266a6f6c4c104be34640c580c3045a0a4c3fa878b100237b43884df38bf2062c061825f1a3208b4148809f0036090c12282e505d214b468b80e50772167c25284b1044a1d8c4f94def9b8a130412f8d190316030c11682930fea1e2c400871100362d2c0ce82e51bdb346c423887a9b8b130412f8d190316030c11682930fea1e2c4008711143a17e4148809f003612142498df11bda37bc1dc8a9b0b3e34c42a485431b8937c659a8b3715e22be45b68b4f048a090438282e5033d37be25084990926130412f8d190316030c11682930fea1e2c4028d2510021c4414885590f9a027c00d8deb1bda249c51f8cfb10f62c244238c091a360a7c2fe4ded8316030c12f8d19045a0a4404f801b1a3e03942c282e905f6124468d8d1703ce14441124deb8186109c0b88d1501ca10ac21e8189030a34846f3cd1d010e36b259ccafd167113064e9825f1a32062c061822d052620043fa87110e76201469282910ab21f3404f801b15262b74563886f1a5634c448d8de519f233ec58c8b091a0e30242608483090a12646f58ded15e22db4666824504821eb44fc85bb1bcd37b60c580c304be346411682910ab2027c00d8b35169637a40cf85fd05f60b942d485b91a2a346c690814705a937ae24c84850316030c12f8d19045a0a442ac809f00361c140c982451a2e2db45788b351bd217f42d485bb1a36076c1694de9888a113c07244c18316030c12f8d19045a0a442ac809f0036130424385af13f637a43828deb15e22cd45a5819d04020bec2fe844501c937ae5b68ccd04860a846f34de983462d2c5788c45199a1c243d68de794ea29cc49989c08983062c061825f1a3208b41488559013e006c26081a3033a1c1410082fb048a2db45b88af115f22cd45ed80e5091211142da85fc8983027c5a58b4f15e22be45b68bd7166e091412084890f5a27e42dd82e914e6039426084450bf9379651d8a3f13f627e42508de38e4237861228ddf834637765b68ceb1695376e2d485bb1a36051c16b4dd9956215c43004dd789ae13445454dd5954a2ac46988d2f108a371a6e9c7111b8e200469785711a31374630e86210b9e175428b84909b9f373c43d88790fe61e2a6e7c841108e1e2c6e3887c9b9b21ec43c87bd0f15372e1f18d1e9b2b15bc6ca4a838bc22a0a6e4c8451b6d36fe5068dbe9b8f1ffc3f987109b8b21144e28a8a9b87201c6a44dc1909225b45464dbf907e2a326dec5990b0e12426ddc2211a2d1e2e3bf878a9507179c2484a8195062a042114db9831a06446b4c0071ad21c226dbc9c50ec936d637c86eb1a2a36ce0a58d269b6321e443e8751107e1e2e3c587109b0f1bac693884912da361a6d7c5690aba12226d6c143027a003a6d5c11502960aec41b8d269b5312245ec8bdb15ea2be45d08bb71b521004202834b056222c453b4da9873e220c47a834b14ea0ac42034da7872a04a42024da580e236826d1c06f1b43238468e4d9f916e1af435f88fd1142223246fc8df1a39367623a88cd1306253c6cdc8d71119366646c88cf111925a64b189691119365e693884912da052c37248df91be34b26cac445156218126c9c98713c936461ea8d8f96fe2f1665e8bc49b1b28fc4f28d8b99f633f466e45db8bb6348261bccfd186d36260a581829b0f19643724d859702360e6418d029b0323544464d7f930634aa6becd2b12ba260a6bdc8cb111935e664788849aef0e2c2024d4f8fca353c6a58c451aeb33ac6614d7392b6260a6b8c84910e935be3f887109adb224444c83d69ad7001c5808afe9ad3312c6b3ccb315f535964d68d63950e34c26b0c5090a2612426afccfd18f535764a98d209ab731ec6acccfd16f5355e5c28d0918f1355634786bc9aa72adc4f24d518efa1e243884d4f8fa61f7c3844d4d957611143024d4b8e3a26726a4c79515a621f26a3c0ef074a0f9a6a2c68b0d79350e27181db139d350639b84b713510d4e68e83531a4134fe31b86dd1a7b1a340074d3b8c6a1afa69cc0b90d3910261f583ed08120eda69bc6dd0dca02e434d4d358dde349c0a486e49a6727944ee84c11385) (q (ReplayFast.packedGroup 6 0x8b414885430922165468f84930b5236f46978ab30ab20a4c3e68171013e006c38987251016068c6928b4b124e2bc45778b6d000e00e40f782251a2e392469685050bfe30245848cfb147614fc725c7b30489392646e8e1c9c8f180465d8e45997a3032717c2111c47302c707cce116c913060c580c304be346411682910a8612442ca8d1f092616a46948dbd1a5e2acc68a855905261f340b8809f0036346c14f87110f3e1edc3fc82431a4a2db45b8892715e22be459a8b4b15ee37e40d1800703e21c8401c81ed147e0b4467d814716123484604842b0c010a7e6948ab30ab21f3468c818b0e26202c0d18d251696249c5788b6d09820904121853f0f5a28ec0ffccfb1612302463d85ff041221aa0b8c25f1a3208b40c580c305260a440b88d230b1e347c70781ff05d6036c69488051a4907fe70782a1053e097c68c818b018608b414881711a46162c2c084910976163c68f85931a5e156414987cd013e345471187f5100a20046928711124e1cec7188e331a2e07fc28686110c1e135c2698d2d1c8234c47148e2f1c8724ac7158d210846052c69389391afd39064228e3f95162a3c47d8a1883ff027c12f818b018634641168293052205c46918e0f053e0a8468a8e231c621fd440087110b16160424885931a5e07fc549861f08ee34ac5548e3b9a5a38de3c58e3883ff062c12f8d19018608b471182930fea35440ff420399820dcc100cb15176507fe0c580c304be3464116829302e2348c14885930b16163c68f85810922383c14f8d151c461fd44028d2510021c4404f82a11c6238cc68b81ff0402006c71a8e370c3e11c468e8427040634bc49385590f9a38e46968e3b09ca21ec19a884506e634c45d98de51c7b2c546824e3b935a272c4f18d3119be37945868cfe9c7327247034e378eba1d5c43d4e358316346411682910b16160424882930fea20043888e331a2e1cec2c98d2f0b1e347c4028d25124e12ec2ac87cd159e2b8c3098d311a5606147148de519f22c646838a75127624e46d98d209c67142c0f08e249c6334643fa88010e221cec2c98d2f0b1e347c4028d25124e162c2c08491097615643e6818b09b613442e985d70c0e182426e8d211a62389468b8e271a5a38a47158e2f952a28ec53a8cf91c5b34246834e2b925624ec6bf4e2993f61ecc1228b7115f22f6c624848903261c22713c78b1c0d38963c082249c473454707825f018605c4691809f003634a41738d171c32039c710cd291c3e024c0c44e1f88ee387637a8d2a86071d9c1814e1b99fa33ea70ccb35166e2bc457c8b6d169e06740cf84851c2f1c141224e0f84be34640c580c3045a0a440b88d230b16160424882931a3617547028d171c2634a417e8e0e9c271fd4400871103ce211c1694e0f9a2a097c68c818b018608b414881711a46162c2c084911a3617546948e1703ce0b4c167885702760504693800f0dde383c7094e179a5234540c5822d0186097c68c829302e2348c148858b0b02124468d85d51c32383426a860f059e04ec0a08e169c3334540c5822d0186097c68c81711a460a4468d8613030a05040b88d230316030c12f8d19045a0a443098d151a3604ec70bce13001d377e6ef82409c2702240c44e0d8baa346430f84771a56384c3db87111016383270accbb197a31fa709c22d05aa05243778d269c232a2c6984e0f88ee34aa706c6f51a49357e6af8cfa9c17205c41282d51c1305246934e0793e61cbc44f89aa9c0b17540ec850b05a60894701c7b70e4a38063a8871082e3062c061825f1a3208b4148829302e234bc403880d1b7a1fec694871105fe0bb41808d171a3634546fec1d91bfa01e40a082230ea20b426fec1d91bfa1d4416982d109a204ec1108dff810a003a6fec1d9044a088c2688085059e04ec0074dfb89ce140c6fb82209be32724288878713e505c612f809f003605c469482ff05da0c046fc8b371be22be42428b4f033937e668a8d1b1a5228742fc818b0186097c68c822d05220a4c04f801b01ce039434f83b909822bc45a5819d033e124c389859f1022150c6fac7b705aa37ce0a48deb8dd2349a5c9c9e51a592e464a784c791a62232260c3b90d3e345c50e85f916da0904121852d0f3e167c40884a50e4a0c0e049822a82e3062c061825f1a3208b4148855905261f3404f801b0fea201440087111a4a1cec2608d2d155a131c242849309f2262c6f88deb1a3609044238b6d16e22bc457c8b91189205c45848cfb147228fc3d989270e12347c0c98585172505c612f8d190316030c116829310021fd43888d1b108e0a442ac8c0906060bec0b88d170bfa076c2d482d28607337412f88610606080c4f24def8b7234826f5c09f053e0ba407289271bd628fc2fe8b4d99f633f460444c784be027c00d84c7166a2cdc5788af916da37ca263c4c11a5a2ab412f8d190316030c116829310021fd4388873b100a349450e85f9052215643e6809f0036131c172829f05d237bc68b819d1a2a03944398b4b0772249c6f58af116da2f5c6228dc5048a1c24296853f0e42167c51c84a519f608ac58480911812347428185fc898f13046968aad04be34640c580c3045a0a4c4028d25052215643e6809f00362d340d1819d0e0a1c6c390850505f6090c0728b6d16e2249c5788af9147e2e445ed8cfb1612302466e8df513c2) (ReplayFast.packedGroup 6 0x252c58c8d0714e936562f48d951a62205c4128e0905a133360c5822d1a3637f468b81e70e76090412184850a7e1c143d681a316962bc46668e779b2a0b4c42b8dea9ceb34245e54d95897617a42f28d311a4210ac3008c07181e2c645898d07190229cc53a886b128e1dd44e04b4f9a4634540c580c304be3464116829102e2027c00d8a1d0b3e0ee40728b35166e38646f08af115f22bbc5b68bd7169e001c01c8d950b6e348422a8e749b2b062c68c822d05261f3414885591566365412284890f6612642508df99cee17fa6cacab30316346411682910ab20a4c3e684850a7e068c3b88721147233ec5848c0918f618042ff886b084e14044138185031234746938525827e0f16043800e853f04fc044800e83ff348c0c580c304be346411682910ab20a4c3e68d2902e2027c00d8dbd1a5e2acc7348d1f03fe139c252859f0a5a150c14f8df90e161c3c408869f01ce2cd459b8e1915e22be40f88b6d169e14941228d950e0a1ecc1e281a30c0a128473bcc111c7a28e26fcc18b0186097c68c822d052236f473484a50b3e14b42738d1f1a5e348c2ac82930f9a05c404f801b1bf207c42928d95124e349440587f90e2136565598e4b0b6636545848cfb147628fc3d984a1048a39462448e4d96e2334c5ed4d95981236547364e4b8bfe39946048b0919f628ec7268a3e9bf30a7412f8d190316030c11682911cd2347c6de8d2f156634542ac82930f9a05c404f801b1c32039c4938df9055a392c388879f048a2db45788b4b033a067c250871b147e357e6af886a9c97345c3e6818b0e261c940cf8b4b15e22bbc5b68007048a00e43d981ef1476088c67d809116123474604843d0c0937e62ff8e65181206745848b4b19f62bc451d8b6d1c950a7e0c580c304be346411682911b7a34bc68a829302e2027c00d8de101ce37e434f81f1053e1306385870f102107fe6948d230316030c12f8d19045a0a446de8d2f156634542ac82930f9a05c404f801b098207fc385870f10221a7c0738b3515e22db45eb8de11ca214dc2d985b7048a122469087b30932128451c8cfb1612302430284271ceb06140c48e73811236b2728c09f0036097c34f80e7166a2bc457780071c3237845b68d190316030c11682911cd2347c6de8d2f156634542ac82930f9a05c47398e511a5939ce0e185050eea36cc2ff8d21180e302c215812f16322c345c28bcb16ca0af4108881d007e091429d83fe9ca3097c68c818b018608b41488e691a3e36f469782930f9a05c404f801b1ca224747364e519a3239a468f8dbd1a5e2acc2ac8e651cdd378659b8af9169e2cd45788b6d0482090c2428705034507fe12f8d190316030c11682911cd2347c6948dbd1a5e2acc68a855905261f340b8809f003639440f8829f03fe14dc2d982ad1bc21c443cf87f9048a34945b8892715f22f6c62484890942064c51f870919f61dac735cb0918f621aa6f0cab30f9a3464389880b1a4a249c72c8dc58eea21ac63d8b0919f628ec51f8cbb8f66262c6f04ac5997a32ea0ffc18b1a3208b4149829103e20a7c7348d1f1a5236f46978ab30ab21f346e287110f3e1fe469289271cca396c6958e6b03fe34c45628d2d0a0a17fc6048b0919f628ec51f853f131237820ffcab31bca20a40ff4e6b8316346411682930f9a0a4469481f1053e371438887f91a4a34647348d1f1b7a34bc2ac8e6a9ce320a44138d311a4e256c5464dc58316346411682930f9a0a442ac8dbd1a5e2acc72b8e691a3e1c4c4058d25124e39940d18e71169634b457885051b662db45eb85ff1a4230242158b091b8a33ec122853f147539c65598e6f9cb639b646e8d2a9cd7249c5598e491a5a14143ba85ff1812303c5848b1319f6320451d8de510d627d46988817104e1bd45468e639a4e256c695429f9a3239a468f8d291b7a34bc55985590f9a08b468d8e630f6e1c44389880b1a4a0a7c493853704822db45b88af115f22d2c57b81a3000e12642508039147e07b467d82cf1612051c6048d2108561812734c5950b0a1242731c2d305aa05040f6429f9a522acc2ac87cd1a32202c14f8d25093212844938e629ca334a40c580c304be346411682911b7a34bc5598d150ab20a4c3e68171013e006c68b8e1901ce03946fc8927053a397c3b387250e221e7c7288537055a09144358b6d18f62bc45848b4b19f60674733c4a1147d39467288e6589321284731c5ff1cc32d3451f4e5f844a08ac02781ee9cbb2b146964e5b888a24743008c09161233ec51d8a3f0a7e39363d98de28983062c061825f1a3208b414885430922165468f84930b5234a46918dbd1a5e2acc68a855905261f340b8809f00361304385870f10221a7c0738b35166e38645788af916da2d3c0d187050e42090c122829d1cae14fc2f68db3147234b467d8b091812237430084451a5513060c580c304be346411682910a8612442ca8d1f092616a46948d231b7a34bc5598d150ab20a4c3e68171013e006c260829d0bda3934388879f0ff234944938e511cae36cc72cce491a5936ce28287750bfe302c6078b0d16262d94640821110d6018c4138db30301395e15381f503ee17fc72ac86b181e394e6418c809ca3062c68b819d16962bc45778b6d000e091401c853f03de28ec1108cfb01222c2468e8c091c9f10f43004e4d853a062c061825f1a32))) (q (q (ReplayFast.packedGroup 6 0x90c1088d2716de070457a82d305a231c42a181591076167c52a848b0bdd291e6948a471a31204600d809f04be378468d81ff0316030c68c822d05220a4c6948d17155e37ac25288111a4a03ac3fc83b90e22167c0ed85431baf0b4c42b86f11a4d204634f80db1022347c3db8e6903b2375a6f5cd2903fe2abc68b825f1a36062c0618d19045a0a4c6f18d250ff21c440ed8d94955f062c061825f1a3208b45238292860734bc00d809f04be378469181ff0316030c68c822d0522156414987cd1a5205c41818aaf1bc6349407587f90772110c388873b1bd6139c25286050b3e3024605852d16122c341208cfb16ca2db45b88af115f22d2c57b8bdb1892001c0328e0d0ee2064c10881c90911383638481a31beb1ecc2508a389bd70ee46978d1b1a461f341168deb0b3e150c6f98e070eae1d441694df38ec61d6c1694deb888615642498e6f0a6e09045b68b7115e22be45a58af717b6068c00384890ee2019426284eb1c5e18126f1c4c103fd375e26882d29b8b31fc5a7ccbd16892abe6948a4790161bdc6924a439c8a2d12181c9d30036027c12f8de11a36348c0ff818b0186346411682910ab20a4c3e68d2902e2345c18184c11a4a03ac3fc83b908861c4439d81db0f0e089427384a50c0a167c607852d0a862c4c12082d319022db440b8af110d6317c38d877a89831bdc694435d962a3042181c7251016349406d8d1f1cd214440ec822483ff062c061825f1a3208b41488d291a2a07fc2c985810b1634bc248830315262abc5558a991a5634b469884770a1a175c30f430384be34640c580c3045a0a440ff85810b16124425d858f1a3e164c6978d150ab20a4c3e68d2902e2027c00d84c114860c0c387873b10221a7c0738b351c322bc45778bd7190e001c01c835d0c2637146968775169e31e463d8b191612341c67d8a47123a24444918d2b110a2b3469888291c5226bc51c8a73131614dc2444b4f90d6209c5a74dc58316346411682910c262b7c69586ef169f06240c2829f853e349a1aec1c30e1e12443e6835d1a5a1dd45a78dc50c3e139c28484d71a3a01a41088b65161a31f443588171052209c6988d271bae2a3c4b08a189b8b109c22f84711a4234742838d5780d20ce41088cbb86e62d9c5d7ccbd175d0d7601c87cd1392143470387670eae2d3c30f84e508be11c445e835c969f16a42e985d71a4234c40978829057a355c4354303948634640c5822d0522163c68f85931a5e156414987cd1a521c443cf87f91a4a249c65d8611169e34b418187751bd631ec5848cfb147628fc29f898b1bc50c0e5a78d2d0316345c1818deb18f62c2467d8a3b147e14fc4c58db3848a37740ce4cbb8316346411682910b2634bc2c78d1f0526290c38887f91a4a249c3dd87b70b02162c24885590f9a34a465d8d171b06371469687751b6639c46eb8c7b1a622c2467d8de49b8b360c2868db29b0734bc3e684d10bae137469888291bca33ec5848c7b10d61d9c3ba8e071a5932ee68c818b045a0a4c38887f91c423492521cd19031608b4148858f1a3e164c697858b0b02156414987cd1a521c34389880b1a4a249c5218d831b8a2d3c69687751bd631ec5848cfb147628fc29f8cba9bd721ac41486f51a622b346954dc5892234bc3e68db30a1a135c69687751bd631ec5848cfb147637944fa853f1a62371440b8dd69bd739c44358a171432205c47d8a8e9b67387c30f4d839a32062c1168293101634947108d16999b2bc46228708948734642c98d2f0b1e347c4058d25124e1c942c0858b092215643e6818b09b613442eb860909ba08946988e071a2e20a46f28d2d19f61dd473544c18316030c12f8d19045a0a440ff85931a2a0a4c0b8809f00363784073869f0982062c68c822d0522164c34f82930b02162c2488d1b0baa34a45218df51021291e51d8a3f0a7e262c2444a438316346411682910b2634bc2c78d1f124e0a4c2c0858b0922346c7028d170ab21f346948713148e290c3098df303092d3e56f8e1c948f175411684d50a1a0b4c69688170eea3714435853f1902360c51d4a439c1a34a20ffcd150316030c12f8d19045a0a442ac82930f9a34a40b8809f0036348c0ff848b091e12ec5a78d2f101a166c4078a450ff6290c5238d1f1a4a1c446668e491b6616a42dd8d3113962a2c42a8dea9c932aec55c8aa71a5634b469889c91c9213445448b9192aa2e42724c9f30ea223244698a871be3253c4464db38316346411682930f9a0a442ac8d23199a37c472b8db31c92303c5898c811ce21dd472c4e7190d6205c7388e1c9c9318042ff84450a0a38266958dfb91ba34b26d9c29d091e348c26e8e491a5a14143ba8db30bfe17cc6078b13190221ac40b88270dea398c5434df18e76062c68b81e11be234b455c8dfb0bfe302c6078b0d1626337c6408d9509a238240cf8b4b15e23114384881d10d61d9c04982229c132ae438d872110d6354c6f7c8171ce234aa6cac785044933361168d1b03ce365466685a905a60b3c42c81471bde34c26cacab9154e34b469889c910b217a45454ccd831608b468d8dfd1a2e079c39d84bb199a2db45b78b7115e22bd457c8b4b199e2f6c6248d950912064c38487ad0f6639da6cac18b045a37f468b81e70e76121429f81a30ee2365416982cf102e215c42c814710d6349c6988d2118f2) (ReplayFast.packedGroup 6 0x24421e8d1c833b249c00d809f04be386454981ff02e229545658d2b1bd220446048b0919f606747328e5a9be737f40ed8e2505a612942a18490833f097c68c81ff0316030c1168293100a34944038d2f10021fd438882910ab21f346918171013e006c73c819f1a562ac448d8df31a62379467d8b09181238f42dd85ff0c02139c2228d1f0b2a39a471dc5051c7538f60b8825f013e006c6f08de9048137ce12f8d1903fe062c061822d0526201469288071a5e067c695891b156220043fa87110e760a442ac87cd02e2027c00d88451be62d9469685051c0e30442d485b31c1a31144d68a3f1b162782608c5ff1c96304471e8e449c0f1d9c43d4b658f1627145b28e0d1bdb12942a18dec9be7097c68c81ff0316030c116829310021fd43888845100a34944038d2f033e34ac48d8ab1052215643e68171013e006c68d8de101ca37a41208c09161233ec51f8a3b094227d472d85a91be62a2a0cfc1ff04be34640c580c3045a0a4c4038d2f10021fd4388819f15362ab46988d2d108a1e2c43d419f83fe345412f8d190316030c116829310021fd4388873b100a34944038d2f052215643e68171013e006c0cf8d2d0a0a381c73d8d310b7617fc6048b0919f637944938d1f1cd212ec7404e7b83fe097c68c818b018608b414988010fea1c4439d88051a4a201c69782910ab21f340b8809f0036211443d87551c1a16a4710c5ff18122c2467d8e450d56392a706c845151615247204e0784be34640ff818b018608b414988051a4a201c69788010fea1c4414885590f9a05c404f801b1a36378442380e510f6249c3ab82d30b5217fc7258c090a7e2c2467d8a3a833f34640c5822d052620043fa87110e76201c69782910ab21f343c5887b102e211c42288430eb6346c6988d270b7639ec5b284e70bfe301c0cf8b1903e638825b2ce07096227ca0cfc5bb1c1a301c6058b19161a2e145b282bd033e07d4740cc451bf1383610481f71c1a17fa73fcc071cfb34245c24e7b822a04d40c284631a4139e612f8d1903fe062c061822d0526201469288071a5e20043fa871105221f340b8809f0036345c70c878101ca0ee4493887b1a5e1564691818b108e21143ae8d1b1a62389454d85bb09ce1294725852d0b3d39de66789c09b0709146c187089ce334741a78d209cdf0ce41ff4e6d95ee001a735c5d10bae1242730cd1d06420fb25c9c8dd172539664af89829caf23ac5044e45890e3912674c007048a33a457b4e5192a2255c4464e499a56349c6c0c98312a2255c6c04df58b02162c2484b77848a12f65828b76833f071415e84bd0421067629b85b316da2bc45a5819d033e12843828a3f147209144878b7714122c1467b4b6d96da2f5c1228df50911391629f8c45147138fe1d38e2f91ae23344464e21970a0af270fc6890d79385e3ba8dfa9bf316ec7148df89be3091424281a29baf25546f84d959a3e347419183ec9b073124674ccd316e12be66758ce891c7238c68e4aaf97ae12224e4c53712b712245eb8bdb15e22be45a58b711c2e068a121ce610c0907fe694817104be346404f822d0036062c061829305221f342ac81ff155e34bc121858f0b02162c68f849101b612ec692880b0ff21c4439d8dd71a3636544e486fb02d605cc3788d2b1a4e387c696877512b621ac63c8c7b16322c245e58cfb1b06311451c89f51c5234c456689cb10aa2a2a622c4a10e42068c5a58af117ae3114244823f0e11360e12f8d190b02162c248858f1a3e15640b8809f003616a42e986070c12360c69083c3080a24ac4c1495b902e20a469885d7159a272c4ad8a8e9c3f143456f87831c7127262488d2f15262aac54c8d2d1a6214344e485d71c721d4471f4d958316345c28581e11b29375e12f8d190316030c11682930522163c68f80db1a4a202c3fc87110b02162c24885d503ce375a70ecb511bc7359c003424384be34640c580c3045a0a4c14881ff155e34bc2ac8d291a462acc1218de302e61f340b886fb02de34ac46e8d2d0a0a1dd43028c0b181e2c345898b6519020844153886a9c1b303c15e8b8d96262e326f5c85512b61b726f1c2431a52348c12f8d190316030c1168293052207fc5578d2f156615643e68171013e006c70c8deb1a5a378c69280eb10161fe4221871110221cec6038c09181e2c645848b13170a33ec64086fb02d61bc46958d270caa38344358817105234c44ad86dd0d1635ee46a8d7a9c1b2acc38d8865033e2d2c5788aef17ae311400387090f6608fc51c898b091236ce2d981cd0579366e3848b4b19d631124acc95912a6366a638c22309aa08aa408c8110c0a1804382823f093212f40cf8489169633ac5eb4a4792b2254c44648118c0a180424c85371b6513066758b6c8607025c68e42439a52348c12f8d190316030c1168293052207fc5578d2f156615643e68171013e006c6f08303102237ac6968ae90eea295452384c11a4a03ac3fc84430e22090439d8c0f1626320443587ad0de2090c41d8b6f19de31c26f5cd2903fe1bec73642418c0a180427584f70a6e39441204aaf8b36203c68f80db1a490c0e00d809f04be378468d8d2303fe062c0618d19045a0a442ac82930f9a34a40b883031a5a20442828775148e130469280eb0ff20ee422187110c0a1cec6058c0f161a2c4c5b28c8110d6205c3d6816f0de2)) (q (ReplayFast.packedGroup 6 0x2f2a6b3c0071ace2f7270cc4211a41384e27181ec991f09241494a89951234c257fcaff18ee323a5b2cb651a4930466088d3086ef0ddc6904e0d9a8a22326ffcd451b3137f60a4818082ff051c0bf42218a8e0924126825f045608840eb81db03b2003c38884910e4e12b401b4df991c2237468e85031a590d3e228842308420d3c1d184909be7001c2eb8c14938b27146984de9904a29da1bbc8cd11ae22342348953074e10741bb83e69bcf38b46034de59c3a06826f0c68b0d75377e3008e7f056936962448b0517c1366e6078b8d057135ce3a8875d044d311638d876918712e465c889829873366c0d04b359a1230e24e5c46f1ae5256e07488c9800e2cd42ebcceb15dd169e6848c06810f021c03c81888b47169c24685a289330e9c69043c5834622145a58ceb190d0a7e36f8d2684bf01e46ff40918122397a0ffc141001d05c603d83c481cb38b463c40918e4a1c42043c185031204ec6ff401b8036062c061822d013e097c68c817103fe024414982910fea2014400858f1bea1c446928d1f09761cec06d8d1501ca346c622808709322a4c56786131a6206140c4829f0bae38d214fc04d106e0a7a24ccd19031608b414988071a5e20043fa8711052237d42c5819d1a62090c6968a950316346411682930fea201c148858b1bea2004388819d1a62039468d8d2f100a34942c78d1f124e15643e68a3f19f233ec58c8b091a0e2d8c65b8525030a062403184990baf17247398d208a4b109c22f84771a4234ac49d89788933062c68c822d05261fd440382910b1637d440087111a5e1cec7198d17097606746988e2901ca346c0c284991a4e20dc7188a750c3e134c72144998296210c6908e071c5608441538a7484871e2c2868e38833b39ac4e58e0c810f08b468c818b05260a446fa80e51a3620043fa87111c66345c25d849912b614dc0ce8ae1159e184c6968d3103120614283804d1a3a021c0078a931c6a20dc09f8d26833b139c1168d1903160a4c1488df501ca346c40087f50e2238cc68b858b100e38dc69685071a3a11c430f8e310bae34c441b8d270312061403d852481cb175470940919bbe062c116825f1a3207fc691809101ca23246968da5152605c404f801b01860a4c14887cd0fea201c40288010ab234bc692871101b61cec68f8e69097606746228df91a622b2c695844f1236090a0cec25f1a32062c061822d052202440ff8293100a349406d8d1f1cd2201c697855901ca1f3469188c91a5a36945498171013e006c68d8e130b5217fc6048b0919f61aac0ce4ddf831608b412f8d1903fe348c04880e5119234b46d28a9302e2006c0618d1705260a443e687f5100e201440085591a5e349438880db0e76347c73484bb03c2389428784d11a3a384c2248d1b0c0a31146048b0919f61aac51f4da58186139c2828d1705260a443fa8805100221cc6928711044a036c0f089c99cd2347a464c0911a4607fc0728add1a56113c5638d3115a634bc549817104be346404f822d0036062c061829305221f3440285591a4a036c48d8d1f1bca39a467d84bb16123024302860109322722263c8c9098d30462a4854315112d966a28d2681cb097c69180e51a3207fc061818b045a0a4c14887f5100e2004697871115362ab46988b651a592dd6213844f086e11244accd2b130634844ac8d1c96db1c844f24b6999ca2bc66418b68902331dc5ba424188ae260a072c2411a3603940488d2303fe05c412f8d19013e08b400d818b01860a4c14887cd0fea201c40288010ab21c446978d250e76036c68f85951cd212ec62288111a6237e42738e3a9023097c68c818b018608b4148809103fe0a4c4028d2501b6347c73488010fea1c4439d88071a5e15643e682411a3603946918171013e006c5b289cb1c1a34b42d485051c4109060488d2303fe05c412f8d19013e08b400d818b01860a4c14887cd100e20142ac8d2f1a4a036c68f8e691c2616a42f485e51a62348421b860118122c2467d86ab1bc9067e6d28d2a81cb024469181ff02e2097c68c809f045a006c0c580c31a2e0a4c14887cd0fea201c40288010ab21c446978d250e76036c68f8e6903c23894273851109ae13446968e131c1a2ab468d8d310b763882048cd2303fe05c412f8d19013e08b400d818b0186345414982910f9a1fd440388010ab21c44697873b033e2a4c0488241102234c42dd80e50a0a13ac27b85011a5a31147148d1d15ba28e46958cfb1cb62c2468f8c0908ce18040c481850872021c6d68d2081cb097c68c81ff0316030c116829310021fd4388873b100a34944038d2f052215643e68171013e006c60885ff124e302468f80e5161239a459a8cfb09762bc47228b6c9023062c68c822d05262a4c40087f50e221cec4028d25100e34bc14885590f9a2b1c5658d2d1a56141448d8c110b6616dc6228d21147e33ec5848c090c0a109c22581891bce0612120c25f1a3207fc0c580c3045a345414988051a4a201c69782910ab21f340b8809f0036346c6f080e5124e067467d8b0918120904213842b030a051c690419d947e28ec25087210a7e377a048c18b0186097c68c822d03fe3454149887310de2a4c40087f50e221cec4028d25100e34bc14885590f9a05c404f801b1a2e386407289271be6346c0ce8d311bca16ec67d8c111612139c604822b1022) (ReplayFast.packedGroup 6 0x62c5d0827315ea08c45798bd9000e0c342444eb98d7e0fb431e83309a8b043c690895f08420f8c3868eb9001e008c6a24eb980a2014c7604d45804e0f9c46588d5074e2232087c42107c60e045718d2315ba34b44708d1d0a06025c68c8ad71a5e15c45658d3115261c3421885b90bfa30345878b451a8a349408781851a2a0bd406c806302ea048c68d884b0cd63aaa087cd45012e0f8c011800f00fa043a6a2c38115c6348c56e8d2d11c234742818a930862025c68c8ad71a5e15c45658d310b7217f46058b0d175a0fbc21083e300c634f40298d450186040c5718d2315ba34b468e8503152610c456b8d2f0ae22b2c69885b90bfa30345878b4500c6345417a817502463bb26a2cd4506ea0c141f383ed0a8a0eda210c98107010f8e1c08ae31a462b7469688e11a3a140c04b8d1915ae34bc2b88acb1a622a4c38680631d8634941f18d21086216e42fe8c0d161e2d142108ef508de345475c82f501b23a3c0ba81231a35108608a813f029e345468d82dd08413bd6386838115c62b2c4708ec307c634846928d1d012e3464031866b15c6348c56e8d2d0a062a4c5658d310b722b5c6978571086217f46068b0f168a25ec37286e1109602cc0c28d1b1a2a0b7c091842181b205d21f1c00d0016115c4af8151074a108420f84d906be221c44588c71a6e1b8442580b30be212342a1833107c53bce117811702ea0aec21b88171a42257c3724ef18fb23bbe11982789ddb346c425897b0dc934f67498d3c9dd704fc0c24ee98bfe30245848cfb147628fc4c38eb110623b9e4fb89f917ad39362448e4d048d3b961d3841e90db2ab44364ee38b7229d2770c5d512a93a66384839f1d32312276fc709189632cc0e18afb000d3b7608186be9db73b64285851512aa39ac30e4ed98c42187c2c48e6a949b29346974ed78ae23b565568ed38a061812768c6bf1a493b3e46a8dd69d9b1bb469286330102023435f86b70166003a765c4231a412bbe57780068b4f169c2024ec991462232763c025095e06da762ca4302e93b0e07b868d0d793afe2b88a9b0c01179669085df0bc93abe30e8d228a23144428d84909d3b0ba474e4097812e0e063868d5110f9025e04b83810046003c0408eae96932c545a44eaf959634c45718d231526025c1c08023001e014c028810b01863abc75b8d150e1a018c68b8ebb05f6020c68e84491d7e349c755884b1a3616ec3018c0d161e2d140ba81231a42115c4af8ec1883e1b841d3869a9d7f3adc68a810b0dda34921c0c0970702023e0478083001d3af620f8d2088d311a446b8e5113053aee5718add1a4614146964eab8dbe1b9447e869a87033abc75b8d15012e3ae41c081b3036a003c02988d511960cc44468eab1ca21b8448283e7130221f2755c7350d7e3aac69243819d720e043388738884b10946904eb98e1a354275bc0ff1d713abe04b83810e1a01340078029004a18e66a88738849f0cd44d684e4812f1c34385800b01e6025c1278eb9052607fc09f872b1d5d093e07980970c72093a57bccd315ed39a60e281c31acd25fe4c38a3e8c7306a4149424f801a002c31c409781e6093c04b8e69092206d414d4097891603cc05a8eb9001a002c3868d511d6e025c31cc8e10131025e3868d51017a02d405d80f300160e040d4809710fa1ce431c866506621b844bf83e69d7311bc0c24eb784921c343858eaf90fa2b2c42f8876951721345658a8a9d032bf47404ba79d5e17f21c0c72907022b7443e438187021cdc14d889f174d3ad63848b571d6733bc6234aff910a2bfc0034eb1954217fc757cde71d453ab640b88768703008c079810b01fe003c6928d150702014c026889f1196223447f89050dc23aae3768d268703008c3948eab050a3ab425a88a707020cc2756c87d13020f92755c737113e23745d382949d5312d41984ba78962166c4d34b05960a2e9a753c48903aa3a965ec8cef16ad3a8e53a8a7713ee27e4750c9b1135e2f5a74fc3a308353a762db82ba9d3712241cf8bdb1d33334c5db4e9788ae34aa74ac34d09122e846778bd8844b0894115804f1d27008c007408b80fe022c0074e91844a345a747c84b10ed19ee33c867b17af1c244428bd718953a364268a8c9d172a346984e83953615c43024e7987da347a436cd151cf221b47414e89924e15d41eb4e87866e17142034e85871616fc2024e839a363544420887890db21b473c49558afe1624248486d8e4a21b468d8d231a561e546968e831a5e2a5469885dd1d0a1c443dd87bd151a2a2c169895509c6273a742c5dd0e4a21b438787570eaa205472d8e409d071df46e34e799a3639e46924e81991a221273dc5d50a1a187a645cc8b110939e6376887b1ce7212c6934e658a2a124272dc5cf04960b4a706c5830b9e186a466c8cd11ae3832725c185031204ec0b84e4590121fdc3884e43905216ec15d4e3d810202340074b5396022d4a329c653000e30846778af28483048c0928d271a42257c1204be197c21c245828c4e9c772f742444e399a4e34f635f86bd005234f25c8cb911a6138de5478d309acf359c2444e359bf234aa6c4c45b1b1138c622d817e9c5709442ab41ff827607fa712c9651a41388658a8b8e9607001c5828b0292cf259c6984e1d95ea30822f2c5e5092135d6244888517ba2f5e6598c8c979735d45eb45a78b4e)))) (q (q (ReplayFast.packedGroup 6 0x1ff669287fd1a5121be4378d289007349469488031a5d204e4308a1d04ba204a3fdcd2f0ff634623fccd250ff23462402cd251a3220146944a45948a34ba42acd3110aa349a421cd27108634a2422cd31108a34a242ccd3110b2346a41fcd31107e34a242ec86114aa0a7442e48519a36214469348579a36215c693485b9a4e34c442d8d1a90a734c44298d1a94fb29f469842c98592346a426cd291a62213468d4e739a5239cc68d48479a36211c69448419a362104694487d90fa34a243bc8771a5121d643a8d2890f721ec6944d479a4234546a38d1e902b287412e869f1029167e2fc8a1d0772167a573ca1d13a617e452a897315cd2ba650e8a550bf221844e98ae89b9f346c6968d2f1b9e34a2230cd211a461184695445988b2348a22fcd231a2a117c6904ac99a5a34c45648d2295c3348c6968ae11a5111ce6918d2b08e6347223bcd2b1a2a11dc691496592ca25ac44640ff9a2a03fc68f4f17947e28ec4c589fb09113c564f18c7d151b338466f4a87951a13745434f13923a247c407cd2f101e3492169c2d304520b5c05a8e3c88b3347422c8d208f1b1e343c087109e2301c43cbc7971a2d3c3e505896115193c363ca887a9e171e5c784c87b10fa210c6e34a8f951e213c42a8710951f1b943718a8f0ebe1a243884f07893a0682782c8030f2e21f2781c1271d093c063e08a1a8a1b145c28684909d6726c44d786510e123acc610437d87d20df41f54c4b8a32069c1154b479312261c7504b2b95ae371c43c4b13822e2caa57dc2ef00e2035c2bc817515f62d1c1b98b1317612c264c481910ee62bf2580c27704162dec67e8b6295fb084c5b489e495f70bbc038817516822c245bd827904fa08cc1188191031e1c246258c4d15fa2c0457d8bdf000e0cf42444eff8ab215e473c4b2b818a08bc0ba80ab167e34245954efd87ce184c1f54efb86760ce457f46df8d1a1b7a5eac9791d9a33047438b15962a2f5277cc6b501fa03c4007807d0cb619d277bc71d1deb064413e4d3d91b634f2779c5bb1ddb049441b82bc9dd71a2c36f4ee98caa1b7a772c17504fa01c40c582238446345a770cc83168d3b6613c827701a203140c78d669d9f3aec4ef89dd09fe1dcc5f04ecd92f232dc5848cfb1d8728ec51f8ec193f627e475dc98913162f82749c0ad1d2535be3fe8d6e9d7322dc45c8a909d63222444588e49d3f21e443d87f11aa10b3e6c0805b059d399617782f105b634546918d1b08e202546fdc18901fa07fc0c34df984f209d42bb819117c32f842444d81859e0b543ae81ec9a8b0e8c2e6841c9a7b23444464b8587aa0f5c1c5838f060e0c2c6ba4b198d6e19943704b0f8a06180a586c50b1cc92bd637b80931a29269e2d485b713070b3c68d497f864212e24a9c14d04a2177c16a48e19d3e348230eced91ac215fc2e8861c8a571884770861e8a5314ac245852891bb2c545b5484b8a1a255235fc231045e359a31cc1c71dbd115e625870888473b9c51d4421894e0cc2168c2d11a35107e1698d1a87db2b8c43d4381952a3a8a0bbc5bb1d7d025e04b87fd1a4a200468c81771a2a03643858dc71a5e0fb4693841f15c62b2c43783811a4634c4211897b0841108e17a8063022a108c7628e828847112421b8d1d1a42054404744218cd61b9220fc0631b02109c23684571a4634842b882f512fa37e446e866b1a5a2ab43028c0d161e2d140ba811502461b944258d1a87db025c3fe8d2502ee1bb468a438195ba34b45718d231d76140c181c3031a2d05de04b88011a3211bc03e80890126003c68b80ef0702346c20f82db1a4e0fb45718ebb02ed0fb623780ef0702107c385870d0e4a0fb442f887a82ef05dc691441f81de11bc7754177900234643858dc71a5e15c423787fd1a4a1c4c1f68d3102ee37ea1f6cacb1d9e260a0bbcaad08de03bc1c08d1b0f9a05dc41b85bb1d6221fc4908ee8870304ec0c2417781de11bc4a58d21027a061204bc177012e11bc1c0818487c7071c3b68210874f24844bf4381812e008c077807d001d043e4a98ee4812f05dc0878d2707022b8c6918add1a5a238468e8503012e346456b8d2f0ae22a4c38680631a2a0bd422486ed0c0a34946068b0f168a0e9c061802301ee05d4007812700a2348422b86330d6e25ec34e8905083d0e9e31986be82ef043c693838115c6348c56e8d2d11c2347428180971a322b5c69785711526018c08a804d074e05dc68a82f5089218146068b0f168a05d40618ecd0d7e00a404c4177809a05dc76e86bd005202e400743a7821e349c1c08acb1a4a1bb41d38d14810f021c68d43a78e1a1c2c6a8808910ee07fc42f410f87022b8c6918add1a5a238468e8503012e346456b8d2f0ae22b2c6988a9300c60f8c0878115009a003c01480270046009435f8d25074e2b5c571870d07ce0fb42a285a1096218e21d3c42708de115c68a8d2105ea03640ba85b9148617fa087c3e307022b8c6918add1a5a238468e8503012e346456b8d2f0ae22b2c6988a930e26018c210810f1a42257c6a28d3d001200e40288053083e108c37086e507460e9c2d4881710e2212c2f88d1b091612ec16f85a10bfe301c6048c0b181a2c645848b0d161e2e146838b7b175a2d1475c80c302061ac468a84491de60dd41b989a7111e227c7518739115a2bd24d3c88d134e22a439c8af5869a) (q (ReplayFast.packedGroup 6 0xa1468c40f39a3e03cc68c40ef9a3e03bc68a428d851a3462143c2871a3109fe13f8d1881f3346407c8d1482f305e468a40ed9a3203b468a40f59a4a03d468c47f39a5e1fcc694487190e234a253cca791a6118263048d2294832904697487390e634a2308c6111a4527c64f88d2c92f725ec6954dad9a5639746984ac79a5a34a45638d3095a734b46978ad31a512b066988d29158234ba56fcd2d1a562b7c6914add9a5634b456e8d2895a334ac6968ad11a5d2af66988d2d157a34ba56acd2d1a5e2b546914ac39a4634c45618d2e957f34ac6988abf1a5d27b64f68d2c95b334ac6978ad91a452b366958d31159a348a565cd2b1a622b2c6944ad79a5634a456b8d2e95b7348c6978adb1a512b8e6918d2915c634aa567cd231a522b3c6984981930234aa6a0c9d31a8127364e98a551399269650e89d313492bb64e98a1d12e617e44308aec86670ee419949d19a4236b468a448187720d8c0b389730bf212024b7cdb51a411b0652a89d08cbf1b0432f43ef87de25cc52a896e92d334c44b48d20935728744d5432d86c60ee419649a993a626a2370c6e11a4d36fe6978d311b7e34a220ec41d1a410a6e14d8d189b3336646964d378d3e34dc6934a19943a286269cc6c11a7125c61f786c114aa25c250dca5514352a465488d309b8334c46908d271b8234a212cc25d04b1168650e825d0bf2168212bc29d04ba095a0dbc25d03e206da14cc2991a310a5614a8d1885230a4468c42938526346214bc2971a310ec61d88d20876b0ee41da43ab8756347a24cc4991a3d0f661ec8d1e882b105469043ad875a347a1d2cd1f074a34821d7c3af1a410ece1d98d2087530ea468f43b787de0eda528ca511a5d292e5258d2e949329246974419883234821bdc37b1a3910462088d2086a334841a88d1c86bf0d8c1af437986f234721acc3591a41102e2058d2086c30fbc1b0435786ae34821aac3551a4117de1f7829d14aa17da1adc36307de0d6a4e7c9d3139d07be14e81ee83d707c414e81ea83db07c40f641e983e20a740f441bb83e209740dd45a584ba28741dc85a4950734c45418d208b4728742fc825d0772168a293c9d306c607c4293452393a60d8c2fc85228aff347c2bf8d22874734841d18d1e8b0734bc2c18d2284a7094c68d46078c0e348a2f0cd310bc234822f8c5f914aa0a742f84413882634822e8cd230ba234c220bc4171a41173669085cd1a45174e69185d31a4117ce1f7829d14aa17e42f942cb8596346a53dca7b1a610b1e1638d1a859b0b3468d460d8c1a348a305c60b1a4517d61f7829d14aa17e42fa45ef87de17e452a85ee8bdb0fbc2fc829d0bd917ae6988d1b0bd634822f1cd310bc6346a2efcd1b0bbe34822eecd231a36177469845db9a46176c69845d99a46346c2ec8d208bab348c2ea8d1a8b9f348c2e78d1a9b9334b46988dc91a511b7636e8d268dcb1b9469346e78dce349a6cbcd291a6234546cb8d209a6b345469a8d1a8c6b18d46924d3f9a4a34fc693463d8c7a3492319c6331a4918fe31f8d248c6f18dc6924ae5943a274c4308a5512e62b92575c9d312e6218452a85f915d536ae68a8dab1a4127ce4f98d2c845708ac68b4227844e345a114c2291a2d185e30b8d228c3f187c69144098812347a1f2c3e51a3d0fae1f58d1e94a7294c6974a4f949e34ba1f4c3e91a3d18863108d228c37186c69146198c32348a1f3c3e71a3d020e0418d1c812b345404a8d1c811b023468b421b8436345a049cd150126345a044c0891a29021668a80851a2d05f60be8d1480f7345403d8d1c81330d8c0f88167013111f61f7897302ce0d8c1dc847c88f70d8c2fc83ef077225cc23d433186c60cc2197c36307720cba294c3630bf2274c0f8852891cb0d8c4e9897311c91e5669487951a591abe3578d248d631ac469246998d32349a349c6931a491a6e34f869a8d3b1b0434e46918d223492347c68f1a491a5e34b8d268d1b34943468d2682270ee412e869f0225043612e83b902ce0432088c3b90d3e059c088415d8d82059c14e815c82b70fbc14e816702b5057e1f786c102ce057a0b0c3ef053a059c360816085ab0b5468d42d985b2346a16bc2d71a3506060c08d14830f061c68a46e38dc6349a320c69f0c8106fe12e81be837b07c40de41b984ba07c40dc47838f0634b23bfcd290efe34b20f2c1e51a35079e0f38d1a83b7346c0ed8d1687b70f6c68f458f9a46347c2c78d188b2b34642ca8d1e8b37346468f859b1a5d16466978d230b22347a082cd1f020a346207fc0ff1a31040e6928d150206347a1efc3df1a3d119e68f8d1d08ce3452228cd211a3e114468e446d9a3e348c2368d2a88d7348c68a846b1a3d114e68f8d2308a63482084cd1f0212349207dcd1501f6347a22acd1f1a2a1154690485f8d82295414e885e82cb0fbc360829d02c9058e1f7829d0d82059c0b1447987de17e41b18167077211e223fc3ef06c6059c4b985f908fd06160c28d148307060c68a4189831234526e8cd2d1a36374469141079a4a041c68c40f79a4a03dc68f40f19a4a03c468a40fd9a4a03f468a478b9a5a1e2c694480f901e3462359c6b31a491ad635a8d248fff34a43ff8d2e901b34bc4068d18900f346469788071a51371e6978dc71a511fde69287f71a5d1fc669287f11a51202e692880b1a31202669288091a5d) (ReplayFast.packedGroup 6 0x346a71ece3d1a2d38366918d2f1c1a346a6fdcd1b1a4a37ec68a4b0d9a2e2c34691408b9a2e022c68e4e5f9a3e348c6988edb1a2d39766948d1b1d1e349a57acaf51a2d35be6928eeb1a4d274e6928d6f1a5125ce4b989d306c63ac250ecd251d3e34a2110cd171a3634541108d18853b398468f40919a2e0a7404842439a5a34a46918a1d048506766988a1d1a460674694434f9a3e34841a78d1c8483347c1208d2a898f34ac2638d2c86ef34ac68e83771a3d38e671c8d2482e334540b88d1c84bf345412f8d169ae735cc68b4e1f9a4e387c6924dff9a4a34b46ff8d26919b34ac68e8d27119a3492647cd1b191e3462725cd151a3a392c68d4de19a4e37846924e599a56348472c8d26810f345c0438d149c2707c47094d899a4e347468a8d891a4138c668e8d211a2a38c468d417f9a2a34840bf8d1a9bfb349c68a8dfd1a35149669185251a2939166928e451a5d07fe68a81ff1a352e466958b911a59272e6988d271a5634544e58d1e9ba7374c6944e419a2e0a7472f4deb9a5634c46f58d2697272e4c6954e059a36345c7028d229c7f34ac68f8d211c7e3472719cd231cd634c26facd191bea348a713cd31143a39046944e079c0e34a26becd311afa3482638cc711a2d389668b8d231c6634a270bce171a55382e50e8d2d1c4e34a24e4c9c91a31376e6908ddb1a2937de68a8e0b1a3537566ea8d2892cf259c693496b9a4e25ac6904dc39c4a349a4b0cd2712c234c24b1cd2112c634c26aecd5d1a55254669389511a55253e698894f1a55285650a8d309427284c6984a11942234ba505cd2f141634c2140c2811a310a3e1478d1885070a0c68c41b1836234620dac1b51a3106ce0d98d1894ff29fc6984a85950a34c2125cd190496346a126cd19049a346a4f4c9e91a59279e4f38d2c9347268c69742c18582346a161c2c31a35106e20d8d20938f34b44e38d3083c7078c68d45999a32166469749a19a5a2684697458b9a46162c68c425584ba0a7412a4a17943a295450b425b853a096a0d6c1ad1a2d069668b81a51a3106a668b81a91a31069e68c81a71a2d06be0d78d16835706ac68b41e183c2345a6a1cd171a36274c6a141d79a2e075c68d41d99a2e076468d450f9a3a143c68b46db8db6349a36bc6d71a4d195e32b8d26938b27146964a0d9a622834697496d9a4e34844b68d30950334c45408d20941f34c45078d2e8bd334c42f48d1a8bcf34c42f38d2093d727ac696450b9a46142c68b451d9a2e348c28e8d1c8a2b345c28a8d228a33345c28c8d1c8a3734b428d8d168a4334b468e85211a2d086610c8d168a2f34b428b8d22842b085468b421d843a345a28fcd2d1a2e147c6914d9f9b3e349246cc8d91a5923464688d1c919f233c69648db91b634724f7c9ef1a59234e69588d31a59235646a8d2a9b47368c69548cb919634aa2cbcd2f0b2e347a2c4cd1f0b12348a2c6cd2f0b1a348a6decd191b7a34ba2c9cd2f1a32164c691428985123462307c60f1a45161668c85851a3d161e69785871a31160668c85811a4536866968d2f1a32370c694479b9a5a1e6c68b432b8656347a192cd1f064a34721bfc37f1a390ca61948d1e864f0c9c68f48e391c634b21c3c3871a390c8668e83211a3d0c8e68f83231a39144e68e85131a45142669185091a39358668e8d611a45367668b8df71a29235e69588d71a39237e46f8d2a9b0f3684695499f9a5634c468a8d9d1a391aee35d8d2483bb077468b41df83be345a400cd291a62361c690407d80fa3452040c0811a2d01fe68b807f1a3901e668b80791a2909461288d1a849334641248d1a881f103c69046cf8d9e349a162c2c51a351b6636c8d26827b348409e8d14828734840a18d14828b349c0a28d14827f349c09f8d1482af349c0ab8d2082a334840a88d268277345409d8d1a829b34840a68d1a82a734840a98d1a828334540a08d1a82ab349c0aa8d1a829f346c0a78d26828f346c69081471a291e4e69488011a311e46696899f1a5d17e63c88d168b3b34b43c98d16877309742fc83b90b3921266948d311092349a32ac6551a4d1a5634a8d268d17349c3458d248d9b1b3469346cb8d96349a368c6d11a4d1b4e3698d268dab1b5469346598cb2349a0a5cd271a42052c68a49579a4e255c6954dcd9cc634c24afcd271a56257c69041599a4e34840ac8d1a8293349c68a81491a3525766988d2112ba34aa206c40d1a410e161c28d1c82f705ec68a43838706347222dcd211a3a116c68a446f9a3e34542378d2a88cb347c69184651a3936de68f8e971a4125f64be8d2a88bb3484695845d1a3911d66958d1d08ea3452231cd211a56118c68a44719a4634542388d1c8c2b185469146138c26348a3facd290fea34626aacd551a491a2669286891a4d213e698884f1a4d20f6693883d1a511af635e8d248d6f1adc69246b98d72349269dcd3b1a4935c66948d311ae2349a6a4cd291a5a35246974db19a6234b46d88d289b6b34b46db8d309aa334a46e68d2c90f321e4694421f843e345a3cbc7971a51085e10b8d168f0b1e1468b47879a2e1e1c69647819a521e0468b477d8efa34a2430cd511a511e666968d290f32345a3c7c78f1a591e263c48d288f3b07c443089d30f39042e68c8d250216347a080cd191a4a040468a43dd87ba347a145c28b1a310f861f08d1e850b))) (q (q (ReplayFast.packedGroup 6 0x3e2c3f087e51efe16541f38f671f013e2e7c18f858b361f8c7c24f89860a0f9a7c3c68b120d3e1637888d51a7a2906724886d0d1629044834f839ebe0c0434f87cd07ca0fa4182802d1efe361c1b18a5314a22a4c5688abf0de2140c2dc8603181633845d688a312f60dd4198842100c601c42598d3d12021bdc07b86b7001e198c33686e100aa089a7c0c8a306613d7e3e68f5f15b216445298f8107ca0fa401683631b0d3e063e68f5f0b222b645278a531b0e3dbc00580b106c639e27afc7cd0fc21f947bf858f07d23e0446b8f5f076d3e062c78551052d3dfe3f087e502153df62c7810b07d11a7e37b869e9ef71efc3704f778b9a3dda7bcc6e50dc21efc34d4f778ba612427bacebd1d96152c1da4f739a36294a7b7c9030aa60eda7b6c7c904b53d7624c83e89cd303cc082800e9cb33584734849087bb0e8c1ee8d61070d36560798d948d3f3d743f28e590d3e3db42c8844f1b0d3a5e16b8e9713053a4e0268e929edb109c2238443085a2b644ac4f6b9aba240c20e469f9eba1f9472c869f088e361a34fc7cd1eba1f9472c8427139a1a7c00780f707d2235e05f86bc8d3f1f347ae87e51eda293c72c842711ae10dc21d869f1422358431048d79eba1f943e68f6d14a6109c46b84ab1a52188246bc00d0f9a3d743f28f6d149e109c72c89cd11ae3dbc2488f71089e3daa7b8cd610ba618627b7c3510fca0e8c508854f111a22dc20e4f6d884e39644e686fb15b210dc7b28f6b801e0d4434f810f0de2055a7b4c2291b761cac0df46e794aa286c3e286e69ecb03dc6cac3a507d127360848d9491af39642138889110e0c9473c83e5021203dc0078f6511ae113c21d8ad515860e8c1a88d61070e01fc027889f14a2286c387870d139a06e44bf84910ba613927b2c89f14a5396621384490866113456c86f11cb10d8e45383629ebb109c3e68f5d089210fc085858f1cf2163c08588a31eca3d9e01a8ed09ecb0cc4259829a9d6b3ad40e94e3f9c7e0fa27b1c7c515213d8651089e09ebf241435e4f5d9b0e109c226844f088e10ec2c7810b07d239e41d183a509320c8c19083251ac21244007888d1cd3174c73888b7069e015445c84e4968b0b8c0ba8b41168a33f465e8b7b171609f413c82bd031e06341178e689eb717ac2124f59802a1c6c6f24f5791860d7a5e5c489179626727aac21106e6070419a80609ea71ba47244dad8cb23d225c8cdad1721297652e8a389ea3206c4354f4f8cb21b827a6cc83190221aa7a5cd7f11aa375a7a4cdcd0dc93d1e40b825d0cb235ba7a2c9f914753d0e42d86e49e831a2c79fc85b0dc53cf621585b90c013cee67e8bc09e7314144714f37871a3bea79ac8250cb23c32799c73503713cc63b0865e9e230c0417c82ed1e220622797c8410f193cb63ae8dc69e570c0417c82ff05da01e479542d383b60b4a795cf0b010d3ca611682ba9e4f041c0074f258d161b72791cb151a253c862d48e369e3f35fc4a7869e9e3b35fc46b886c9e37367c6bf4f0986423c2278cc80d0ff61c42789c56d0c093c460c380f903fd3c36412882902923c32787c70f0ea234da786c817104a1b92785c0ed01f2003a784c49907c93b8e4a58ee29e0b12ac25a83869e03129425683869dfb16dc3004ef9834e36ea76ec24905a93ab607d89d09a5334a42cb8ead1db9291e46a8a469d5b109c225843906423ab41f24a47884e10c45238d7e9dbb3b746c34eeb9afe3ba646a8a469dbb34a42cb842708623b7475b83e89dbb11242188d29084e3b6e07d80ef13a2003c763c07d030d3ae632c86e49d6f126469e4eb1954226bc53b4ca1997a328445a45d7800e175c6614ead89320972755c1c100c13aa647c8cb719fa3292752c9e314e23a7e66f8ce11a1936be5ee8dae859f0b3c16b8e978f860962698c9af14dd34be5258a530f76286a5ecccef17b21222694c445087a361a693c1d3133f3a94244478f957e267a3c1c7830f1e1c42690cdd7150d346e25b87370379346675786210b9a35824b2cd2712ca3482543ca871a61345e7898d1885a7345c1698d1a8f1b345c3c68d289a5b3c446944d2b9a4e34bc7878d309a4b34a47868d2c9a47345c6978d291e16349a68fcd271a5e3c246944a8f9a4a34c45478d269a3b34946978d291e0a345a52aca551e011436696850d1a450df668f837d1a39312e68c8d1718963472595cd2b1a522cac6974d7b9a3e3bf469146df9a4a1b7c6934d3d9af634aa68acd151df2349212ecd3d1a3907c612e81f11d8d0d8e1b18ea888430d8c210484b9a46347c4258d2c812f34ac68f80971a51291e6958a471a41144668b85111a5939ee6968d1b1cf6348a1f6cd2b1a460fb4694408f811e3472732cd1d1cca3492747cead1a51396e68c8d231cb6346a728cd191a3e345475b8d2a9c5f3ba46934b199a4a2c64693486d9a4e3944695469f9a5638bc68e416782ce1a7c4368d289d1b349c34f8eaa9baf34c46eb8d2a844b089468b4e6b9d7234c2545cd311a5234ac5458d1a9b0307c46c08d1a859f07c41678d1a8bcb179468d497f9a3a25fc68f4e2b9c56346a6a2cd211a46351468f48e191c2347a4aacd2312aa347a30ecd231a62347430e8d1e88d334ac68f8d1d08d2349a731cd251a2a3b7468f4e619a3634a47468d30821f34ac68f810f1a41254e69089531a3514ae68f8d230a56) (ReplayFast.packedGroup 6 0x2f9e5fc8540899f2fcc2674be597e2133a5f1cbef099d2f6e5f684ce96672fac26744a397d2128a598cbe309452cbe5f384a2965b2f94251448997b61222055cb3301552c7659880aa96372cbc0554b17965a02aa025cb1d00952c4658d804a960f2c5c0254021960e0082585cb1100412bce5858020800f2bcc0034163810e03bc12f8ff282c3058c00681609b5317246d44ba795362e9a76cc2ef1db13c0e491900c84871c3c1214b8588522e120cec48b0339389e3878e269627252c781428185ba2c4a0b3ca9302cd088614082209b5736ac0a3504b85ce412a80cd01920913fde7fb8ff29faf11447eb4fa38eaa3e8a5d6c2eb175937de4148df69e131144784480192de2002779c2e91de53dc62478f709bb716e46ed4e9d82463a72839c8251d1d05de16f8176988b1dd46224e4385da390a703c7751c0d369e2de8da69a6b1bec69a4d538a06354a81fcac3207d346622c8d189feb119c7fa4fe788ce3f9a7e8c4531fa13f4e2298fd29f9f114c7e74f59840e3d6230ec4650c39373e5698dce9a472b6c6914d4588a635126d8cac71b61291e2258a469b931dfc6e44dbf958236fa6aac7f71aa9043e6db810e92b311744ac4f2b81da323a6a3c4551a8d3c467958f109e0f007c7834dd595763752799c0331e65384e3b18e12a0e3176470c506f810e03c412f506d8f822862835c153001d41a60aa800e9e4f03d4793506783521c42832c80b0ff21c42831c1a50525418675d89e4a0bf0a6c14b81a50492003a82ec14f001d416e74986e0a0b31a3437050578f6e1c4282ac3f306dd414e19b8372a07b40f44e98781108621ea828c33707fd410631987109bd737ac8204fb39f5e3ecc4304edf87c63b7c1084fa98ac23ea2827c38b17bd41361838374a097071c41182bca07f40fc824858d1c654126757861f0b062c32823c1c10579411628e862095ef001c57b8cf0976b33bc5da50438b1a160c24850418dba213c388503f8c423abc28a8e32a07b21f443c883d0f193cc633a8f3104452e3e32a81ee96f719d411181a90c812dae16d902f10d608c41178c7b190a33f46098b7b171e2dac13e82bd03e6408a81dc8610ce940e643e8879206f20fc43050358ece1dd443e50339e763372818c06f06122f02817c279057639f45bc4bdd8b922a5416d886b17ba31e44d789472037342480d502d9d5e187c25285a5091e149a815c18d04f940a643d87930fea211438850278e5606f2812c6210c3e150c2fb848b0b49408e16d8211042607140e1818f031a359a810c5430bed407e54a8a3b147e27e44fb8b4713c6339c6098b6b07c6084478ac1c51a0d3b0e4af90029d4721ac4d78f149a0f2a547614bb3952a341467c8c131a122ecc683837506163a8a80ec9b313c5406e6838a769e2f323407e80f113a233ee12f8186991b06240c2813d04bd3206386885e97bb2a5416d877510521f944358c7b190233f46418cfb19ca28fc51d8987131227e44fb8ea1110a32346598bdd1e2e13cc4f14afb8a0e0f8c57d4f01845636ec780875706a207ba80cc5d30b9a2c34248858d0c41405e43c887d107e1e325acccd316b130ae6758c2aa02b3ebc7d9878ca02705440075011844631c4807c65903dd40364c3830b07ae22745e18ce1192d402e2ac8579052d40261c789f7128229d479184049c3b22143288e1d1911401e19d8d74a00b0cec19b8d74a0071b8475e8e190cb240062e9835e9fff2184333883d0db93ff62ed841c983732cc60d4ffb9d0e2e127fcce9305213ede4208fb69fe7061c7f981889fef01f404481ff001e03bc0c24ff59c963f9c7f9c0fb03fd3fa67f7825f030e3fa40c44ff181f6003a7f7c0ef027e0612626cc4d0e113fb642486e49fd71344293848d0bed3fa607d8145001d3f9e0c3818501de05c27f2c1c5042114ae2958b0d0afe173c7574fe38ea21efc3884fe1834a0a427e8cfcf161a15fc7e84fdf8b1e3aba78bcf170aca15dc2444fdd9ce605543724fdb99c6278a7ecc1150dc13f5e6b083531a893f5644d83749fa73f3c286884b1fa317347574fcf8c42187c2e989549f9b35645a04fcb8ec627ca7e4c43f00e205d27e3c43f02e92f266098bc89f8b20d415e4fc386760dca7e0c189030e02b4089800902c93efe026816497832f041eb4f379e6e10127decfb90f161fd47ddc84110f13ee643e887b0f261fd47dbc8470e213ed67d7878b1f671fd47d8c83d10f13ebe43e887b0f261fd47d6c8430e21145e28b86209f57158c7d4c38b07a93a261838e8897bf2f7c2444025827e05140078f0b031200941484fa79bea186a7d2c7b70f860a527d1c70f0ea23e866b18e370a9e28627cfc297052a00ac0de4f9d831e06444cd4f9b8046044a5e0c375178233f45d54f9989de0dca557cceb155d2bbe6758aee9f2f2be45a54f37880e0e3c79b4f959d223e4e0df8f91845200947484f8f829e1b8a7c6c79910f93e2e41e87109f07173c7c14f858b2618827c1c5d509213d7e18583749a370cd41b64bad9052172409182ba919b0a5c14a802b1a3521a6605869f99c22eb22a2c545076d0f7e4668f5f06021a7c3e686f70de221a443383df1efe337e5b28d3c87bf39245688abf0b72361c69e8e35161e240c5b28c0b07be33845288cdf130a2e4a5e8ccbd17a123367c18f851f161f343f08f7f0de223327c5cf830f9a)) (q (ReplayFast.packedGroup 6 0x43de28285031b3a37ea87ac56f0ada203a876cd871e962b2c8768c91104e439455f856f05da2a4c3e68b9121d2303c729886b0eea024c0c450f38ade43a46038e751cfa302470d843d0b6e0aec119823108ae2fc46788a09147628e44918ebb1d020cdc4a48406992337346488d3d214a43c631b8de0a1df23c451d41718312061409e8170a1db1f348728b910186040407e90bd0d6600e47a58acb21da205c4138dcd214a1b8a876cf4b157e2b2c5498d8705be15b421e850321d230246058c0f1ab21a7c729827904fa21ac119822f0ed21dd43b7870916aa2c0c783801506e943ae16f856d1dfb10ac77e50e9887a3b52873c30906e943965668f4aa1c7088c28a81bea1c3274c42290df8f0221ea86ec7b90d39436e422883f0e21436656790168e4f1c2c386872710be21da86bcc33177523862c88a528b9b17344704d319ad630d46bc89f91a6130d65818c350d0919266438649190543567e78d190a122552869c63310c21c444228874a1a301c412e4029809a00a258ccb191cd9433e32a8e2f0ea219d2055c129071a08bc0558bd3080523e68668cd71af2270c486838f13c62a3447c50cd926e24c46bc50cb8fbe1f4c38450c99362347474f8a6ea18f0dbc4f2886b060e353a862c6350d6d430e0ab80812183196465950bf8012003408650bd81fa03c400750bb975e0dd285ccb85216f2f2466050b592ce258444650b3989a335c4e050b187a60f4406585611acd42be173886b190a3884856c2bb057a08bc11890ab838a359a854c40706e6429e34f8bcea10724641859082a14b051409f800ea1471af43448ce110c221d283ac6bd0d1a367c670808f20ea33b2850cc9d0db9427e84e8e451c3e1c4284ec80919a1426e4e288551ac542662c78e78a12f20f4344829e99df21f4677887a805300a40075095830a06240a2813f212702240075091830a062409f8170a1031b3432a86b7005e18d431990810e21423e33a88b711422392846c233105e27e413a908b9706311a844c79515c221d27b8c8430da23dc2843cebb1d9e31346738bdf09fe15dc0c784a2a10b2aa448a8987210725e46298cb8a103230432c888d001e23ec05787caa0ff23f412e507d91fa36627e6c0d1031a05d47e6827ca0f715642bc83e8a0f306443b9898917ee33944ee507783221dcc4c4872316c60832820cae10f1621ea64fd041193e41d436e865513a61af435b80ad005e003a83acc9f0d121b3c4308d3f0ce9327e02c8055193d410642186d3207720f44e98711201b18cc35b4c9f8dba1a2434588610cea2284319888d193e1c425f4c5c117d139b673686590cae19544e9900d01661a2434586b1001e2184388888d0056227c39c500d93a61b8c7b8c6b7107a4102736c6e50dc220f4358903a97d308c42b289fb17d134763b68d099362278a67ecc4d08ae35e41888de285470a8c1054cef9086274a676cce10dca1b8c32c86550d1a003c4e98ceb8c6e3b42670c843107a274c669c71119a318cc7684cc5902632f6392867499671b8434486b1194a19d2654c0f70212003a653c7271da132962fc87850e21328e65186bb0d7a18dc31a863310261edc3dd86dd00b2195c007888d016e3e1a651c6890d161b3c3698c9b10261c4476887850c6a34fc4468055193f22e43b24c9d8d16097264dc6330bf219d264cc6bb0d7a1b8c3198c978f6e204a64ac1450cb21b84649c68b1b3132460c1808900fa003c34686bb0cca1b82645c1571d96017c372429d8b120a72644c6bd0dc61b843ac906486af0d641ab800f064e1242121c48b04850676567819c962710b458941679552059a110c285044131de56d8d1c90031bd44004c0588b23dc259ecc0516792ca66028b2896ab30145aa4b9f980a2e7a5decc0517792d7e6028b5e989b31dc6264c7598ee31d2631cc7718c5310e63b8c42986731dc6194c2798ee309a60ecc7718392c9e63b8b2696bb31dc5ae4c4199663102618ccb3186130966598c24973732cc5cd4b2599662c925dcccb317712e8e6598ba2990f334c6454bf199a62fc2244ccd30911320e6698e6c98db334c6684c6b99a63312611ccd3184530666698c189733334c5cc4b2399a62c8a628ccef18a12fbe6778bee800f33bc0034c4f99de33b2616ccef1859305e6778c16972f33bc5cb4b6f99de2dba609cceb189d15066098540899f304c26744a39826128a5c1cc1317052fde6418bf68157320c055404b9906012a585cc8316152e066418b8098cf32f46334c57997a315a58eccbd16392c4665e8b1098bb338462e4c5399c2314a5fdcce117f52fce6708bf297b733845ed4b2d99c22cb2579cce115e531a667e8c68913b33f444e47b599fa1ed2391ccfd0e452fae67e8bea966333f45984b1799fa2c5a010ccfd00412ff66848bfc97f334245fc4b339a122cca583cd09160d23e665388f898d3329447c4c67995223e245acca31169317664f88b4913b325444e4c5b9936227262ccc931139315e64c889c98ab327444e4c53992e2272442cc91110931466448884989f321c44247b598d21ed2624cc6b0f69311e63687b497fb319c3da474f98ba1d3a5fdcc5b0e9d2fe662c874e8e4731443914bf798aa1c8a5facc570e452fce62987228e13313c3844bf198921c225f7cc470e1115065fe854097db2fdc2a04beb97ea15025f4cbfb0a81) (ReplayFast.packedGroup 6 0x232407551c386ea1a7c5a151c193f628e28dfc4cd13c546f627685b30c0546ee302860109f213b42d68e3aa37326b44f151b7852e36f42f481d9083d46d61158dbb0eae07ba8d9c2391c7546b64c591aca363062c14c51af9b4a432a8d3c5d903ae469a8d6c4fd13c918fe31f81db03b20b048328df5052d18fe0a78155001e06948d680290c7e36ec4288e5b161946b635d8ed10da6107c72d8289234946ae0ed885705ad46a60eb800e90a3214442b8710a34f054c4c1824b050a46965868616a347262c8d0c9fb13ee35d28cfcd6b1bca35e44c5849d1246314a8cec5a50c2d466e79d83d6910f22244438970a3331f743e887089e3f2b3478f519786a2054c765519585ae15341685193920235045285191800e2e828c7c7b710b946365ad89e313ca26cc4d8898b168e38ec0e9823f0571462e3e686b6a31333c45035187978a3032095c12b230944be53a912f14ed395672a8604a30b37ec03e8089217a07fc0c251838dc246063458d3ca2fb45f44e9877f22ff211c43d517d90fa21e4420878aa2f72014768517981ba40aa8b8c48b0b4144162a883b4a0df41bc6fd4f518fa63d42812c1910fbe09f27a2d0dd0d7504ae0958e0899231f447a24c2d93f629ca5eec6350d7504ae6488bdd02562b8c6bf8eeb1b0e34f446a88fb11fa441408080fd020642f403e818700b2015461e8c2d0f2e326c8714c3d90064582616d0251fd640b2095cbdd192216ec5508c2d1dd62b5c61e80c3020203f408190bd22e20b7c2b889d1007220dc03c85050bfe30246038c0b1b0e34f44bd8f3b1cfa38b434f843d11ce45ac1848307061642b409591779ad645d66bc9173928a3ac261ed163185b324455085bb17ba44140808103217a0b7c215856d21d600e46038c0b1cfa39d459a8e2d22e220dc09a894b057a0aec53b8eb1080e1014742874d046608bc1c78c2d0ca23acc70e8c21185226340038b5f062a30f426481d2987b14140e28191165a2f62616c6c90e021a146168c3ca2e342f403e80fd1c9242944bd8e6ca2df12bc0de516593f629d25eecbdd22ca45b607e90bd13a23b1a8b5c3cf06de0e248b4c3351d79459e2dd8a9f1052390c15e823104663ad462689b319ea281c539512f9d4223d4897516597ba458e0c4915f830a455e04489d097bb324488280c3020203f40788103217a00e403e915717ba33ec8af811500b201544a58c9b21c61d9c652916315b21fdc6bf8d3d0cda23f435b516385c22a7c41487e522c621aa871d0e30451458e17085790b9220a43f2902f04662a7c63d8c8518f2356470d8b151c4238b413e82bd14ee062c3a689b31b763ad4683851d032e248c89ac4291e6d2f768ab9105217a00e408082e10206030c64885c9153e20a43ba913517ba04d456c8d7f1b0e34f446a850711f623f48b087cd10d62dac63e8559151a292c4c2915aa2c3292452786b70e66457625889a8a2af441485e807d00720404170810301fa030c6488a9f22ba457c8ab9158a2bf42f403e80fd1c92429432c897b1965457654f90eb181e394c6038e2d1cea39f421582e10b9220a43ba818717ba21ac08a90a50fbe1f4c721904b12963b8c6268231080a33d41c78a06a2b7361c2838b92a2b3252c09a85c9105210ac8758c071cfa39d47168e43057a10142038e851dc629dc3d9874d008a0e3c2648a0703a62d7c67b5157929604d478885c9153e20a43f28d87086243ec6038c0f1cfa39d47168e531c860af42038e871dc629dc43587b30e9a01143b78eb4a2ab09143288c2516e5454e31b90a4a2a304ac8a7c22f057545360a581849e37201478d514b907a1e2a8a4c0b90d79451e3ec8f44a28b227c898407980f2061a8a1c7eb04f945064f28b4713c544fe1c680cb07a944f64c487eb147d131e2638d7ea2773074664513985c21f942bc827904fa08cc89bc22f1b7144d6648911717ba2b64724513391aa21b2898ca490d6e294c3e285498a92286a5eec5c9153e0b8441487e50af22f744358911124631ec63c8d591c5a09f413c818d032208bc5818381128e2212897c8eb07a944b60c58226a25726ec53b512989fe449e0c78212a24729dc53a8381136627ec0c891231c75131e6ae84c6a24b0fa424c84c6a24713fc10951218e16217288fce71070d44761ae90faa23700240058164a22f2b7c469cd7f11a621b287bc25f031132468728f4b15262b2c55f91171922040407e8103217a15b43f281ff21ee44666e6885b1d71445e8728b911e22324408080fd020642f403e8f4b157e1f940c3856d01862ae44e890a500aa3bf44138c09181e3564729827d10d6062c3b38775044544561f483e7222712b4198511186120f5a887c5b72096115c740838f12861012886c1c52217068c1075109909a21e2648cc910d7a3b440c280b900520622883d0ff1a7932466488103220b34f487f8188a20716dc21882bb057a08cc117823108ae2ee41cf91019cde0ffc19b8eb4a1ff01f40448671001e1a4c35d50fd9b4a33644e150fb8b6e10c4587454587ce151473c50ed82923cfa648d0e521da43d43e68f4b15262b2c55f8c9121ef43947888b9121ee361c21e90e91816303c34f8a8d21f642f403e8dfaa1f7394c69e88e71b0e021c3ba8b931b26278c43589890e8e206422b8e8111620dcc0318dfa992337340a48c910d663cfa87cc22d05a1))))) (q (q (q (ReplayFast.packedGroup 6 0x18c03687670ede19d43118f23130e248c1858c589e473cdc7918380a3cf39d48f351e985d60bf40a788511c7a326a31fcd3d0d162354436812b1c12392457483f520661b7440b86e101ca2a7c4738d87085a18fc4a3836b0186031c06986bb16ca18cc33686710f9a4194428873b0eba17246af91eb10d605bc3ba822909ce47bc5d58ba91c3639d48f451ef86ea0dcc1858efaa3d731ec6428e1b162a47a68278efb1dce0ffc1e18a3a9abf2a7c3b78d5f23dd0dae4a38d3d0d16235443683f520661b7437080e51c122a7c4738d87085a0dac3e687dd0fa22d9435b8f271d26188c336815500aa3c0c2e48e811d42115c39d876910ba1f047c3838923d205d47e4822909ce278c66e8ce71e762c541e7836707fd47a66c38b41167e2d0c79d8e75151a0f3c1ff83651fa90dae4a38817153e47a48278e8123de0dac2df85c514c638ec4c58a3886d72a7c8f4904f1af23a0440b842d23d605d47e4806300da019c64d8d6b10a20e341b587691dce115c51c823d13aa2eb4539918d971a34421b5ca9f10d631ec6428c7d1e76388454683cf06d646328f7ca9f0ede26244358a3918fa296c54689dca3d72a7c59f8b4f1c5a31fc43587690ede3b9c8ff8a72a3d3205c54f842d1a0a340c7108b491ca605d47e4886b00c601b403387670ed21dbc33a8c9b0c4621447818bad233f3a046bc8457047a35aa31fc8170d162a7c216863f0186034c35d8b650c661f3442885c923d2413c8f5463f8d1610b431f87cd0fba2d9435b8f270c46055478185c90702344c58a8b491e6e01b40ba463f8d1647bc2d485c90b7e17140aa92051e4e3f2431f50339a7a19643318f271bc10fd60728d3d0d1623544368e09153e239c6c387e50af20fd48fe85bf0b8a40cc4a38a63233e28e4827898b1ae940ce2e285bf0af21f9417b80d7153e10b490281751f9201b40339207241a1da43b78d0720662de45be8e2d151a480a819c76f0ed21d9c54f87e50af2413c031827d04f2062c11584e724223a8475d91c92066277a908c9f9046e28e4907c98b1eb148363f28a9f10d631ec63e8d59151a09f4904898b1312482e5578b4b0341482651c8a5f13b9481e2bc87e505ee035c54f842d1a0a33e4681919f17062f247168e53135e09f44358a6f13f24722902ca9f16822cfc5a18b4f1c3638b45468c7f10d61da43b78d072407480452f89f9143e1c244ef84fd1b49480653791ff93aa28e28fec5790fca0bdc06b8a9f11ce10b48f78947233e413c7408d7916a247f4036806700e235ac1c691ff079e2f1c5c08e5304f221ac11b87690ede115a8ffc36707fe2f345e98d591ca609f4435876f1e0d47f617b80d7085a05d45a08b43169e356479d869f18fe09f443587750ede3c1c1e791fb87e60dc28cfc5790fca0bdc06b842d1a0a340c67f8b8317922d24729827d04f205d47e4886b00da019c3b791c9046e2c0c8cf8c1f0c5947263b78769188a1c2418391c9160547be54f842d23d2413c8f7817500da47ae79b8bd317a2394c68791eaa3df2a7c59f91ef1c5a27e453a51e99a0a33e458a91e79c5a101453a83f9871227d448343f58af21f9417b80d701ca34f434588d510da382454f88e71b0e10b440b88291036208436e8f8f0dc6055433586630cce003c6f0802b07f23f24432822b09ce3f5466e8ce71ab2386c58a83f49fab34f44738e0913c62d1c5c943f99042206c41485790fca2a7c5a08b3f1ab2386c73a83f584fa09e482791e9128e29847408a391312115a072cd3d0d1623544368e0911ce361c21681150246047c08c86e10dc619ac32c86630cce205c4288de10d6e1c4c0618f270f9a1cc42bc80e50b7e17141fa83f917660f3c5e1869f02da0dc25d9c309060e359a072c57905ee046408f8a9f085a2ecc82780e5177e2f0c716869f0702251c1fe816d1af23f541b840e5953e15e482782f70232047c091842d23ce0e046858d5902da039413e51e7928e0fdc6bc83cf1fab0c246b540e5953e15e48278fd513f2039451c87751316479a827c987124628fa7eac5791faa2a7c8978d131a220804729886b0ed21dd48278709032a2c0a7eaca9f175631ec685886b14ee0e044ec8fd51e052ece54f842d1a0a340c1008e5310d605b43ba822b09ce0dcc1fe8bb2a3f3045409188510dc947de5f88197190547d620391f397a22e2a8f8c28b051e1af28f7ca9f16822cfc5a78f3b1c5a31fc89791ed8ede21aa8f5c86b0ede0e028f4ce871d0a15e43f28a9f1036208475d8a3914ca3cdc00181951c99479e2bc87e5153e1c144fc80e50702342c6898d591c36080413e8a391bca276c873504f8af2356479d8e1b04f209f48278de318722dcc4c491c1048d413e2bc8309032e0dd41e78c4d09e2413a072ca9f0e0a1f441c080e510d5479642b8e2ea3c740948bc8d68a3c341fc862434f8bca0d3a8efc54306ed47762da8602a3b703446b551d987d218641d1850ca3af27e48a38891147114ae17582fd0a554756793905ea3a716bc5ef51d18c0218142da85af09ea36928e7cb5703a5473675a8c4d209e39ba3d3c7a71d69449e27d9126a397022c00781a5045547261c683cea38f156473c4f65800e35ac5ab8bdf03a627ec4d88a72939b27347b2800ea38b178c2f484909cb30a744e68f6507d239e4007849907460c9472c888ca37f074c27891be9193) (q (ReplayFast.packedGroup 6 0x37840618e351b0e10dc180856f21d230246058c0d181e356479d8e1b151a2d3c7298fc915a131ce69e868b0c66198c6f54ad19a7a1a2c6c38de10d6e030c3e681751076018c033806d0ece1dbc33a903304f209f48e487b3046e28e44c58de4948304540918f3e907734f43458b9313c621ac4c589890e8e205c36e86e32066045413c827d02ea1eb400a8c388a1720ec1efcbf118e50ec609583df1dd62a4c1d8850b15a22b644bd918b0de234f424c8eeb12f623543458a4110160fa437081571951462e3788ec2876700341d980ad1d7a3864805c4d906bd3b0e69e88e71b0e112471a8c550d1615b4405852b0c0a1b743708c07181a303c08a815702a239f47168b4f1ca6003c8058637231621aa1d8c3df1dd604ac18082eb05fa0bdc7618d871a7a232c4bd83b09d87469c793450b9c12142c09586f11d8543c670c805708394266005800d01313b0e1ef8eeb15d2257c6c38d3d119612643458cc51d86404e31b899f82ae404a285c50b1c1118fe1ae86048a1704ac378863e876317644cf8b0d0a160ec4838841d02a60d7a7b5c9f914dd18fe1ef8c550fca18fa62acd3d0d16257c81986e102ae054479390f1001d18fe1ef895f1a7a1a2c295812b1b0e10fc7758a9301ae15e431f877500e2141c4358c7b190a31f46ac820111ba2d24546827906e60dd41088fc71faa028c11c804309922eca31fcd3d0d160f7c4af863f1bc232643388ca28c7f15e409580d707be257c69e868b0a56239c77588cb1b0e2ba454990bf0c7e04540ac81511d26003c008802b005e1adc62a8fc700ce42643b38f6aa133361c4358c7b18fa356454682791de208c41178fd51bc613f42788e3a9ed70f7c4af8d3d0d1614ac4738eeb1196361c57487690ede46fc7b58f8707120ec4586822703824264778823316f239f415b50998e12115c5818c3121313dae50b848f0a9e0d7c7b551bf91ce1e7c3dd870908ae3e1c5818c31071242661178681200709e458e8b7e98ab15e45a08b43169e356470d8a8d18fe09f4778904f10d631143b7898b09fa2eb675089de8c7f1a2c37090030cce0ecc1d8800f161a00ac112452b902e20a40ac86e287bf04ac31f8bad07be0c0456c852a87bf04ac3788e09153e34f4473812b1b0e10cc46a8bad0c7e0f7c724886d0d162b644058c550b722c3c37086dd180e303c40b8e7d1cea394c43587690eea1dbc84c91030216203c5b2509982aa2144654909c975b2eb4378812aa0a327ec5f54bad8c7e04ac7248d3d12f61a2c66286630dc21b748f48d3d0d1618fc724897b198a198c36e88170ce218dc7048ae90256361c21988d515320f7c5d6810b21322d941828331096610848328d730eea01c4283886b06ea08046424bad8c7e34f4724897b198a18cc34586630dba214440b86e10ce219b431b8e0915d2239c0958d87086646fc1ef8bad192e2d940618ca902ea015403890e2975b17242198a99167e2d3c73e8e7518fe2eb415e886b046208bc11987690eea1dbc6518c4d17de32a45dd8b5700720e7c82881d2998b1a2c6f086b7021632a432c86e10dba3a4c3db8cc4a37f18fc72481151a7a25ec34586e10cb2198c6548de0a2cf23745fa463f82561bc431f499f933e1a3c3498ca51c7a08a411581db20cd267e35d86bd0cda19c483281db04511e9e2e48a768c7f382454f8d3d11aa361c095842d1c9221b4345863f15b20c042dc8e35161e301c6058c0d181e39f45468b4f1ca6315440586e10dba205c8f3899f10d62e4c4f187cd0e3a26cc4d88b650d6e030c31981751f9221440338e9d0f4e0af24cfc947102e0c042168a9f0b722c3c6068b4f18161a7c6038e2d1cfa302479d88e70ed21dd43b7900b101e2d940618f2702ea00e40aa806d1d3a0af48cf830b06de0fcc19b83cf03a6159c2ad899ea0171dbc3ba87690602035c0ba806300ce326c8b38850901719544054c55822a048c37091e51017198c72286b68c7f34f434588d510da382454f812b01ca0fd481986e10dba205c8f4863f0aea158c40585c907f21f345148b650d6e030c7938e930cda01546298e2d14e626cc4d88da52331314e3e88e09153e361c59f8cdb1f92219c11484e71fa90fe61fa8d3d0d16235443690330dc21b7440585c90ac615d48f4881701ca382454f88e71b0e10b4805894707f2030c06380d3077e0f341e386bb16ca188c336867120ca1d7462992030eea08a42738c55175205bc8f74c558b9239f473a8e2d057a0ffc73783371ec9314e06980c7153e10b43b7898910d605bc63d8c85113a080477d837087f3251c2e48e09153e34f44738d87085a47ec031806d00ce01c48df92030ece1da433a8623240a261c491830b18aa314c5e48cff07a60fe451a52059d0235e48fe8e3b1ad6344c19b838d162a0ffa901ca9f10d631ec6428c7918fa386c7108e2d151a0af48ff89871246277452d8a34a3ff3a048fe81d11c7546fe7048a9f1b0e1c0c382876f10d6321463e8e21151a0af47ea91bf09e2267a8fdc947153e10b40ba8b41167e2d0c5a78f3b1c5a1a7c63f886b0ed21dbc8fe8923061647ec1e951fd9d023b9c71d89b314e5402e54f88e7085a479c8f58ba918f2030c06380d3077e0f341e3886b0d7610140b7876f0c462f348f78f2313b62272405c15510a20b14793880b201547ae54f842d23ce2cfc63c817510d6) (ReplayFast.packedGroup 6 0x5847798407080a0aec77181c1066a08c411789f700c20e7c3218bbb0d9230cc342415f876225ec64f409780be057c9098097021648b204bd21302be025c916ced12457017c31b86351a7a361c24c9114a227444c1f4409787622b8c56b8571012e04ac0cf921300be32a40a983b115c62b7404b850502560bec56b8d3d1b0e043c2248ed5066a302c34f8372a4531a3c69e52278c6647ec0de886124470934149521380be057c1d892131da22b8c095843715ba025c28282fb15262b2c2dc8603180e39d431a863719be049c4a5840507120f9c1f49217895a488a909c3b115c604ac21b8add012e141417d8a93159616e43018c0d169e030c90983b100be485c65452258f5a09e290bc65912f63f72909c127033e05d22efc007072a2f620afc05f076220144e987f110de057c2ef8ad715c6484c75b9216a427057c1d889d300be07940f3897b1a7a232c6c3849906be043c163841c8bbf32a40f285de82bf0ec45718ad7100a15c4437887313a6025c09582fb15962a4c02f84370b7218046048c071ab239d49099215024e252c202838907ce0fa490b84ad03ca079c2d085470a8636040af800b01721aec31a92238662361a910c9f711de28ea90ac3b110de274c4bd8f24a4271f340618ca90d6a09e40f2822d05a2013402c8674812f0ec490a805f15c62b5c9118097244143c645e835e812f0ec490a805f15c62b5c911921301ee32a40eb922510e221048fd8097044606bc39a85e50d6e1a7424c8d5d21e1489602f921507622b8c56b8fd9244720144e987f110de076c2ef9217074a0e8c12c82d10826107a2efc0f71952054c16b82d10bbe096290ac3b100be4854402810b24433b4490fc7970c6647ea90ac3b115c62b2c2dc812b086e2b5c17a8ebf180e2cd490a9219024e252c90ec3b100be1e5c8fd8877012e18cc40b8c9b0d6e190c90dc6770d9148663cb8e5ca42b0ec45718acb0b7204ac21b82f515ae3afc6038e751cfa30246ac857100be274c43781db12f64864093894b242948661d889d310de3c9632a8f251a7948562028389242a485e1f383e9095a16842a38543083d485606180f71c7a45da31ec70d0c7a1adc76880b30d39484e0ac895f1ce63974906c6e30d121e32903c2e905ea0bec7dc88051f773eec3c65205a07a0bbc171880523fb39cc43c41c9960607246d2517b93c627945338989130e47f28bbc873240d3d968dc876496270b4416b854d16253c6e2d48f369cdb27dc51d4c8f93a61ada589c2d10dbe09621d9cae307da21f442389d280bf0ec40958f1b1cda017c17482f505f620143cb823b90ee47ec42381a90476326c11188bb03ae197a11dc0811c7a3c9c647405f876234f470488d500be2b5c6bf88fb11fa30f202fcd3d11ce3c6c71a8e091b0e39b41d8812b00be3d2c5898eea80bf3c6c6c38e090256110c2b78ed518162a346038e2d181a2ab469e88e71c6a39b41d88acb18c2017c06180d7018e034c8bd880520e6188c31986370d7a47ec34985bb001e00e46b591731af2261c491830b18ad017e1d88f1b1c6a38245568d870256110c2b78ed518162a345658c611cda34f44738b1312f61a7c6038e2d1cfa302479d8d5906ba232c902806300e2019c0369207241a0ecc839805f0c6647ec2dd82bd057607041148223034e148c25d84d309a210741c483cf060e3d9411e823b1faa2f643a191ce80bf3b4435b86751e4e241402f80591d790ece221856f1daa301c7168e7d11ce0ecc31186331e0647ec41b85bb057608bc8bb43b39da20ecc85f810d00563cc2906c06d00ce01c40318115024a046c8b58b0306160d9c43b8885108e21044a289af0e2222d43218c9aa40f1f3440289d304fa062c11181c11de6076a902cc0d169e302c34f8c071c5a110c0ba837306ea1b1c36281150242046c19a830906163b2c58185a91d622212630c76710c21e7c7ea4b13888615bc76a8c0b151a1a7c6038e751812386c55685b9024e252c5898405080e3a1c1c6833917660dd4038806d1df6378c4c3904f1b2631844ef871513621de2901c06302e947ee7db8876a32346441a5517b8186035c8bd4e6d9e360ec40958e6d05d20bd417d8e73100a3f663cb88769cdb3c6c1d88e4915ae15bc56e812b0886361c69e897b1daa1a2c6068b4f23f6327c031866b1fb205d264fcc9f1cda33b28fdc0c301ae20145b24f8b90863e2a8dfc68910c13c6e1d8812b15c635fc7a58eeb125639244438a411c12361c69e88fb11fa3c6c79f91a7187a2a5469351a785ba0b8c402918b8f2e21f279fc0631a5a01c443e880513a61ff450e875d0eb2438c31b86749a4f172441b8127085a3f1c59f8b431cfa39d4716869f1dda2c4c2038e87080a29dc3a68045071a2ecc1ba84fd0a0e349a78dc3b10256030c06b8f1a94832874423884113a6218443e43b182561bc41d88a4112ba3d2c55f8f3f1a7a31cc6624f4382b23d0a79fc3b11e962b3455f856f0256110c520895d06022a4c5c88d871a7a232c71a8c5518e643a434580d70fca37846048c0b181a303c1d990bf1ab2383c5468b4f1ca6043413c8011004600ac6f58ef1045e20ec3ba8071204a3b7a41dc83b0ece2e3e33a822318e22e3a6f5c1591e7d2b467e3837306ea028c02183071bc9290609583b11e962b3455f8a93172225ec3788d3d0d1629046398cc51a7a))) (q (q (ReplayFast.packedGroup 6 0x109c23c850100e232a43018659181a2d3c0ba8115198b3e3c01a43db85fa00d41ed8a3188f2361a1edcdcd006a0f6c69e8c731f0e331450542419b0e0bf42dc9171006a109c23c83db01ee04246548e3d14623d0432c82411052015464d8ebf23d6430469e8f870f8232948a14ebf954e0c040618f7f0ae23afc6048c0d181e35645a78e531dca48763b3886a85fb1bc417e436b90b238da17ec03506d611b417e8dcd245e34f463990bf0d16203c35b42fda43a0bf41b5803508e611b48b880c3245e42fc407859314a6261491681231f922d0c5468e090a0e2a7c3ba89e4a45f00d44be8d3d245a1a2c4058c530dc148b601a897d1a7a43043459214a43b1bc490e505389e2414a915c55504b148761b5803508da45c48f590c11a7a2354704868b1016416c90a86e1193602b40ad90bf00aa203c2c98afb14a6485e11484ab1351485642b88511c8a40328f5c97d0069430669e868b10161b72629c0ad02b52e3e42c871086d70dac17e82eb05ee3c9c3788a30968b01b41848b0b17620dd257dcca50d1e2e3a518c1551e810dae1b58e0894271a2486247dda05e08c45a2436b8de20daa1e2c9871246253a1b5ca1302462aac01a847308da030c2138afb06d61dd403885071f922d0c707869f151a084c6c98d3d22b60dcc1ba88e71316262419d830907890dae57d8f270cb2284c061803501023d0402a897d1a7a1a2c5c7867518e6025e69e868b171e08a4586852d09ce19d4311803512fa1b7440b88e702462aac239846d084e1724860894706d615d41fc8a3314621f743e88c531cfa38b415e886723fe253c04b50c19a7a2aac8f38c5323d52e3e3368ca50ff21ada57dca13024600d4239846d0186109c2bc90bf0fca25f41fa8d3d18e61a2c35b905b242a2e3c0388fc91f9a2d045a18d591c1e09e41178afa971f43045c752158e6200ac64b810d015a1b8a82dc66b20b5460e1118c7103dd430633385f9192e1b72509c6f114263c9c01a81550cb23e3e4be91829e8300d4040897d2181284e378803508da2aac23991710186284c3ba850712fa0fd47a085dd10b63f2471b8b43135a350e54689e2942745c401a846d12fa0fd469e88cb0bba216c3458e371d163e3c6a18a151426096420f520d9e760ec27a0c115006a11b4072897d1e8234f28fbc0230131477e2b78ec521d1472677881171ad145de2468a1b14a13d363b38f4ca2e3260401a405f80be2f7a823d04704453e261c089471af13d8667a8a0691d715b417c8f3d181e394c6048d59104a09f4435818b0ece1dd48ac8b58825b20944a58a7514ee26cc5c288eb136200e40968dd70fbe1f4c67e83cf07e20dba57fc279045a09f401c8817104e206457f82d105aa000c1c681c103ae16a48e483ff079e0d9c1084dd784fa062c09a812d15fe21ac3b3877516b3075c1114aff84f208b401c8817103e206416891e303ad253e185889c91fb3e1c44643b1871e24441ea437793121c8a0afc94715fd04ae18583d6812f33746858d931d423d84539405f871a35aa01ac0971dd6017c04b8d7f116e057c095837712e2221c47f88fd07ce0fa435d8035242d0dde095805f012e35fc6eb894f1142228c35d83e7017e1512095ce091b0e04ac04b83b106ee017c085815f1afe22dc5ac8f4b12e2221c55088fb11fa17c461e4b59812e2d647a54e3f909a438443c4b5986ee140c095809707622dd4903805f1952042c061815f024e35fc45b892b12e2221c2dc8aa111f623f43018c3d1812301c6058c0d0ae2356459a8a8d169e31840ba8063033e075c90e87cd1dc90dde7048d8700be04ac1bb815f0762025c6bf8f4b0866042c16e8ca90072030c09388b7125625c444385c9106e3cfc47388fb11fa05d461e8b3f16862a5473e8e751c5a3bb415d84051d0e29dc1188233045e0e7c4d88b47176e2d64641848923ee074c2bb84fb061a2cb21bbc3b1012e29020afce49012f0ec40af8377100a3b44915805f02be0ec41bb88051da204ac04b920d15962b8c2dd8add1526252c4508d87086e04941748b0f180e39d4202838907ce0fa431b859506610dde0958097241a04941d88acb106e057c57182e90b762b5c56e8a9300be15c42f883770a0a17fc6038e7d1de60aec0e381c5046208cc75d85050bfe302c546869f13ca07ec71f8d8686ef04ac02f8a9307622b8c56e8acb15ae025c90685f10ae2057c17485bb06ee11242818b0f1812301c6058d591cfa1a7c71f806324563b440b791769c7f112469e837509323e222f8c571024a20dc17485bb086e252c75f8c071cfa39d47168ef3057610142038ee314ee01142648231046608bc4fb89b1073e2edc5ac8c8317e2074c03587eb1f990dde0af809707622b5c5658ae300be38fc1bb91df22e217c2909caaf067a2bba906c15f242a337a8a1c223045212a40df4b1990e248320b0c16100aa088a0b0c6e100ba088a0afc05f195200e41d88ae315ae042c2b880c30256025c1748acb0b762a4c0af8837024a38d46c385ff089230246038c0b181a356473e8a8d169e3bc477982bb02ea3f54117806d0e862c0c384871b2285057e0af805f19520ec44af921502ae34f43458b1882bf0ec45718ad700be042c2b88ca9018604ac04b82e9159616ec5498437024618046048c07181a356473e8e75166a38b45a78ef102ea018c0af894b106e) (ReplayFast.packedGroup 6 0x16e4553894b104a15bc2fe8c09180e302c716869f151a3b8c53b89f913ee2d1c53b89b113ca1dbc22b83811836248c185889d06ea0064316494f8de2025a42bc55b17bd202671584908a9304a472143f9860212342588a1b149d0c06524854914a5025e04b812d19bd025e04b830087eb09241684301825a47ac18090c11c8a34f43ac8de122a63312180c12d23d634f46f0868b0c6e429464442f780fa424a04bce09012e391440788090f9a2a7c39d82f7025a00d42138d870caa47ac8608f8f1a7a48b440b88e71bc217243388637060238d423c8603180e303c73e8e751ca621ac3ba876f22050c0640b8a9f05ee00d423680d707ea1dd418043f58ea21d74871430190d637147e44097812e3822072c2d705a215342f7409795321f340968035084e025c2dc83011b0e11e45878c09180e303c70d8e7d1cea38b472991eb1a7a23546f0868b0cc61cb431b8f8f0dba205c64b87b710a221ac74e82bd0ed21dd43b780e507120ffc73783371d6a074c4fc823f16ae29cc5ec89d50ad628e2072cf87142e12342c2833107d5025e54c87cd025a00d4213846d08e647ac07283f507f234f481990650ff237843458cc50dba1cec31b881710ae1d748f48b45001e00e404b87750a0e01c44358c7b190a386c1008b49203e0dd41e58fc8812f172401a846d07ea40cc6628d3d0d161b748f48817025a378433888e707f2039454c8427012e031c069894f1ad631ec63c8e1b1c5a479c8278d5f1f112d1601a846d07ea40cc6628d3d0d161b748f4881707f2039454c8427013602dc7c389f5142e14b45a2886b0eea253a5a2c5c911ce2a6463d8c8518f2386c7108e2d23ce413c51c82bd128e357c4c591fe929f04b469e8de10cda19c401a846d07ea08a427382230316188c473903301ca11cc54c842710d6253c0b78096929f1dbc2e48a99168a034c4a78f231d86251c3418c331af1404e35d90131911469e0e08222a2cb0694111514393f208cc3da50ad89ce180a64cc13f0d1a322664c8c8891fb1a3435d86350e5a41943888c9719321eec36e80b70cae23f272ac7cd21ea3952828c85102921b9281bc1ff03ae0b427c7c12723f116fe2df838b0ac64142761cf23128e3b9c8048efb23de3b0c5d48d0f19c6340473a8a7307fe27541df82fc929f261c491894f175647ba7a0c9fb13f22f825a2c1231052172480482eb02ea2cfc5a18b4f1cfa39d4716869f18fe0af4435876f1e822d148f74f4189fa13c44ec91cd13f229ca79fc5bf22c93b161ba837306722eca169c78505a53b0e5d791ef12820e3c4fb891118cd38fe11885bd05751fde2bc83b11de22f5a096c7f7025a45c45accb59143a21144e947f7806a1fdc2318e3f1296040423a846f08ee04b48b880c3084e382450e883b11491fde704812d22e2229454a812d22e200d42138d870fee481c71a8ec31daa3a0c2b7810a9d8704b48b88a1d1c7e030c01a8427181630345468b4f18c221f44e986b5108e1d6409292030ce91fde71f803508c2252c3fb4ebf935e26cc1a64e3f806a25f4096917119de19cc64f4dd79d023352693cdb113a62114690c77f10f5315617882df1c7d30464c38a3696b3287481b887c914b200c43c887d10c21f043df8a4922c2229435b4aff9d8a180a475cbb306e920ee2b68a950b72140c2fe8c091e760ec46038e2d1ab2205c53b8eb113662e144918ba708ba1c4c16f8fb68fef04b48b88a95018600d4236847308c2196e5208f3f234e349a295c30709fa0dd222eca95070229d453b8eb10fd627ec4d9888504fa06646d243b9823e04646f142418fee2834524412d9c1204b401a897d08ba109c120847702020be4237856d157211d42818605181e394c6058a8d217a05f40bc846322e234f446588d50a56282c32d883b1492293c4c284b113be0ee44d68c1090771f34722921d1a29196e40b88271ac634841ad89cf0cb60794030412d806a11741208101217a05f40bc80c3006a118c23b85b912fa109c17c846f0ada2ae423a85030c0a303c7298c0b0d3e301c7168b3518123cec6ac80391a7a3cd4295917312963b8c475812d14ee1e943ef91e71d66486a22ec035084e090423b810108de11d485e817d02f2118c061845d0a5615b417c8ab90a0618146048d590fca09f40c58f3b0762303c7298c0b1c1e301c73a8dd715fe21ac3b387690eea1dbc8798b588a571964662445d806a0904237842708ee040417c856d157211d428186051812386c3f2904f08c6303c7298c071c5a42f40bc85b912fa3cd443587750ede3d044a583808483090422e86f118a911763788e090a5609044af80351b6e42fc230856d0602117406184271572140c3028d3d1812302c6068c0f18e61a2c6ac8e0f151a2d3c72986b71bd6416c3e6827d03163afc41d90c110aa391275fc279045e08cc038902522f21dd476f452b848214ac568ce09006a1184553895f06023b0c6db452b9c121f9401a824108c22a9c4af8db70ada0c0422e80c3084e140c8748c09181630346078d591c361a7c5468b4f1ca609e413e904f1a7a1a2c295886b0ed21dd43b782fd13162b4403690e695a32b4461c806724210bf651c89df135e3b9a13fc27f1b75090617e8035048228c408542418de209021edca0d149d090617e830107b62a9c2dc82411d7e361a7bfc2bd038642b275fc0c3006a)) (q (ReplayFast.packedGroup 6 0x4942818aa10b7620dc5878c071816303473e8e2d1c1e1a7c5a78ef3057645cc1f18fc90386071406980c700362c0c003821317421dcc1a6870906da08fc5d94b459f722bee43c89238f123eda08dd171012e2d648b88097114a00d421383b3024e36dc2b6809722e2035c4d289110b2a188c781811b23151656488812d1da10fe63df885e824f025c1d99171240e2694488812d006a109c23c8ed10d7a18cc31a867712462a842dc83f9161e16540938c07106e1d2c71689f51dc5248e09680971da21af42f8d22921a50fe631a863308f22a842f8874b12021f1418083f913511d2e5248a4f0b2e26a22dac055001d049e213812708f216e44a5859505d243ec41b8c071cfa39d459a8e2d1d3a04cc20286c914ee3b8c79f9173014e1d2c4fc91548b2b18dc319921f244e47ec2ca829702430934430411b81ae15c417a8ed5181a2d3c605869f0a0601c47e4811b02421b1c36289230ee62e9c2da85af11d5248e2b88ed51816383c2819127042606440c68ba71ad616d48e945f1884e15c417a8ed5181a2d3c6058a8d1c1e301c7168e750a06049c2dc894b0be216c4099921f00e205d406280d11bc62bec3b9876d08ae1f644914afb96b6364c10891230e920752559c12d012e428a4d2c097025a24448b890a29223361c5598727024a025c4e9873b0766201417a8803155a15c43e68035084e3b546048c07181a356470d8e2d169e26946db80d7209e3f248ef8ef104f209f4033806d045e1e1457d8d6b147e16ec41b891122e9269604b89d3006a0ecc401880515661c9c2f8884513492bee70d8d591de209e413e8231045e1e146b58a3f147233d472b4727812e274c421872695a3211c86f4ab3812e274c42389a5a2e22872491c12705ea15c476a8c0d169e302c34f8c071cea302470d8503155a16e44a585b1080e101468392210cb521660aa905c8e4f00d44be8f248be32ab423c85f08cb705d41ba80c501a2225477d43b38766025c5718b588767196c04b8ae3025a21641d986bd1da221f443c87271fc50ece32d809715c604b41d98879194e3eda42cc65b10b1232e3ec88af905e450a42cc09715c604b4851465b812e2b8c5ac803508da025c230885908e62b8c4a58803152a201406b865a90b3025c40189d30e7600d423688050f9a11842398ae3084e481481e8a4100e22a5406b85790b92048c7e68fc916822cfc6ac8f3b1c3639d413e904f03223cdc4a387f686d717ac1b548198302069485247d186e60dd419d830b1af11e1639084a118711d7e0c68de28b6316c419b84068de316a4548432f931234ca04bc097006a0cbc23186f115a10cbe04b812d006a109c6f08c731b8a11bc23a832f157e42744be91071c1234f446a8e3514163224505909d1aaa1c443af8d5f1572203c87a82f90c0a302c54687850eea39544f188171ac91e1655c82f921ea18146038e751cfa16a439d87850fa204d441382bb057a3954119876f0cea1abc483838922011d7e3ac875f1ac51f463c2881f03b647140d58222865f00d46e2847508de31cc6f08097025a109c559856f130225f48838e091a7a232c46a8e3511ce206435e8ed10cee1a4c480868f0c6618dc336800f0e222694197873b1abe16a42fe8c071816303c73e8e75166a383c5468e5315f62d1417f877512462e4c6c989e3131226b46b1881710b221ac3e8910f129222bc3644b4583be088c11481a709a2148a57dc5a315f6207c8e285291e6612e257dc2f90fca2acc09a882723da43ca40cc8e70ade2acc21387cd10322bec17f87750c0a395436186c51812301c6058817104e386c73a8a8d209e278c0c089ad03fe38dc0088f1a95f7419439d87cd0ade2acc2138afb030204545a282ed0b6e209c87d8e551812301c605876f1c3639f473a869f05760af40e082230452069c29184bb09a2357c4fa8a391316473411f823d1d8a2f6401e91ce968b076c5a248198f9a15bc55982f90c0a30246038c0b1ab2386c73a8a8d209e20643ba91791caa278c36186c5102e26b47908f3690330be43e68ab3103239543b387690ede3e1c09a90f29f0f3b0c40f81410c6e1aec79887b91e471cc44094819904e2064761881f102632940a086370e623cc2715c7bf1c55207e0ff8ec29033209c40b87e5156615bc17c8ed51812386c8278c0b151a301c73a8d590b461c343dd87b90d7618dc31a81ff065e269476185291e6645e425c91c5152226b440c881f0a062acc43286c30d8a3cdc2d585b11d762782761c093030138ae3e28d629bc300d423b8dc58de231ca6afce8b0eb62a22639c09715a337340968c731bc234f204bc035012e118c3788d5f006a025c56884629abf00d404b84630de2025c4af812d2302404a099c13319bf0ce42034cc5831e36e46f18a031c752d160bd916503fd253e185836e812f025c7044923822a248c04481809247045409a818100c601f4049800f0a02084c0c58f2a812f00d44a7847508de11dc04b9171025a109c4918b4505da0bfc17c8093101e325e0c08ed10c6e07fa5a2c923213a16e45538825161e301c7168ee313ea2d1469d8c89949245745274b45954e20942dc8b0f180e38b47718e7518123564491850312961f344078e4521ea39543b38775012645640ed8181044604540ff818b1d0a101c202801104ee0ce447a838d19061ecc8c449238a06) (ReplayFast.packedGroup 6 0xaea5c7c817104e3d22540ca3b178a340252ac2770c0229365c08c0e942320a44138dcc934f366c300458791ee1a1c86b83a086f72ae45874285957243ea011cf190ab236f42c382850516164c2cd837b0046269c638822501ea2bd437c8ad710f9269e4b5837a9347045c6f144d59e5e0b42011c4e709a6135428784d100463a4c4d140238886030c4c182e90046269c09185fb181a2d3c7e380631347088c4b5c7971346233637d803480472334793896b0162003c011822313471bdc3cb496b884a106c24086ed12bd2336004800d022200d4240841b1d9623fc1da437b9b7a0a2c07680f91e16040412f81dd044636ec26988cd00c20dec32c48cda14a0dee374879686d727442318eca859f32dc79d83d482a724ec49c8158829b1764167814d0b06410c2c9815306d6184c37d814706f6137c4c182d70f860964057818486f73b2c20d88ff076a02c40c2436b82a625ac0a682cf2086054c37d85d9028e0dac26984d51d96106c4c188ff06550dae2ec845f0c3d054e0a98fb70f12054c4238dc715b621f20a9c14d20862b6c0a981e7050f371c43c41538bb2371416b414d850e117c4d1836b029a0a1c22f85d91abe0b5a0a6c28708be05344d185d915b6186c22c837b09aa054c004800b06d6233429381ed091a1c3c12c8d5f05a923360ed821d0367371c43a4153850e117c4d1836b1346176456d861b09aa0534143845906f6054c0068953161a07b43ab887a82a71354007815303ae079416a85271b8e123425582590f9229320a6c9a30bb22b6c30d837b050e1164403814d03661354207c5270956294a0d9c9a3100e1764143845f15b6186c0a688cd049206cc007815305ae0dae3798e728367268c40385d9050e116422f837b15b6186c0a681b305361be408341b3919a093412588070952149c26b84d51ee606cc7db871105ae103c1b58a4f143622246a08a52919b201c4668a52829b1764586824b052a069410a814d130527be4d689de93470a1c4b5c6fb08bd230e5c18cc08eb7056416b44119ce60b521eec92b1272056421243af89920114753437b95aa17646cc861b0a1a27bc5088a4a86b31d6c3b182d686af214c5c742878bb225fc37d828686a71964007434f8e5e26a2194c06500d635aa143c5d9028e185c1438d6106520d3c4c143298a1214746b081470bb20ca41a7c55106f6106a194c1471b02013c0c342878bb23abc56a8617028e0b3c19482871d9623fc195898309aa0d3c1da91a5001a36021a7c4d5028e12341d7852719f50a1e19485d9059e185c0a384d3050e43c2195c0bb22090a1e269800d00b601444c182d7030615443e183b50922096448182868653176430b8147083641c426988c306510a1e2558286859f17642c884531b8a0d3c167841b20e2230c4bf86fb0c2e134c194c35f00a2061a167c4530b2217641ee82cf0b22176422983a3074a37147578adb06523b2c377896a86530d641ab800f01f639e2167c5d90b22114c1d191a509320e941a78dc5111a0d4c76583291cf20cac1af805b07ba0b3c07f43dd90123aba195c4530b22176426983550c3232a437a8ada86530e941d18329065612441aa800e86a7126444683a50746371422985910bb210441a9849107ba39e419588a7001e078c0c288091a5e3f7c4708a4b0f762a0416c48098df62b6a1eec5910c2e3abc26a8adb13060b5c37d87c304b203fa1a9c88d0b22268c1948e791d5e2b6c37d80fb001e0d4c2c88eaf15b61bec0c34353809e260c75782d70f862b0c52a8259050f0a1c528434f9b8a114c2c885d9069e0e8c6b0861685b3096416c434f869e114c2c885d9083641c4738835306a2003c1ee888d11f63c2440443dd864a0f921a7c4530b220c8c1f285d90646381401183dd1ce237840158591074612642088491111a268c1a743dd88a60f7420d4e0588a6164473c4de186a6114c1c388b71fad37160a38d5f8de605624bfcadb1d5d0d3e1a78d6112fd355655085bb161d34fe3b981a29a6707140e18e94994f1ee434d414d829a41aa1fac14f07e932266fa828f1c0931ce65286670f721b72611d0531d892f8e34f8370899f0cdc2674ba78e4a1e72559cdf50c2d2696278833713662f6a41dcbe3175e414a3bfc50106e91c9e18283ea8e0321e48a5887c8be31dfc43d875b0eba3a4470584b713e500d601a8e088b2b0344815412d902e21e204bc78d10f500d604b812d22e216548c5803510f221f443087890f7e1f0c35c8297052618dc8b740c787661e2443e4035806a031c23b809722e216548c582f108de15b423a850308c604b421386bd1da219dc31983b30b6e17ec6038e75166a38b42f891710b2a2acc01a80c708c604d423b85b708ea025c2138aa1129620dc0998a7722e61b244d887010ca2308c61f4595a2e200d4063847708ea140c231846f012e109c3e68803100a274c3fe90f50e4e2ab439d83b30b6e43ac09a8c09180e302c6ac8f3b1c3639d434f904f05be16548bc8f371292250c442883b00d22c0c488c0cb045e09e241dcb0923de032c3fb45958f9a43d44018aad100a1ff41d990eb1812386c8278c071cea04d42db90e1143a252c41d80dd1e6d0ece7db8a1c824f195469f411b95423cf2063cd87024e00d421383b3134a025c8b892071b6e244408d8b452316031c2ca90d3107e19b443a40c780e2)))) (q (q (ReplayFast.packedGroup 6 0xdbc00b80731642305c0038631013a1ab2594cc0b0d3e301c73e85030e122ca48608ebb099207341b9836f002e01ca860c4870b5a14fc75a80410575417601a89271bd1415e118901f989a33d45044fe59d1235b44cd4f1d81860602762cbdf176635ac07083d69d4b15bc6f4c46f1fd1368e0648d6a94bf3abc31084d114bd360e2778fe49abb029c29d8d829a5f0c2c49283d29803171c80f49a3823a268a5b5c335021d297e2a585f6869f0d3c69e486d896606fa11fc23f07c9161e0018005034102a605485868fbb2d7c0e98da504620ad20d0cb55160608bc13c82750ae6068233dc23120ad00ee01d86458dee00d2312c275054e08322bdc0710866048c3ee434f8932386211fca4b149e12d4453834e807700d478e8e0921822a7c887857b0eea424c63e8a8d007608fc56c87e308ee35fc8ad8d3d11aa21b44c28d5d11f604d452585c90ab216440718b6a8af700ec11f8ad91c123c74860910f05c219ec01a87e3153e11dc7ef90490b92435c53b89b30c4a18842c880e314be424c63d8c8504023564310855904fa09e40c5822f046215ea312cad909a2410c697457ba0923f7c31085912086136c6dd80631b3a07d62148ec4807708fc56c8e091e3a430488782e1006a1f8c54f847709ce297c8498c7b1ab200ec82486210ab2164482180e309b609f40c58af51b7500ee70490c1047e2b64283803b0b92256201dce0909fe141c27980351e3a430454f910f09ce297c8498c851c4208fc56c82e1007607d40c682b9057a1afc09789588077382427984ff1e3a430454f910f05c200d43f1867b047e139c52f909318f635646428e210c8a12246008bdf11ba2b642bd8625057a083401d8da30d7d189611984ff09e62a7c8498c7b1ab21f8c17081c703861afc626862501be1c8c812898513ae156452589f514e515ee13b827501c615ea322cad908ee08c42e082b903ea09dc29990d714e908fe7048f1d2182443c170867b047e37a401a8f1d1c12430454f910f05c219ec11f84e714be424c63d8e1b0c8a11dc7524f53924e15e48724ea5806a1f8c54f80930312061c7528009005603ec8da89270af212ec8724ea58dd2429252fc4770ece1dd4049893f831219f60c385b5845608a4056802b0b6919ee01a87e3153e34447168e5310d61dd43b48f52847f382478e86452182443c01a82e1153e11dc11f87670eea1da40498f530312061c73e86e9022a3a9485282bd0056469a11fc0350fc60b8454f909318f6321463c8c7d1ca638845468d931c36356433e867b13ca2cf401a898b13120e044f189b3047e36941188be90aca09e415c82bb07ee033402081388cfb386c01a905d110a27dc51a89890cfa22be68487088cfb19f4457467b8b8e17046d28577131628e452f89e0847f261c4c48a5b136238b449f867b22f62d1c11f8bfca21f11dc01a86e92209441e0c3818500fa3c2a882d0951e1601f40a28186a20325041c050f38ab237d42c784bb124e4392878c18501da33ea872c3a71476468c51f50df9afe3a8c89950d7925635fa697c4d108ee435c24684ab0bee34bc6ae8d7ea1af12442a78a4b149e1cbc44f89a8928b13fc27982051289430623b90e49e3b11dc4148a11159a35fa322ce0908ee19144d790e48c8b11dc87286451152382423b8a9f1e3a1d9c3b48093030e062486082e11ea638b4835814b13a2050c015802f1e613d4e01a847701260624061818721ae2b647a950d799f22de401a87e10dd23fa485289270af200448a38a3f0f0a09f2860c0930ece00d478580f900b2015446a8b7a9e3b382454f864508ee00d478e8c7921263f2e3748af51f95424e17087e310d541ae4a387a69f9742540c380f921493c767168e09153e191423b80351d463a9453b894702962bd40c34ea588ee16a42e4814b12be323470c80b119f53a8e37480348c8b382401a877505ce19145498ad9159a1f84414886b18fa2a344d789e31bd3141c6c346459c123a8c23b86451e95251635f82768c8b2aac01a87e105ce1dd441489af10d631e463e8a8d0c8a278c2838f1c8c8b38b44d7882915561dd44a28de914de171c2e089f91d9e19147e54ea39c1211dc01a8ea30dd21dd478e8d7f0a0e24ac6e6895f10da2a7c2e489af113e3a944fa8a4a9d470b9c704877508ee00d42c987e30dd23c746bf85071b9a284454f8ea2a0bb248448788849f97071c5fc44b18a3e1884748822b009e3f5c26d81ef09623f2a82bc56104f140de28f861ea06711dc88b502b826a44d280fc5c117bd404e2368acd1cbd07764aa80fb01de0a2c0ee800e9fe305248528145035646d27f1cd6b21993da624584db1ed11cae2a78a4e851736ec114872b095e00ac0df828a9fbf117c80c4f8790fa3e1c43d4fd78c42187c2a184db09213e1e3ae90569ee720fc56788749e67003c12b81d69e5b076c3884f258f3200d456e8ea71e4221ec3db88149e431e645698f8d1e5a21ea78dd1fb03b6274a779c2df1de53c2656988031f193bce15a8e7f1bb13a9e56e887c9d3b1efc35e4e9593e6227c4d5417f88aa05fa72bc0ef1fe1382e0eb82c1001e381607d81829bc3051c0bf898301de03ec8d44dc582920b523c3cdbb04521cac3c3871090a7093442991b71e1603e481b405f8716017a6cdc1a90b3a08aa6b3c53b014e359a6b0c0ff0b360a5a6afc5b7026a) (q (ReplayFast.packedGroup 6 0xbb4553809f1cfa301c7028e438a02291c3014e0580760bb40128aa71052027c73e8c0718f2206401a89ff8dee0694005800904be3c2c4ff87cd0fc20a6c2ac8e4f0b3527fe4358767148e42b41154819806a1bdc3748a471cee179e2b68600813f00ec553802505da00d437b86e9148e39dc04f856d0c0230246038c0f1ab23cec7168e5313fe382204fc03500760bb455388290bce390c15e86f70112070411680091e16027c7028d1b034a303c3e68f4d0445027e01a803b05da004455388290bce390c15e86f71d4a118c01286e91cee291c280904b0386180c6048c07181e3cec73a8e531ec620643848d5d16060ffc202809f067625042988925233d206601a803b05da2a9c41488189d4b00d401d82ed154e20a42f386f700123c2c01286e90112291c005818321ee052c2808603180e303c73a8e531ec63a9440cc7cf10313d8e3ed877110d53a9601d904b1c86357486b84049cef11bc7244e058016097c0d282911b76156427385fe9b5b13d42b485fe9a370024785906294fb019c6f145e78bce29f25c7c1a50016002412f8f0b236a0a6c148848f0f7a096a594c1150022002c2b6855d1c76268c12f846f1c0929f601d8025148e0bb453e8c8506ba0dec7044a7d8012045401a86f715ea28443748e09007600945238aa705da2c3c6048c071c92356479d8e2d13fe11ba508cf0b0301179e414803b154e009417680350a02291c3018c0f1ca6179c3f088199c2e21aa2f3c03b05da2a9c2808025148e180c6078e530bce009401d850105da2a9c52386031816383c6078e531422302479d8115105200440048035057208b437b8e1710320224849886b0422166c6de8f0b0d4e1aa403484bb03060f541eb8463060e017a508c82900760bb42ac85e7057208b440cc82900762a9c00482ed006a1bdc70b909310d6083c78587cd2361179e08a882900762a9c008800905da00d402081c70dee022470b909310d63c2c3ed87cf03061c24231812916050dae0e281c717b239da012ce09006a1ba4012413981fe0fa2012c03b0a06009421e8431084e191454982ed02960dac2f385bb15d204e46948c8506ba17fc2ac8d3d111212647ae83e501f60cc22f3c64500760094218814b12be10f42138d3d111612640878e190bce29f46d6835e86d710c421e842702960daa012c981004914c617682bd2096071429847af8126196432a91831e162062051d0a50301009601a86e90076382417680a3157e16ec1bd8c0f1ca6301c7168c091e763564549802513fe1eba298cd5d189a0f54298856717bd27fe414803b0b760bb401a87e3212615b4071867b0eea1dbc3b4827d04f208cc1178c4d0e12115c5dd8b551e0e0f5c1e78925122644bc740894707411ebe3229104804b191401d8e0905da028c55f85bb06f6303c729802502720dae07f8184827320a4549803521261d9c3ba8af5030603bc07d800f0cb219d44bd8d3d11aa190437086e50d2a4482012c0a30c8a00ec70482ed157e16ec1bd8c0f1ca6301c73a8e7d10522a4c01a81150296429472182bd002208b40129093046608bc3ba876f0ed2440c38489411606011420340258b360092051c03b1c12140c3228a93014615ac2b78139103a208c4138ea50eea0dac605869f151a364c8608c4d1312456a1b5c6450272209c50888170076028c2b7846f1c122ba454982ed006a43ec587814b0b522e3c7658e190dc6322c463835f017e12642708f630d3504e6322803b014600d409c87af0e0a191401d80a30ade11bc2b880ff0abe15ac7048ae9006a1f842818a9305da1dd44358c8511ba08041ae90fb161e25742d485b317be2d4c4ff82130346004400f8d1b06d527fe01a806303061ba40a547af8076028c2af856b0ae2382401a87e10a062a4c17687af0eea21ac6428c7d11ba0d745468b0f0b662f7c5a990610e060f8c0e3806f22151ebe322803b014600d409cc6e91d49028e01a87e100763824281864515260bb43028c09181e386c72980a31476249c237813910d61ba43ba8fe88273191401a8a9300760bb470485030c0a302470d87e1014628ec493846f1472262c4c483a7103a208c4138c4d1fd2140c3028c0b151a1a7c3ba905c814700d43f0803b05da382454985030c0a302470d83a718162a3434f8e0f1e762ba4051881d104604e45948a3f1312262c62687af20ba26246268cf50e1227fc6bc8a090a7a278c1ea88b101c2033c1b98069160527fe4c4870916aa262c47a89ff07aa3aec07180e122194306549905d973a34f44738d7913c622c459ec37306de01bc18f47af9526191401d8e090a060bb43028c0b151a00d43f080a302722ca44138823103a2ba457a87ae9653287c5c947af806a140c3028c091c360e9c6058a8d0d3e301c73a8f3b147e26244c58c4d19ea2e745948ebb141216cc47888f513c6132c3d74b29973a140c2d689ff0a7a35e44f188ab11621ebe200837306de052c00b831f1e3a0f5209cc865014700d43f0803b05da382454985030c0a303c7298c091c360e9c6038e7d0c8a21ac37487750ede1da457a905d147e27543d78b290f6614fc3848ebb167a16cc59982bd067a0cdc051813896530adc15c81150b6e118c0c347af9316302c34f8c071cfa302461b8503165228043d787b321822f7c5ae81d3007a01141b950c18b6613240e682bb06e6) (ReplayFast.packedGroup 6 0x383c6888407041608341a1877313b21db47a08a70913b11944e6454b81ae119411380d9007215642a58034808f00e42ac8035008e109c226854b88762732023c0390ab2011c23289cd0827119428e8621159e185c3cb83030452136c2fb854b07d1011e02383278dda40f2023c067023a00e42ac803505ba2a4c56d8ae1159e15942bb916f155e369471d8b95182a011c1c4889d1716104c193833908062c545e78cc10d3e0f644bc4413959e114c1d283a3001e2c3430b85a91eee105420982b5057606ac0e0883716323a4244ec067007200d45628baf0f2e0f644bc892d126624ec44283a50932223c0078e3d111a18dc45d867487b32454484915b06823a02023c03515c22b3c56d8a9300ce011c5c5889d175e24541f4915b0672114a023c11d00ce235c01a8ae1159e2b6c15a83d9008e011448a890922b63a044ba820122f726bc45a48d7959e172446b43d9823a2b84567916f15b6019c15a82bb039e01144178ebb07b21c9c1b843d9902e2b3c56d8a9317561a7c70d8cb9146a29841ec489d806a2e1c5c58b891c362b145468979125a24cc49d8e8108a6261c6e58a35060a296c44e89dd0e2e18b28b7c1cd067a13c42e389b317ca28ae5c682b4844f09942ac88b301b2034406b80c505ba030c6418d6b176e089c7b3856522ca45bc51588d6a2eb114c28e83211eee185a515c5591ece00d421d81230b860c9c8ba8bd31cea2f445c68cb51a1e0ad426284cd102e0f6450e8a2b144e29c456751758b8623cc20283370992132c1cf84650a3a0ad447a8621171a2a4c5678d1114e145be06280d11ad6030c06c80d7116615641138f6722ca15946418bb704ca00d416e81c522de10ec09185c3056a2e2c5e888f3066e11941f448f387fe101c479839ea2df030c06b8559044e235e22983e8844f030c06c80d7116603140688d6b22de09ac13285590aa6089c8b243d9806a28741d4ca9312f10c9e01a893b127a2b3c81e422785ba0ea41c48035044e12441d1854b0876048c2e183271cf2119419b83ff17a62e3415a84c50382071440b87971c7a287430a8228864f170c1c4830507b2185c27383270a3a0cdc1ff90a706dd0c9e2e18035038a0ad45c58b8917a2383c202820b125624f40318c9e844f00d416e848d053a113446b84531cf20c1419384b3094e003c113917500e213bc10590bba1762d9a8bac08122e31e5c1154227838a1e5c0e081c50102089a46bc035089a0e2416e8123076e170c19b890507fe1af435d8bd313a61ff431b8b8d0efa003c15a81c1038a020487143a9871200d405b83a5017e0ea421d81230b86124414e833707fe2f4c5c682bb102e287435e8acf13a620dc717429d88ca0a722a9c80315b623845278553092212d473c88d708a545be2ac84bb22ca200c56d8c051edf293c7b388d791ae3dba7b3cadb100623841f483eb1ece11928b2c5650aee2f7a602c45310062b6c73c88e1180a3d9e7b38362a2bb15742b48bde9cdb242473650ef88a20d4473889551399131615d84c5056d23a647490eea2b70dcc1b88497063d45666e18d98a2ab0494091896c919b0e2439348b381b22332329c8b30092194a47ec6dd0cb2195435d909f0d7a18dc47e800e99471b7465186650d75328e37186dd0d7a328c32a8e44a2a7101c20283370672359c2ef91cf0569049e10b91530e2219540ef81270ce9454e387868903de452e02e86dca28708ac8da8dbb194a017402a8530832f09f413c8233045e08c422b8199032e38ec77d85c3080d18960c887730c4944964ae8db71afd448e28185010f311bb637986ed006904ae48c812aa233213443a511781fa33aa887c74711562f5a886c829104e25b2796c2d505ae0934796510b806a1bdc3748af50292390a540c9fb0ac62a047d543538dc61b9434c8352a1af2144860c6e30dca1a5432a87109ef3003432c8f78a15b0f548c38604a127195c1af5063812637c2830cf0b030941760aa91189dbb053c76e5047907a1fd443b4f7b9ce621ea794c9b10e9229da36dc6d70db63ca27b1c5010c09215e2b388569e9b14143014f2985a2136c16a4ea585a20b5426d81ec9c9f00240448f0b1bf9012e0e18069067204bc0254e4388ee061a715d13f1f52091a6f8c149030d35f65a688770fea1c425a6c79310ed2ca65a68a3a90cf1fd491148198f8a38ac54389ce8b0f036c8ef45319ef61b920d0c03b05da06846428e21162a0d7429885870c0618041bd84e709d213d4322855900222e3c2b68b2908de03ec15d912507d21afc1c48e6e8b0f0094213809f007610c46be4531834232141ae802500760bb472141a1804a00ec523803b05da009440c81a10a02385c01a803b05da3d8c6058e0f180e39f40088009212621ac37b86e91e161f3c35386a9011239dc29881150306118c09781291bc62d445b98457038e0ae46f8820e8a63301c73e8c091e760bb429882ba834300ec17680251032301c73e8009006a1bdc57a81a1212621ac50887cd022a3ca468d41a1806a1ba401286f71cee2bd46038e7d002200ec176876710ce27fc704803b0ada0bb46048d59006a038c13c82330a061dbc3b487091812356401a80e304fa19ec605869f1e762ef45aa858703423c1c1eb83cf12260e84702c33906dd27fe00481a5142204548234819806a206452386030a0227fa04fc0250076))) (q (q (ReplayFast.packedGroup 6 0xcec77d865b19fa261c3ec8a3e91af2b3c19346199166012456780d904e2186428383268c33036401a890911ce22cc0248acf04e22aa422680d7018618646828d0104022b144bc86ed02de24ac49881cf10920dcc22985db1b820cd46458d45116b003c50c86370fe2227634486b88c33036401a890904e22aa402386190fb227f451d4619808e09c406c80351552242489e88830092113430c8483131628dc478897919722a348d689df0e82313466b89c28c33036401a8909110222cc02482711552113406880d705ba186439d89d3113a25e466088dd04020cf486c489d959e00d4495892f1262212481e85db00e21db471b83e3135a2bc467289e28c33011c13880d9006a2aa4484913d110222cc0248acf089a034406b80c505ba313422b8b9d1bc60c7c033837517621a7c5788cb90dda25e481e88e903862272024c0d9006a09c4554844d008e034406b80c505ba22d465b8cc1196a386c71082011c5a0124440890913ee24b489e9147146e262c45d89b113ae115c53e8618917729bc538883511ad18661b98375063e2e549098aef199a170408e80451f890cf616e80710a0e2f8c1ba8b9b063d012645a8cc1162a080446e8cb71c36036401a82711552113402388b301a2035c06282dd018605bc376816b18b218642838b0907c60dcc531804903860cf445d820b122a09b47664a6399062c0c6178a630e1118663cb8bdd1c7a186262ccaa90b9224ec202840706723bec6418915130e2edc51b89fb073d2f760a88c591c7a1a340e78bdd12c92f8e2838b0917c531666028a6b18af425c4304c058caa274c6cf8c9e8c3329ac32a89d30c3129ae01a908f193d22d606c803504e22aa42268b1114d6019c03888b496232424496897894d7036401a82710de62aa4226804701a2031416e8a6b19062c0c6b58de3185e1a0c45a850716122c444428933135e25e46028d1d13be115c50f898b105e232c6008d0b14e9301666e8ce7119623745f1c3e308ad2c4606c803515520b742838b0901a203140038ba11bc6113448a898712f205ac49d8a6d171233fc8a38a3f146e115c1338a61038e0ada536c69f151a0dcc75f89de916b036401a8271155222cc379844d018622d448a8979125624ec0e78e3d193d22d645980d9018a035c068803504e21e5c379903d000e3084581844d018622144548933135e33840b5887713a61ff439d85890c9a22d42298f5d1d9239e245ac5c91df6101c58a88b494d7036416e80c501ae034401a8271155222cc379844d008e030c01c811d009225e448a8ce1117640f43cb887713a61ff432a858914b2003c36f8151016e172477d83eb080e0c145f18bce94b318dc04686748b1325542c486111c4a07847c948bb806a2aa428381c3161222ec6738d051a26347452c8b6316ce2ebc1b983411af230cc6268a638d06232a52cc5071a3a2c240e18211041609b400d818f05fa45bc7a089d5240229c441788d7989a300245dc8dd0402082c1b98375031e0d0442fc31f173e2212024c039006a2aa4061892b127625d4024888f130e073c00786370d1e141c0e1885f13be33746738e1b11ba28fc44ec26d0415217e5348a5b14ce28dc15e8e211a091a3e3cb8e3d0cea195c47241cf82a233b2024c03512662aa44428d79173e30cc34180490e061c1489e8d0519fe38841008a8d22b60cf4022868f057a0ad45338231039d1a3e55485c114d2073e6d284fd0eed012601a89331af22aa40618049171233fc8a38c4d106a073c15e82b714c6099c51d4049806a24cc4428b9f0d3e456c02480450d1e20bc11988cb170e0ada347c035126635e46268ea10e7620d45fd89d30ece186667088768a970f8c626427181b222cc061827115c2152c50e45f1853e41f4372454b8a961bb4421454b93a6366467086bd0d1e217a1b2c79515c2147c43e89d30fe217c2138c8b301b209c4376884884e32b8450e422788a60e8c6e541e998263bec5ca915a808f22cc06c80d101ae030c2ac827104ca09ac11380470a9607a422983650bb62b3c75743658ab207a42a985650aee00d422681c300ca047416e8365152e2b84283916f04162abc71d8b6716c22e545628baf1cfa0f6415a82b714da25e21b2c55903d2154c22981c300ca047416e8365056a0adc2d485c10b8e20d4535882f14b21864273820b15e233948ec87779d76277a2a9cc050aa50d962298035089a070c032811d0ab20b745c58b891cfa2e345628baf1c1e3444105820d0dda139c2778507092a18642d485d30aa6159454b9165155e369471d8c1d18c62e5444e834106ca0f644bc892d110a22ec3bb862d106a1d0462c8a2314e522ee38c871718ad22765d78b110e7e22722a9c5531ecd22762b29165155e309c5ca864b10fe456a0f4c035089a070c032811d05ba0ce445d81e90b9224ec321d1f5056907a619c8035089a070c032811d00721bb4424864316ce082c10685070ece422440189d3048619540f44643838600e45d78b110c860dcc28387952112200c4e9824303d307a46da454b844e030c06c80d701a222cc1388265008e070c032811d007209ac2ac803505ba152c44e86ed1176235c273820b16c239f415a82b70b92205c8c0d07513a6195458cd0a113b3236c85a48d788ca156431048bb83862a4c56d8ae1159e15dc2e4893b056a2e2c5c48b8d17a2) (ReplayFast.packedGroup 6 0x3004152898b1702340c51c42af93f208cc4178035024a29f41578d0b14ea24b449986831af22ff467c91d6873b22cc45a8acf04e2011c16e82b9056e1704600816909e6063c580434988460c6445988b5159e09c419280c301b2035c19e8049008e00d406880c505ba18e462684571346378c032864b069234145c188dd04ee082c11884f28693115c6f18c4d17762e7431c8aa91cda0e7430e84f304162bc41a485c71802341c75d891506362cba325c01b031e300415a44f389e613fc5ef434991ba2bc45548e6d0c96341c51f8a3b136613cc5f2898706923b9a325caa9122a35e449989fc88470c6445988b5159e036401a80c301ae0cf41388aa90092011c06880c505ba1f64133826d0c72313422b8b9d1346378c21182b700ca171c53285c118023aec27f820b16c6386c5988a37122a0c6a18cc8b3116a2b3c06c80350186035c19e827115520c94024804701a2031416e8b871712386c7078a5d14fa192c417863908ae0c646f1890913ee39b40328a3704da08344ed820a94fb386c01a8125023a268c53184570fb239b2325c0d9018a034402380c301ae22cc19e827114ba2e346888b891c1e2e1c70d88b5159e00d4554832500920b74325863908ae0c646f18909125a27dc736806514de28dc13689d5041929765c48e0f170e386c6ac8e21006a2aa416e87eb131206443b9913d17ea09dc48a8a2b041a07143294a2b80ca37cc3174653841a44a40e186be86332e2470782dd0c7231346668457177630546f1839d00ca187418c8bdf09fe194a18ccb9d171a00d424185c7136613cc5f28349063235e448a89870c5a316a325cb8d1a222e1c70d8acf006a0cf4554870513f21f648a388cb1cda475c51583810b8e192a515c9750069192e01a8aa905ba0e045378d310b8226bc03281c30c9522d606c80c301ae22cc19e8049064a4352391c1c3057905ce48a8aa902e63b32325c8851af2369462684ff031e08cc580461d8b8208c45158be8833b067438842a5854a070c31c87d91db1090e570824313a50c9606180d901ae22cc19e80490dda238c06180d701b222cc19e8049006a03140688047064a187449d85c9152e048c21d82dd207a41d467087cd13a61cec32a90a111b6192c48a890913ae26240c88773116a188c3918bf7179a340c8e08a01880a101c1cf8bb7190e0d1c64149d7806a242448a893b0b922a5c4fe8b1513ae101c022863914c620bc685838093fb339c6898381105e31347508b9d14e20c6c50f89fb210e13cc4ef49d78b92388458a82bd056a101441782311d31192e45980d90186035c19e8049018a0344023907513a61cec3e68325207a00d430e893b0b922a5c091843b05ba25e465b864b1c36019489e8e6d14c5235e3e290d2918b20d40e3865b94ee18668c682bc88471f6413387eb0c720ad21d4d13d08450c9606c88b30186035c19e8049064a1bb483a8ce113a6195485088ff04b90c9630c80d9006a22cc567893b15c22a4c06180c501ae0344023833d0092048c21d846505ba35ec1f48305064a255425d83a919ce341468986ed12f22c440b7907519c224543e689d30ffa21cc39d86550b12428432d8623116b22dc35d868b1119196e01a893b0b92196c4d7906b14e241e441789fb210d196e64388851af230bc58186830386154c83b8b87119631321d4c16f0186036406b88b3067a00d44aa84bb0752242448a8049018a034456785c91c42048c49d843b162a101c19a84e1080a2374308860915c22a4c16e86ed20ea1f344e9873b0cb60ad400d823104160e7c27f8bb91c75196e0e081c309ca2bbc6418b03135a30545db862f073e41e471f882f0e110ea606c88b3159e00d449d843b0752186606c803511662b3c49d85c9024610ec06b80c3067a01242328cc1162a10141c483e90c22030c06c80d711660cf402480c501a2011c30c464b9982388446e8cb71c3644f48a38639056a192c00d84f30415192e6608e21196e386c15a82bd04ce20d46834619959e17246608e21024600d449d843b162a101c19a84e1080a0e2465c8a8d196e2b845498465067a0b7412e83e912aa182437684bb11ce386c5b2868b0f9a274c35d873b0c46154c0e081c309ca298c4d690788aa70ad415e823304623b3c75d8a5c89c3119416e83030a3a1e5c1c3822b04520c8c43681c10ffa3bb483a433d90062b6c2c88f6f0aa5012606c8035089a011c45980d101ae031416e80c304e22aa40248acf0c32235c0388507067a138409186ed0c9625e448a8efb06e642a45d48bb10b7a170c73a8af108060e7c5db8c830912070c329c18f0415192e4248aa90a0e2c244ba89370c960dd41b9905303d20c3c19c83f307f6261c35f80071ad6378c6678bdf0ca62d8c5b08e1b17d639f451f87a5056a071c22b46538a0e0f8c5f189c31402277c5468bec8c97141c5d58bb1175e386c5788ce307c6012c4c38d93147e1d9c3e68874809722146bc8b03184e192c02544e18bb6114c56786ed109225b471b8c8b0ca61384462835e8ca7212422985db12da322c5678dc11ffa35141d2849911690cf62838071159e330465c88dd04022a34376837310920cd432984530bb625b46e08ffd1c6e351424c89ad1432277c3cf898713160cf2329c2dd0a0e01c466088dd07c62d24376820106e6194c1ba8cb71c3632fc58481230096)) (q (ReplayFast.packedGroup 6 0x23121cbc18d0b8e000c00083970a0e25e4109837511de1dcc67e45c7897e1324105439786962e846288bef072e1dcc8948bd88b6723bc264874d116227046678bb518a224641cf45898a76000c000893b08763a046288c8716e638ec5d08bb7048a0d2c1cf80d10ae63fea228c4cb0992196a1beca771c5a32d21a0c3eb06620df212dc5510176096a14cc1bd0e221e3422841e98416084c3b9863882e7011c2cd80c3101e05cc0f4834114a216241f58551053234ec6a04589901e166c1a08a51114e42741ce44b5939e2a421a0c80f0b36155414b41e9808e203c061834103d2096c05e86bc88a30784114439d896a26a20f4c047101e030c0f44341808e203c2cd80c3052d0c864449192854b1f1c12d41e98f8e1af20b9c047101e030c3768dfe808f057406c80471166035c06188e31b32236437680350d161aec31b8671193e259447f847f222905ae5778b1f00ed057606180d9018a035c06888b3008e05ac0ae8c071cea30246ac8797006a113c16e81e91a0a1bb40b983211ad60a94273850309da13e4040907522ba1afc3e689d304ee077c896432594d60972190c0d9006a011c22780c3018a035c06888b302d6057437681e91a0a339c6608c071cea30243cb8ab702e635ac15280810cb229ac64f825d20ea24ac4bc88e712c2200c4e989150e7635e453189af1312277a152cc83176e33843cb8035156e0a943e6880313a615c439d865514b2003c34686df0d761b7408a81510c6a24ac2db90b5080a39b4531839f131247020b9c0d9006a011c22780c3018a035c06888b302d605743768ce103d234146038e751cfa1e5c55b82dd0072047415287cd1006274c2b8873b0caa2964007868d0dbe1aec36e81510c6a24ac2db8407068642d40228e6d02e60ad41188a00854b367c71c8c9e82bb00d455b844f05ba01246f1803902ba181430185590ae216ec4018ac11da21af446b8a4e82bb00d422782dd0a060c0c15283251bb205dc2d485b708a20c944e6825d12c6126470c83e702ba0c8434985a1142a241a192c8031da21af431b800f0d2609720f4c035156e113c16e835d0dda07a42818303054b327c12e896116ca05dc40141e98c0a180c2b885bb10062b04851416b81b200d40238ab7089e034406282dd0a0a05ac66088dd06ba01243028de304d601940e7c1c3041505ae0b780470a0a030c06c88b3006a2adc22782dd02d60d7437686050ae20c620b5c0470a0a030c06c80c501ae03444598035156e113c16e8d050dda05ac1528975063215c458481cf0c0a205c4248c070b76451c73e86390579073e50e8505006a2adc2b88b0915ce18146058e0f0d3e073c0f488770ece21843cf8ede83d324ac3e689d311d228fc32a8987214231440f48cb11299073e4958035115a24dc1b981cf011e327a152c0c301b2031406888b3008e05ac3768ce70a0a00d455b844f05ba0e741928ce1143a0c642b886051812301c6ac8e7d0aa61f344e988730caa0a942d68231056a09dc0e081f71ec90a9606180d9018a035c06888b3008e154c4e986550f9a0b742828035156e113c18c85710c0a302c70783e30d3e301c73a8c091ab2338450e8ae71612220c1528a0112da42841b9834111620cfc76c82331d9d0a9645980d90186011c2a989d30caa1f3418c857119c200d422780d1018a0b742db85b312da0a94850820b06e6006c1a08ed88aa73384211ce1f10c221da1cec03512f2245418c43258a0a00d455b83251af23a046b580490386301c6058e7d1c1e082c00d818f056a0d262d685b31c750c9601a8ab7018625e4484831999c2200c84f877d10ed0abe5218ed4809346f46d791ba808f22cc06c80d701860cf40248325008e09c628e90ef08ca0c0c3cb83871cb208a4115832312aa0784436873513a63b42133c9d310e616220b4c7d90fd63132023c8b3116a2b3c13880d901ae030c19e804901a2031416e82af0e7626c441a876d038e274c0238d6b023a01941338b89057a0adc2e3801b0ca62d840b48bf884cf1cec4e98bfb02d3191c83a4047855e09c43b688b3116a2b3c41a89b101b200d406180d7067a2aa40238b89171a2a3468889e309fe13cc6008c2c808f0abc0e382710eda22cc45a8acf106a036401a80c301ae0cf455482dd008e099c13682b7057205a42e08c0109e6262c57e4047855e071c138876d116622d456788350e0e036401a80c301ae0cf4554804705ba0e7400d823109e6083c5b18af11c3633947369140855f22cc45a8acf01b200d406180d7067a09c455483250092011c06880c506320abc38287eb131206443b98349173a108c0e181c50aa639b451c8a3f13f624542798bdf06362cc466e91408aa71dcc0c882dd1a0a340c5c188dd17ee09dc11886bf0ca613cc251889b1455108e3b981910fd600d416e842300ca154c6828b8311ba251410745538ee6262401a8aa9147228fc4fd891509e628ac8b3820e88471dcc0c887eb155208345b18d5904ee08c42798b0886931dcc0c889890fd600d4554846505ba35ac01c811d00ca070c1068b6315e2386c67289cd12aa12ec9048552855f0c6445988b5159e034406282dd069220bc11982af1ad604740e182b6855f030c06c80d711660cf445a8acf069227e4119882f08460c6401a82711552011c06880c505ba0e740e181c5190630bc15782bb0b82) (ReplayFast.packedGroup 6 0x11c39d88e300e205d45a08b3f1ab239f473a865b080e3a1c77d822f1b4e37e2069c0d3008e0b7406886fb127610ec2e481230dda1be40868aa5044a1f344e988030e7615c40bb8c09180e30346ac8e1b1cea2d3c778827d04f239b420381750f0a08bc01f8a3f02d6245477d42258df61bb4112879907822b4c43a8a530f223e2a1e0c0d30df61bb437c810d070a089421d8177180e303473a8ac51926238c21d85c9024624ec2028389080e2a94068847f1d0e0cec4bc8b11122a1adc86283e5110a3bec31b83311b4e124c6d24385808e0b74068893b087617240918aa50ada3bf46048c07181a3cec73a8b4f080a101c0ba838f071a00fc0b5812b1df508962ac80d3008e0b7437d879901a224ec21d85c90246089455286011812301c37686f91ab2386c73e8e751e12196c20285a319260e147c588770f9a274c13e827924421cec3c2853b045e280448a8a3e870b18cc3fe86b6844b1bec37686f9021b0d9469140d38df6034c37d85c9021a2a5c2be87990876048c385879303520894061829b0526156411685470a223a446cd8e410382122c1c282e91bbd0e1657083850b1d08960d487930f3210ec09182250ab20f04570851f0b1e162c7488d9b070b3f5c23e838487831e641748601181a1be45a7887d0c6605d439c806313da08aa112c29b052a08b4057822509ce147c1748603180e303473e8b4f056a05d40e080630445043637d880715a63e32068c6fb01a20b8c16e810d15262a7454b82be86c31c2c64042bf900e3e32086c10d102e034417482dd05c6000437d893b0876048c4b586ed0df2481469190470b66210c57087110e2625e42e48cc1196a388458a8e2d080a101c53a8a7713f2132c4d88eb51aba0afa086c6fb01a20b8c3cb82dd10ee034e37c880481a31bec37686f901a22014069806300d625ac2be870b0352404464d40d381a20d8455286f9127610ec2e4812301a60f040ba8b3f169e3034300856f02190f062e4893b0df20d8455280d101a61bec40286ed01860f022bec6ed12d6411c7d688768783428c5738dfe821b157c2b58aa5000624ec2e48e7d1cea38b42028407021a180c6068ac507822dcc71d84c908a20ad425fc82f04890f060018bb916220e7a086c003000212fc6d28e3b19b22e8c5dc839f110623d41a58a7514e2140c41a89c081a710ec091810d02ea034c0b9410d967e2d3c7708e75181a32fc20284070c06180425f84950a5e2abc5ff857d078225e2068c361154a000c49d843b0b92048c068810d02ea2cfc5a78ee11cea303465f8405080e180c30090eb12f212fc24a855d11de3a6a1cbcbb9073d043637d86f9072e200c0688361154a1bb40018011127610ec091806300da01ac00a896b11c6097446d88e70d162d9464f86b710163dc447d86331ade02b4086800f00aa18642ac921714a118662e486011812301c6ac8e7d1cea38b4139865b080a08b429d839f0f962ee43888cf30eca281c4d68a708b133dc4840439781a20d845528003127610ec2e481230ae205dc6048c07181a356473a8e2d169e2b14778840502ea0054139827d0a761fac4bc8b11123a28941cf8a75176e20d45f843618df624ec21d81230b122a4c56d8ae10c9603441b0891512f233045a481750032005c84243618df60e5c4b5864b01a216245708adb0df21bb449d843b0b92048c323817500c601b428e822903820d8443b8893102e18621b0c06300da14741158229002a034456d8a93002210ec4e987dd03be07844688360912721dc45a8f8a8fbb1f343fe886d070e119448e857912f2230c13e4647872e192c37d858915b62a4c0018001127610ec2e48123167e3b8473e8e751c5a32fc202840712f22c4448e84e1190e22145db839f090e121471f88350fb9138619a86fb12d61be4376893b0b920cec45884e10a3a0c0c53b85b51e8e32a21cbc64b01a21bec2c48ae115b62a4c49d843b0b92048c035861d031a05d459f8b431dc239f473a8e2d1c1e1a7c5468cbf0cb610142038647072e171c4588a710a7a3b3a325c6fb0b122b6c54986f90dda24ec21d85c9024616cc459864b1126101a45ac7130f123a3c1c048b38b6620bc4fc8a75114f343c341cac512f1192e37d86ed0df2162456d85b315c22a4c000864b0d05224e73a8693996a25e2341c6fb0df22014376893b08761724091896b208e21dc40b884308a21c443898979198232d47108e2d057a3ca475a464b8df61bb437c858915b616cc4028a93127610ec091806b12f233045a481750186154a2d9c805123a042c2a945898dda1bec7d986ed0df61be481e806b002224ec21d85c9024603440c68175167e2d0c7708e7d1cea38b47078cbf080a101c2e3865b0c9616cc54b8589122a25e22d9c7951006422440b883d10860af471f87110e261e443198739036e124c0e38be08b1301ac0c68123087603440ba8b431c1e24ec2e48b3f1cea101c2e384051dc232fc7168e7d16823cec6ac86f90df6162440b90890f9a200c471827504fa2c4419d853b0aee35d22c4c1230b92196c49d843b080e101400182bd057638fc53a8a7711ea22c42d985888c972a3434f8e0f031a24ec2e48a9d0c3a191c325465b846620bc15d464b953a06342e3893b072e22c453b8a71102e27d429e8ecf100621d45248767130a2772323c97911262254579461d9362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c7938e7d1c1e196c0f482b4873313cc6bc891912f233045a488dd1c420e640ba439d840a03ac1c7838b0246172449d80d3021a034421d8d6b09e61144376839c88a32c0c6b58a9d0c3a46446bc89b308a2246441789790e1232e43b98d42873b33d410280eb071e0e2c37c80d3153a1bec49d843b024621fc45885df073a018c27f8d131a1e2d245628175078625e227fc5c909fd177e48e83450a7b25e45628ce2873b13cc67a8a9d127617241ce8e2d09ff41ac538882f140d0e764018c0719b63d344f18adb0ece327c7b88874840b03ac37c80d3153a1bec49d843b0b92048c2038e75196a301c7a68979123a064e56d88a481d7048c2e4893b01a62a7430e810d07121be4068843b03260814075806500e235ac5818c29073a2f3c73a8b15151a32d4376864d09fe2a744bc8b11122a45ec6bc44ff9ad624ec54e84fe873b043406880eb00ca35ac5dd820500e21be40c981230b9224ec0698a9d0876101c376839d196a32e47168a8d0a7a464424389b3073e23d4538453d90fe220c45883450a7a29c21cec93b0b92101c1c48a9d12f22c4448a839d140235e466d853d116238b453844ff92f20e7623285c912762a7430e8909122a3df44eb8d790ee6262445889dc81d7081408686f901a21bec49d843b0b92048c1ce8bd3080e1bb4075439d9dc22e340ba80c3008e20142c788c9052e070c1ce40eb8df61be410281930246172449d80d3153a187408680d1087613fc59f8b6102ea030c023880501d6163c4648b37053622cc0228bf103161dcc10644ff840a064c09185c91276034c54e861d021a1be406886fb087639f427f817516822d0c7708d591c1e189465f85de8c4b08b429d8625100a042c2c782968c4b172432d8625068607a628881e90ca613cc317c773189918966b58db909e607a22efca9d0c3a0ad415d81c3105e2c0c38485df0fd618922efca9d0b6625e227fc0c3008e20142c788c9052e01141cec22d056908160c980d30df21bec376820487330ad400d820a840b2b9c1024395900a042c83a4205943a33bc41e88608327048c2e4893b01a62a7430e810d0df2034437d843b100605cc0c985051e9a301c6058c0d1cfa39d47078b4f158a101c0ba86ed00c601940389075193e35ac0858f71195a196c43b8db90ece083c264919110fe220c49489788327034c37c81730df6200c08683890b222b6c19e8a4f1952042c4fa8039040a018c376847d0325081609185c91276034c54e861d01a210ec0ba8b3f168639f473a8e2d1c1e196c2038a711b7222c426581e90a0e46420c9c80306362b6c2c8806300e213fc64f84650f1247841ce83e4821b1be40698a9d01a21bec49d843b0b92048c1c68399014e02840c98407179e2f4c73a8a8d1dc22e3465a8c0702ea1bb415a82bb00c620bc23e8979021a3d340fd81f913ca45044c284e083271bec37c838d087602840918193167e1bb40ba806308fa336c6038cb516f20e5405383990712034c54e80d1127617244bc8c9f021a18747a6807108ca3df410288030b222b6c27f91e107ca294c3c4839c89ff018c64f867521a218d434588fb1879081648a834502d209d413c8205040e28bc4f2434589e635e41a288b117be262c4ef410d814205d403186ed000a026c4b58a59193629ac192800f1f1618646b78b2700aa043487185b318ed11f632c8ca91809064e0508395014e0e641c6800501360e2437c80d3153a034437d893b087617240918e7d1c5a0ad415d86ed1e521324417847d0bbe2fbc4c8819318a2223c27f81d316b62d745d1834b09fa0c3c31790850c461a3a317c7130142029c4018d23021a30246058d59151a279438d871504ea15f227fc4930e26223c4d4899109fe1dcc4f28ce719c60d745628f4d12f22454270c80306372b6c470419381a2001409185c9014e39f415a84c90df6034c37c838901360e341cc8395014238b437682bb105e11f42ef893b153a3ca45f78c4f172e305c21d887f067622c418d8a71140e064c0e98b5b16ba2c9430c8b4f1dc2303465f810d12f213842d9461980ee05d20c9c99109fe1dcc0c98ecf0c5e33741bb8a29166111f6264893b153a3ca421d8b571742074c23e817500c601c40fd81f303f20d2c45488b114e2278c64f89f519ba339c67183ef1ab20d7456288890d163d344bc84651efa09cc5138adb187911f654e893b08762d0c5a78ee10d3e2a346068cbf1e9a11f41a580710a0e0dd44bc8895190e35e44428cab189a36944948773235911f619d88b1011e3b3c5388c9f10062b6c4fa907f23c24582086c6010c0646f4297849517bd034e37c80d30c32070c49d8123087617240868cc1162a10141ae8b4905c6034437d8647008e028446483bf0dda11f43ca8a970c022b8467746199276048c21d85c9021a330458a8407080a388446e8b4901a60b8c37d82b5057a14ec0538817105e1be430c864782ea01c4471461985c6011c0b7801b048a20142e3820b16e2422427b848888fb1bb437c847c821b1be408645118322063c5f0410d8df60434376847d90062b4c1e0c79510ea3e2c3198d99044b1a2c35b410d81a60b8c37d893b0876048c54b86ed0df225e45888915123a04346ff80c30216238c6cc80710d1605d435b8b4f0c6630347c581772111043606982e301a21bec49d843b0b92048c3e6880513a6) (q (ReplayFast.packedGroup 6 0x8fc2418573039a361c5c286a70af5073604081cd1b0d08fe040823f1b0d0a763f6827c847f03cc16e81230b920aec1178e3f057a196c4a38941008e020401a81cd00e23f240e381c3038a36e47bf8b431766369457986271109073609185c9010203cc16e810d128207340afc03515ae057c57141cd928e250449586ed010203cc0868047006a07340e8c4791afd07363cb8d230af2249c43d8b8507ae3e2c0e681d10e2633f20fcc46d0b2235fc47f88fb047d05ce2b983d682df361c7048d3d161e2544571846d1afd05ae5d983ce821b020432240f3810200d437b80f2820b041401a40f38dda03ca082c2230cea069446a864081e7020401a85c90246034c17484371f662a4c56e8ad7021a2c3c2818c09180e302c6068f3b1c3639f473a869f151a2d3c6308d3d11aa2604473815f01e605d41b9837520a6030c35586a906760c148e390e481e7018c038904701e604144e48c7103520a3c1cc410587d239e412d83ad052203440d2842081e739a407981050cb22dec0e08055057a205c746415f886e036c493856f0b0e0f541eb806700da0e34185815f1e6d04360408d8681d7196432a826681a72b8c7d940818df6001417182dd0dda1be4402857d0c663b4479380810cb20e72068c229045606a40d2871103be003a03bc51d239608a411581df20cd01264d8883514ed0016376843b0b92048c49d80eb080a39d46038cb517a63b8437c80d3153a034437d810d000a25e448a817302ea018c23e816b1006018c64f8d9f195200e40858f7120fe1adc336887515b63d340248b2500ed001637d86f90dda10ec2e48123127603ac2028bd31dc20da408686ed0df2034c37d806308fa00140b5cd2d14d5001637c86fb0dda018c21d85c9024624ec07584051cea034c54e8c9f17a605bc086847d180e2e345e68d5901a20e5432d800503f241fc654803902d62c0c30e8f4d14561c246dc84650e261dcc7c5829f00ae0a748f0832506363c144d443258fd60dda14ec7cd06ee200a0fcc39500c6327c23e8d9f0f9a1ff43f889d31006218439d8dd90cea0c94232829d114218dc47f8341037e41ec4aa827d1c4a01946dc4005800a10ec2e48123127603ac2028e75196a034c54e89790dda2f4c5c68ee1179e2a345e686f901a2196c1178b1705760ad447688350d0230bc5918c8717e218644d7877303f2278a086c6ed087624ec2e4812301d610145e98ee10df21bec086806306d305d40618047100a154a086c43b1276034c54e85c9024603ac2028e75196a1bec37c8c0706d204341cb439d900a1e5c64d83999f1621da1cbc80502ba0e147a68c9b0af90e1656d8fb282bb24744bc410d88761724091893b01d610145e68f3b0df2034c37d815d021a200c48e857907a904360698a9d08761724091893b01d6101473a815d06d232d41a386fb0df22f446878bd31dc204347e48c9f20ea3dc483f90bf18a60a7a1b4c43b1276034c54e85c9024603ac2028e75196a0d1c37d86f917a2343c6038bd31dc219544e983691e9a0e140ae8fc9193e162483a43858caa274c32c8f271f662b6c44988610cc222721b4c6fb0df219544e98659087624ec0698a9d0b92048c07584051cea32d41a38bd11a1e1e5c0868266868f24644bc4267a08e08168339182821b1bec3cb80d3127617241c28c770dda224a075c2050a5e14ec1c584850a5a03ac08686f901a62a7406886fb127610ec2e481230f2e099c1a38b79196a301c59f86ed12f2180463b8b0d0b66057413981750316018c11543478b9239f473a82bb106a454a133c7970876048c1818267068e2cfc5a78e7d181a0ad430081c10a3a08a21a3c43b024605d402386ed100a15f423e8c9a84cf05ac01f803d0c850816075810d0df2034c54e80d10df624ec21d85c9024608142038bd31cea1bb44b58ee1171a32d4603897911de0d1c1ce830302d6327c01c803d07320af41cb881718ee40f443b891d0ffa099c6548412868f23bc5878c77123a16cc1cf815d176e05d40338c82840b03ac08686f901a62a7406886fb127610ec2e48123040a239c47788f512f232dc6608cb51972386c7108b1506ba38b45468a7114ea132c4d8882f04ba0ce48a98b0f160631dc38491ad1d761c5451a420581d6043437c80d3153a034437d893b08761724102803f1ad62eec1cf803f1606307c6b5816b066e3bec1b48bdf1232263c4bc9083197218b4546871713c9081621d812303d20d1c273839d19822d240ba804712d608121e1c1a904550e7621d81230dda25e44b58303193e0f0c0ba8b3f169e39d46068399072e31dc48e891514010e5e875839700910e664028f7110ed0d1e21d8123068e3304376897907320e740ba83c38186011c4029074873b2cfc5a78e75181a2804301891d18ed0e6648c891502e62bfc69143478876048c5a4835d02ea180c023896b0a3a08164028303045606a42be41e986720cdc77d8d6b1bc638ec5dd84fd068e0e7a075c10d01a62a74068893b087603ac1c7820503d201c42838efb068f47bc48c869f197225e20f4c20501d60e3c1c5810d01a62a7449d843b0b92048c1ce8065008a0d1c1cc881103d233045a48e2102ea0ad415e8047097d07a6102839d0686011421d80d3153a24ec032803901d60e2c09185c90c3a043437c80d10df61bb44bc891d0786200c0ba9075167e) (ReplayFast.packedGroup 6 0x292c1208e45138a37b43c189f28bcf194c55e80350dde366469588550bcd194e55e8803092e3662328c5bd17cd192e22082f30c5a0c2406e818d0c962dfc5b38273041a08c40e391ae8c9711045e28baf02560f5c1e78371121a0e2c803462d860e18b2323c33709de32ec6c14643871a032c1178b1d16fe09d2316c4fb2176449a1fec33706720ff41f983fb21623dfc5c68bc68c4b23745e482011b060dc419c805f2161186650785d11511179e7228497941629220b7c49702dd177e2c484ff0f1a1c441158229035a076479982510921162627f824d0785161e239861e8af722dc1f745539b760fd416881a520d10f0e3c683c30e2114be56d8e0c89ff076c3c08228897f0e5c14a44b5845608a40d591a888f3069c0d485e508cb214479643f98f461ec413a425787f2095c2ab44598bb610ee54485db1ffa3b2c05b8903076910666c783d6882f045475e43f98e1e213c25a43e1910a26cc6d2427187422ef44424127824e0204138831b959e1bb44b582eb909221ea138c6fb0075049e093851d1f9e0ba437d851d024e3f3c17483030df20ccc22c851d21de09c41c383e122e90ba601d8ae2824f049c171c03b0635049e22c851d00ee0b8c5e38b810df6049c30b861f0ab22b6c18182e912d608ac114818b0dda1be419985a504fa123c3e683990e16403c64d42e9891612bc78041278a3a116437d82eb05c63cec65b84470bb6174c7bb8a9d05d2346456d891d060625e437686f912d624ac8a18229035e3e2c09342e98a3a11647bb85d3095e12b4174830306a246d2175cae10f32188430f84b1095e3dda171c44708b2147417186170c3e156437d8adb123a0f5c18282e91ce20d4418191b50dda1be44b588db045225940f7870b0eba049a174c51d06060e1a171c45905c6247417442e388b20b8c174c80920310b8e22382e30af20f5c1828f770ba6116428e86fb0f2e0c0c114822b070e06ac12e83510832105c0f7875d0dda0d4a171c3031eee25ac62542dd822a049414f407785d201dc17582e305ba0e563cb83f885330e54567822b034e06a40d282991c663e9a1fccacf205221f203bc2eb05ba01dc3768fb286671e5c28e822b034a236c19943ad800e35ac6108d790ca2261c4d8873f13b901de17582e305ba0ba41d6808115c21bb403b433388b214746258f7707f22acc199911e80ef1e5c03b839d81d60e7203bc797208e0c6c21d807708a2099c0ab8659211e25cc7bc44519086195484789731a6d10ee3cb800b001a099c3858655082719d44508640875b0ba416e82eb082620141d680810df20c6e571831a875b0bac1d682e30f2e0ba4567884510f5104e17582e3075a1c2c16e857c87f3163c2298616875b0b8c71e82eb05d20b741fc83ad0dda1be406943ad872e18cc1d643f985d60b74171857d072f1fd41cb43ad8f2e03d486c88770d720fe434643978f261c421cac7f51ee50dde717871086373ba42308d7e861f121c19b88f2847f13ec1878374839b15642c98927170905be189849f1759056e27b85670bf5046e5508f4c821b0e7c079cd6b1775020604080f30866361a079c08101e6043402382dd006a1724091811b1c12056c5498ad715c61fb40bb85711812301c6068d591c3639d45a7827d04f20e9c0ba8015046208bc6c38d3d00ce239c0afcc831df62edc479415b810203cc08686ed0236382402382dd006a172409184691c9234f446a846d12fa239c5508e3502de30246038c0b181a356470d8e7d1cea2a345a7865b02ea018c0cf80671a5a056c389815f10ea205c15e91030e8634220afc7130e1a1c2c71a8aa11a7a239c01a87cd0ffe374c7ea83a704fa09e4750822f241e277a0adcf8b10ea057c004800b02b643020afc64106a619d436786590caa056c38883ad0f76241a08dc0811c121bb4079810d008e0b7404080350b92048c08d8bcd17a639d46ac8f3b1c363b846038175064a361c7e4806d00ce348c3f68a950af2249c744913d04fa44fc6f2411b8dda03cc086804705ba02042e48123039a10142038e85071a361c74383391766046c5508a951a463f2403885072385046e37680811a7a254409181cd1d0a1724202838d1b0e3a1c203833917660cec1c780f3021a011c16e803502be046c11f85790ae6348c02f8da51f9201c40c688851682189c010423f880e0cec3768b850d4e24944938f371a4601b47e6411b824617240e684070102361c19d86ed01e6043402382dd006a2efc5e38f3b178a39f47168ee11812340402481751f9201b408d915282bf15b4300918702bd073604080f3021a011c16e85c9024624ac4a0823f0cb6073440b883514ae299c18d856d0c02302479d815f1b0d07463f689271475057e0af81d08637048c5718d8706360da63cb887a86373f24038850716861a7c54687d10c5e278a11fc08101e6011c16e812317162d3c0ba8d8700e20204079810d0b920b7473e8c07064a361c5c58b4f170e386c6ac8b89128e1bb401a81231a460c6c3f68a95038226947a941cd8dda03cc08682dd0102172409182bd038207345e38f3b1dc22e04604823f06360c9655085e686371e5c16e804702ea018c01a8d231b0e1fb42bc8ee48237120c2b9811b1a461fb454a8f52847f0204079804705ba048c7e48d86839b03cc16e81230b920aec11782bd0cb6251c0408047006a))) (q (q (ReplayFast.packedGroup 6 0x2ec2258c5c9006a2a8c179842f007214fc5bc8b7d16fe356473a8e2d0d3e2b1463d8a7512f221ac25887df066a3aac299453f8b9200d455182f3085e00e4812864b0a6614fc349464b85e6409401a842f007207040e3806108ae0cd46188681015618e48f1854980de192a29fc2f3204a17242998b6118f221ac29f8d131c420ae4131820d041e01bc27d86be8a7f17242998ba914ea29dc2718cf1140e14fc13982b9031a2e2c5e884b11b4e3bea299ce7d1c5a0ae453a8a770462281c67884e397e226e464344b18802101c1c580a5077a281c1b88cf100de320a0cac4b109c6065470f43eb806a10bc551856d21d62bac2998c09241a45820cac4e307d61a2485e8659053e213c3868851212e14c408184b1012600d42a48441032a423c33686b68a93138c1f58689217a196414f884f0f821c3442888170a6224ac84b8101020603c406184b111c6236c12e896511ce14cc2388cfa8a67172401a8aa305c215b48758aeb1812301c8b08d591c3638b43f2904f08b9138e25883eb012600d465285330c6a18cc388865509c642f407881030d6232cc0ef91e51c5e3dc44b290b500c210bc0ca908f06f233ea299c4b1012619d432c90bd1da112c604984b1194a138c85e86b50cb219d2271c3eb1d8512ce35d86cd0ce90dde31986af06ed12c61f586890fe21fe43db87bd0dc60a7c32c90bd0d7618dc31a800f12ca12c406043eba14a03f431b84b314b20fac65244b3a14a18dc07e86cf0d750cbe6bc8e81189a335419744b18d7618d401a8ca3053e42d447f88c107dd0fae34486ba8683205c41390b51ac509a637790a4832b0654377826902961bd46cc8c931b861b843718655231e2d92134c6ef032a1bd46cc90bd1b86430a0f7c4670311065647186ef0dea1e6c04981950cfa29640f7834100ba16ec55d82ed07d6301c73e826887d747443018dad0aba12c2134c05d09663664473819504d20d045af8093127620a42dd8abb05da38b453b8a7509c60fac243853f1c7e0ae409781d289c71ecc32d82b9025e13340e943eb927620a42dd8abb1c5a29d453b8e75177a281c6788c6d17e21254200839f21d629341f5449586760cdc4e043eb8fbe24ec41485bb15760bb423d90eb0ada303c729886b0e3609f406180dd03062c0c08a8cde832b09a41a080930f361bd4377893b105201742dd8abb05da0fac6048c07181a39f473a8e2d158a29dc53a8f3f13ee27e424a84b302ba0652259c22f0a9106562b88bbd073e1014200812f06760cdc58190b31b4a0654186899709ea2cc224ac9ff03dd09a61a084bd127620a402e85bb15760bb4383826907d6301c6078e7d1c5a394c53b8f3f0e9a1d0415e82b910d604a43f2824487d74744301855f0ad612c2134c73b06821bd4377805d0b762aec17682691a260d748e8860309ea13a46d2909f0aba0402134c707127620a402e85bb15760bb453b8a750e9a26f43a089b904d214cc29f89a684d30d0425e893b105201742dd8abb05da369427a86031812301c6068c0f1cfa2b1472982bd057221ac0978129160609140ca830d04d22cc41f58a0719e2321c448897887d7239c6cc43418dea24ec414805d0b762aec1768cf718ca31bc66c8341198232d465f8e21162a0d747168e530c02180c53b8a75092a13a42998e3b17720fac25989c10e061d343a082b910d628a413487ee896714cc441833b140e101c200856f02520e7a1f5c7070e0a1e943bd886a86831bbc37a8cd90126324c3cd893b105201742dd8abb05da25e4271867d14b2366446c90a51ade1b8447f876311ce221448c88950206427c39d8765138229dc689835d0c02180c2ac84e706820fac2598d728ecb13a419b860310d20dba3b1ccaf10fe220c494874388f6061a360c7b304f119f632c8655217a427a271c0930dea1bbc649891d02061aec31b80a2896313a46d241ef8202028a02ec4b100ba184c28f81ef171e11dc570879b0126366c37790a503022844080865909b319d446c864083df12c422f847700ba2b2449d85c908d62b5448e8ae110522a4c213851f0af21f943cd809309ba08a40c581c105c2024c4bc8cb719823564710827d057a030c08a818080bb01740f744b789b20d6a0f7c4b108ee07bc78483658dd6348a0f7c4b108ee147c37786f50f36024c26e8c9303de27cc4d087371016296433e80a283df147c3cd809304521d8c271904303de186c64a86c11509017625884770a3e12dc3cd809309ba08a43a1876309c607bc004805d00aa0d9437a8181193619f60df810086cb147c3cd8093045213743a1876309c607bc02a800d001212c4235867d06ca044c0c0474393e61cdc74a46c1919e1b02342c8f7071a1a1233ec799072e21f225bc51f096e186c25784dd8a3e1e6c049822a896f024c28f84b70f3208a411581af1f0d12de258845f091612342fb84770a3e1e6c114822b035e12dc4f989c5150a07bc388805d00aa1bbc29844b18a3e137433e90370c4212bc3cd84b08e7f1e6c115471792aa188226ec4dd0cfb2b84174851f0f36024c377867d212913763cd90371eee147c31085431c6617dc26e8fd7096227cc44f873713563e547c2468f8352069c8e28f2c8cc30cdc19d90fc8ca726746268cc88bcf1a1c61990cc892f36cc6f2419984fa09e41238e4d16e206645f842419b32179c55e8a0b092e) (ReplayFast.packedGroup 6 0x338417f8abb0c0a3034562897912762154427909f0e22326431982f70d763b4464986cb174e19d2340c30b07a118ae62681c70c5518961e8905512f109b61fe826d12f232dc6608f3b040218941e8836f00d20cdc02f43fd81ba40c2136c3fd06de2eac5d88f3b15e244fc1eb863904da083a20cc30901ba10648bc464b81560bdc33590588c57017c35f8d6b0252032c303460f84c2083a2f1c23320ad14ce32a86dc89cb274c7ff86550ce912ce2d485c9158638da1f7c93b1262270c6678bef131a31421f5c4350a0e083c5b38b611c1e2bc45628e7d181633944bc82b521f6279449d85a90b7a170c71b8ebb158507ee40e87d3046621ac0fd8c850b92388432d43c7845e1afc31c83bf831e083a0fdc7d310d631ec64287b51c4227d437882ba815702ac85286d501fa057631b86ba815707ec45088d9096602ac0ae86bb0d1a0bdc0c041b9892612e40c581b900220ef44358c7b190a31fc6ac88dd158a083c4bc81c503861afc32543bd85b20acc325827712f2158465b8cc1040209d41df83c718d20de6802836e85672de45be8e751c1e0acc10742d985560ab415383eb1e6d05760ca90bd0d6601f48678675174e274a055c19503f6236c46c85070966227c4508889111e22dc49580350d6e367c34480b30da2040c08082f7088219d43b3886105e62ad405582d912da0de42b68d4d15d630341808ac502b90de622f818685b300d455a810105e6040c22090bd0186141c49583ef0ca20b641ad80610382079438887130c1e178c1bc83bd1a9a14fc6e287e5123a08b44bc88c304f10ef655a82f31812302c6068d591c1e2a34562820f13ca278c4bc818f0e8e247443192250ca50de60818101006a0bcc85e80c30a0e13941bc8651156a030c29983bd1a9a14fc3f2886b1ab609e21dec4411816303434f8ac506de0ef44bc460f84b2061c16a847b0bb90b6624781e30bd20b62299c6510882030c30783d5123a1d0c29f44e58ca22ad422080390a0e0cd419b833b00c207040f281e30e221c4c272818f031a017c299862a8ca315642b685791586294a315cab505e61104283860f07aa0f3c48e890d06ce3a041088cc715e2267467289e48c1f2f1c79d8b81181209e46a687e50a7f2b0c29ed04314a514ce179826104c621ac63d8c851e76237410083cf06ce3d52272cab505e6083c5b18b6715e235645628ce512f2279448e890d1d02331c4ce84930ae647141398379845a3712055c1fb11421adc6cf80b305ee061c01a81fb11b2228435b86890966367c05982f70cea218455a88db0206110485e80390202030c33b889f1112223c4958195015611ec886896d0a662bac89840ab806a218455a82f30ece110401c8507116e24ac22f83ef06f21c44389853d0a662b0c5248a5313ea156482181fd097613940e380ab067614fc1078b6316ce356479d8baf04e62e141178231121a07d40378efa8a7f063c0c686bf00be14fc0948607856e2c745c5453f80be3bec6b5890d17be319c32840ab806a110405580210a7e063c0c68e3b0d7e017c2de8be717a2100229fc20f16c62d9c6ac8baf04e60dbc1188bb2804300d42208c1b1bc618ac037818d0041139601a84410a0e313422b88f918360cec31584e48a7b00d455a84410a0e208c40e8c4d08ae335c60d862b09ca0cdc19d8d791386243429e89e289cb02ac6dc8de300de0086184802117560dca1bcc8b707de0bcc3b384410072141c495873b0eae018419a835b015612ec1bc881d1b7212c4272886304e913965bc8b7d1cea383c34f8f55041e01bc159c2b105663cda258c2ab055a0a9c20383eb841e2bc45e94379956a0bcc22085070a662b0c5248a5313ea15640fe8db9041240941398c4d08ae08c45ef8de300de18b2104cb7d1ab21a7c5468c7b218d07f611987d3211619c20fdc8b7032a00d4446868b09660a7c0fe80c3217a040c080803900fa0de40c3847111ca1a0435b853f0c6621447b882f3006a42d455188b708e223944b2842f111a1a2c14f881711f6239c49585c90a662b542588a4f1492217438382330fa6156482186070c1e279c3ae902f09ca04a419a83eb041207ea340c7b70d6a1e0c33a467184661f4c13c43eb954608cc3e986811ea10de64b281fd020642f403e8101018622dc446868b096623ec47390b51256061c14f8035085e2a940ca82f10ada3cf46068ac512f2247490a8919180e38b42dc807d102e11ec47183791d6201846bc875d188639141f586fc83fb22dc446868b0d7618dc33880a283f7172455186af05720aec094868110d607f40fd837317561a7c6ac8cb90d251abe5c38b8b1ab22b14349c64b12f1082610481f7040e063415c91ef175e2e2a340cc7b190a31fc63c8d591c422b1471682b912f229d40e281c30c9619b60c68cc48c9709dc1e68274896719ac32c86630cce42f4259453f8f3e1c3445b888d11f61a2c85a89651256065435e86b70186040c08086710cc6425c14f881710a212c447183eb08e2061a258c035125622dc446868b0d7a030c0818101217a00e44b2842f216a2a8c14f88170a661adc31188fb11ce23943a184b08a670bcc3f2891d12f232dc65f8d591ca644e43b5886a896300d4551842f00722b545278a490ab2410c4c284bb210612c43b8876b189a115c6bc8c3106761a040558db91bc601bc18483711616)) (q (ReplayFast.packedGroup 6 0x2ad401c88170ca209b43e987e505e611043ba90cb189a332466b820913c633746738d5911ba3884100835d1eaa35340378ac30a7e2c0c524848f097608bc53f8273031e07cc6d282b90b7a09ba104d0cb0fca1944179803908821dd455a8507135a08246a589e519ce23741008b1506ba3d546a6806f158614fc58186190976270c6d288ab1b4e09be22f835508b1082617987750a0e120c0c7862d138601bc4588b03041208bc139426d85e61dd44358c7b18fa3564546867104fa09e44f183c7045e26dc6dc426583d6228435b8689222e42940558d3b217a1964372864b0cea1d443888713102e065408082f3007219dc46d8035088223643ba8ab50a0e223c42e826510d6321463f8c7d11ba0d745628a8d13ca278c68e89b3135e09b4349897914b624b453486fd0c0615e40a6426d923a24347408b5b198e07541df899c84cb07ac88b90a5015634ec85e86590dca228435b86890c9619d43a8885d0e221c4c40b80390202065446c8775006a2ad446d8507113e222444787e50fa60c04575814d030e24ec306861314a227d437390c90aaa115c4c18c250382193436a8525121a3a04750833b19423f6a0f5c0ab032a00d40f5855904da099407e90bd02060404852807d0cb215e42b9856d0ac2327c37085310dca2ad43ba82f30d621a2c35988170cea097444687510a0e22f438880610e5207043288a5110ba27d40a6893b21920de413790cb041e36945b085c5066e26cc5994379888221ac3498c85121a24641e4820106f1099613681eb015606541968149214a052c00880890c6e445c64f86bb0cee1a2434586d30d9e0974446862b0cea1e7484a873b006a10d428382e70eea2ad43e681150ab2099423585b721f6301c6058c0f1cea1a7c5468e5313ca278c435849b1e1a0a9c407855d0cc20dbc46683fe854f2bb47d142658e7600d421a82e70eea141c37888b911522ad43e690f504ca21ac63f8c7918fa2b1454689e509360a9c4078d171b26288c4c4869312f224c48cf8bfd065d0a9e2bc84b3215d099687a873b006a10d417387750a0e1bc445c88a9156a1f34786881d096215cc2b082a7079a099413580cb21560faa258d0f50e7622e401a84350a0e1f342ac880f1a2e3e8c2b1860d1cd627d450c85550522062c1a98ebb130e26241f7c1c5066e31341f590cd09610d4e4f28d8b14690a9e40e843505ce1dd428386f10af215cc2b08ac31c6e16a41a9819107de190c13a8d6b054e1afc10783370da10d4e22b8c4d1bc62f7c1c6822f038a2c745c582b4865b192c0c0426d815609b20f5c0ab03d609b66498c95217a1aec31b8663214a1b820f5c0ab0a921b3464f84270c8e065401a8ab50eea07ac12e84710d16141413690bd02f23d3a136c19505fe1a2c5b286bb1caa18dc40b90a506a507ae05585490d9a327c3238195006a23944548657117a078c0a4817905ce18ac19641e381560654283803512e61b3464f8ab5084e060429886e10dca030c85e80f1020219dc35886b3102e00e403082f30cea07043ae87110e261ca40f5885b03c60b2c136845f084a1814575838918120c0479d891d07a909b62838775156a109c23d893b04da1b544bc891d208629444fa90c9121a1bf61798e81110a115c3e98f5118f635643da9179046e2c0a36ac2f30eea330465c8cbf11ba2a34729820f13ca3474435818f1a9d09b609590b7068d07ae3ae87110e26070417988170a0e1dd455a842703d6217424784bb09b60ed4212847b04d91b360bd864a865b06543ba8035156a02ac2a488e50cae22e4454850712e6109c32380a3030218dc88b81150292052c35d86750f9a11ec33b86d3174e1cec196880f1a2e36343498989130e3e8c3068e6b13ea28ec6808d0319fe2b147298a8d12f221ac4f18931103a443a196c5070eea1bc40088ab503f61b3419684930da91bc60e18d568dab1dd455a85071ad62c0c6dc870907de09dc35f81c50b860cdc10790af0da32d9c2588baf129e4332196c32d037600da1f7c775156a141c5be8d591c1e2a3463d820f13ca278c43581c507de263415946cd871a08bc06590028c5718cc65e8ed08a93425407e90bd214a3b1a136c1fd170a40c45e18bc71e76383c5c08e53196e083c338886b12f2063c136862b061643320fec91d121a246456188851af229244fa81fd078e15243158b03031e04a41c6822f041e383c58d43c790d631ec6428d5911ba09e48bc83c68c4b10bc6048c0b181a3cec34f8ac50c49191e081864721291abe4078aed1f411a4e786893b10d638544bc4647820602ac0ca8035084e119c22a846b0a021a4c17f8abb0c8e18146058c0f151a394c35786cd19261b8433186ba8d9b192c0558195006a23943ba89e50cae22f437086e50d1a205c43587cd145a445c84f800f0eba0182357c19505fe14042138035157618146078e5318162a346038e751cfa04540a490a50b6e18dc88b904b0d761f343458c93111a1dd44f289751152278c4358891080a16c441488ef1bae270a349cc9f02f633b2323c103084e1154235819508ce140434980ab006a0bfc55d88fd0c0a1a2c6038c0b181a303c6cc888d1cfa383c5468ac51ca61dd44f288a90cae25e44f186e5126234d408a90a50b6e412c00891170f9a21ac40e83ef038a1d94323820f056a22640348721233d1a4e0558195006a) (ReplayFast.packedGroup 6 0x174134805708963c8414e8ac71b6206e443d8731107e205214ec57115620b7c2dd81771812301c6068d591cfa2b1429080c3053a040a290c1810312045422a82bd127620dc4bc891b004112c625887990452075c72b8d9911161e6411481d7045613fc6fe81810cbe07fc019867489df11bc0c444cf958e213443d44b3835e08aa258c269096607fc25884cf0f3612d2267c4b303fe133a258c4b103ae003c267c0ef030112ce259846f1d463fa2259c0fb096506ae0d58dba89671bbc6fe426984d2069439f426981fe060424d845508de03fc85282690dde42940ff8799045201540b280b5052e1276375880484d3126c2378455214a07fc1348799045208ac02a816501721bac8f8449b81fe062202bc49b093a03bc00780ff0a4236742338fe70b6a015402b859d1b7621b41c344b19b7608a42ce81be893b36740f7449b9b3a119c07d818888b327440c14409925624e44cf8ebc87f31c0468f87f30f150fbe7d48d8f0cf50fae37a802087bf01a409781c306722c1a1e6c441083204ac31843c98ae60f1e0c7827c877f170c27781c5099d05ce1838172877b369471d870907f219fc3af4379854a1ae21bbc2e50c050a9614d82930a8e0a921a6c2df069a3bca1aac931121225e21a9c6890fe21af21a6c74905750cb60a5845b030d0c064c3904f146e1e9450442d98386084215bcac1100621e2159c347225d0a9e344883d0dc509be238909084db11ac7f44265806a345c7684263923a15bc7238978841311ac0c242038a3e1e1a0fdc2330f4a09e20f5c14b08aa060a0cbc407080a0cec77d8e810142065a0f1c0cb037716dc21c82df1bb106e65638d2683630d340cacb05110905ae1b983750676127400f885e81fb0f7c41c40e78a0a18fa026c04d00a60a7a065c683181903061bb87bd0c6e18d4007888d11fe0302055c5011ec6388c10940a38a0e080c4bc403791ea2822010c0ab0042327c04490a50c9500860f588db11b2228c45088890156065401a8ab50eea00840818d3b0d7605ac3e686890d1a003c17b80370e621c4432a867520a21d4417386e50296151423590fb181e394c4358829054e203c0dd848d0b2e1022010c1eb11462284055802101fa1aec344868d05ee05ac00780370e621c4432a905103d62284055802101fa1aec34488a30d1a0bdc0b5800f006e1cc438886550cea1d44372814b022a1d5439d818b00221f3446d80350882065446c8775156a141c44782e701461bc46b58c83219a2cdc065880f1a2e039c4bc8cb7197232fc79d8a8d1ca63eac4f281e310d5032e0f588a10156008407e86bb0d12228c34682f702d6003c01b87310e22195433a87510dca052c4478035014600440ca88db08822364283877505ce1bc46b590cd19ea04543aa86770f9a2ad444f80cb0376204c0fd8493095e12a485781b90b9216f4502416b83d6228435d868d05ee1a2405581450cb218ac33a8e010dc903f607e90bd0d6642947a740cb902e07ac45080ab0d761a3406590a51d72003a065c1eb11421aec34486770146065440e882311b600d422080cb1b7220a440b82e700421f3446c8775156a141c451888f0156004401b8d6b0e6233d438888130376195424986e5029643341de82d9056628142b082768197065417381eb11b21dd446d850700721bc485e814b0659028e0ca82e7004207ac45188a10156026c17b80a30196205c0b586590cfa42f400786bb006e1a24791416b8f9a1b7437286770d660454852814b006e062c32140cb8146032c117809b05ee065417380210f9a07ac46c8775006a2ad446d85071142223c055886b18f6321463e8d591c422a3448882750cf627942bc85730e4219f4722899d0cea330c3a88aaf0dca045426240a3815607ac44488d9032a236c2838775006a110401082e702d6026c17b87cd156a228c450888f020241943fc880f1a2e1aec39d8655212a028c0c086d30cea117c01b81150eaa1a4c0c581b11c662a444fa8a1906a614b44c581e310d6321463f88dd158a083c4bc81c503fb24c449b8d7483c726241738775156a141c40e83ef1d7505ae3e68035156a43d472a8605102e20a46048c0b1ab22a344f189ad12221fe4357402183d6236c01a8441032a23643ba8ab50a0e227c450888f0156445c35b8d3b214a19dc34480c3217a040432580390cb20bcc3728675102e1d44388871304ca216c328826d0fca08240e3816b13ca278c4d689b7004208bc0fe81e30c0a30246038d591cfa09cc15c818f0b5a2f2a0fec129071a181a010c1eb11b200d40ca80ab111e227c46d9117214a34ec06190bd0202192c32c86e511421adc34486750ea21c44389826510b608242838ab50eea00e440b865104da071c0b589e3136a26dc4d687e50cee07f401081e3958609bc29f402183d6236401a81950156223c44f88db222e429469d80c3217a040432586590dca228435b86890cea1d44388871304ca216c1048507156a1dd401c88170ca209b40e3816b13c626d44f287e505e6110430281871816078c7078335041e00840c78cc7133907f632882f304c61d0c0fe4263888240c45c28d6b1e76433465b897882d71f94328881705e600e42208cdd19ce3cec46e8e2104020d747aa820f1a9a01bc0c78263158614fc15c82b7149212ec53f826f0252017c2de816a84df123c13742098a0e)))) (q (q (ReplayFast.packedGroup 6 0x94412f82230e6221f210ac0310b9e085430f8219030d08560d685c31e5e211c739847710fa1bac4e942038b861e1c0d6c5cf00620b542e182530f1a21ec2e7803105aa170c129848d04a2097c2ef861519f500c625f85c3022a085412882530aa2151c16282c10f1a00c40a381ff0292097c0d68f910446080c38885ad0a3a00ac39d83ed127a155c43d8adb0c2a372c2148a9d0af21e741678bd48aaf2b3c43d42cf8f9a21da018c5c3042a094c3c682c1058a094411684bf059e2a4c5718acf15c22b6c0a985570062147406b84470af21e7437c8979196e356479d8e1b02e60f5c8a3913d061221dc3e689d304f61cec61c4031859e085412882530582170c3c685570c2a2b8c2a385510df238f411180310dda2162018c1090062372a2abce3d04510b3e10a85c304a61e34162887a842b085410bc5c30f2d08562e18217059e0852297c9d310ed0b3e7db82c90359085610b813b042a170c16785b510f6184c87b42cf8b86184443d42178b86085c7db887b0b9e170c10b8fb7083e076c29742178b861c2c3bb42158b8608547db8e731e5e0b2437681ad827607fc12f81ad044508562e18fd9042a173c20f81db0b86085c1678ae310e61dd2297c77515c5085e2e181db13a6173c09d814904be085c75786eb15c5085e10b82cf8c36087610e887a842f1854439822a842b173c20f81db097e170c10a82170c2e186c297842715262b8c56787fb13a61cc448d87110f76155c1c487ff08d614942bc80e3059d1ffe2e187748ff7170c2e7841f042e21da25fc5c30b9e123c6fa824b0fea396c16a81db072e12fc14b8215042e16d23facfb7108e1fd23fcc7ef03fe06fc16a81db1f6e1fd60d484be8fdf03e47f047e59172273a3eecaef163d1f4e51f8a3b1316261c47a90048fa3089412e47b5866e26cc2e2883a8f6305644af90708f4724ac49d8e8a8f3b249c48e803486c704241b147919c7a3294115478795b61e0e7db8f2f0ffe21f2079c0f30741161e571858689671c443c684b28ef713fc1e1858910821dec20f8ef91f051dee0ec81d71bea47523bbc6ed1ce60fb43bac6f90dda274c72e45d58ef2333462f41e18b26410c2c181e10be617543f987ff1b8e3edc0f38771883e0b5c05a825883c316342c190430b261dc42f987f30ffe07846e347718ee21cec2f98dc68ee301dc82184bb0b26164406b85590f9a14445bf8b4f0be6200c3b881231f921be46c3477190061be417141e18f1a2c340f08f948a2319ec13c827d0466144201ec20f042600f40ea45ab871616ac202476b83b607640eb8f191b7a3c2c82f457385fe3d8a27ac57309ea10f4302918702e51d962378ff68ec71bb47bd475f89323d741f2802d1f010ace54e82b28dff310c37f46fb98821bfa322cc3b0dfd17d661f86fe8be71bec322445d8be6123c2fa43d98ae2117212bc48f04ad0bf654a82fc8183030437143ad952a0eb2000c00107b11d4602391c88e9b10a47fd474395521dda1d4ca95075107360e6858e8e8343cc2c9473f952a4392394c42923dd10fe21f91de8e1b10c43b242639562098a380ca9522811bf63ec908c8def110484146ef85b63dfa373c2ef1f99077e00481de83f32b640fc46d58e1e20622d9c91b0b651b467018c728ce3122c7f842e185c219c21a0c829068107462bc81d08d9f1d4c78746cd81b63c72095c44102551ac637b8fca8d5f2a5c7364693952e2c42341c5c5134919fe3fd88528cfb13447b4459585de16522d8c4310b610a16176828487bb24ec1ee412d904a04b231ec8890c79198e17c8c548cc32a64648465185e64092325c56f21d1191e870901684d32adc134447982b211e2113c57f044d090e12188028b6b3a4c2da4643959e442231fc289191111ce2398f1e8c5b2b3c72f462b92da37aa30cc96d1e85173622985cc82e3116c0b841679556059a303c3eb21bd170e1f5910a8b5b00c4436459d8aaa3db21f5c6fb07d507260e488848b2f15ac73344ad895a0fa22b1c92b127a14861d28e18895b12b41f3451f866a102649d840880af024c02b451b93920a3c0ec8e90893b1e6443d426995761e6413442bf88aa3232134ca9315763e346ea887a837f07fc4c14057837e00d402b86e9037e015c23782690a361e6456e8ea709de2e440b1887b01fe03ec72b87b706c2077c388405788de015c2908163004a2b720dfc2690a3e015c22583eb0f320afc55881bf0042246c2b0849d0ac63034562897912762b1c17545638a3e15c4558879909ce17f40dd85b9158e3dea24ec3eb037e09a44f89014837f09a41f58799037e12722a7c799093b27c443e41bf87d612742b0854f04d2147c15f857115620fac02b844b09ce16e42fe8c071cfa1bac3fe810303021e6428d851f0ac60b7c41b911b053a06fc8d3456393e245f22a7c3eb0a9d158622a8c8d1d5a061a2a7c6eb03710afe1f5879915a621ec1f587990ac20afc1f581ad1f161bac78442bf84d20fac2b182bf0a9e06a215fc2690ac60fac569851b037e0afa2b1c3eb0f321586790822283bf1c2c0ef81bf0445153e569851b037e1cc47c6454993ea15542a78df714e912c67408cf284d309a425883eb8dde0faa258c26900ae12c4012853f88de437a290c46f11a50a762db8135057909a61348799045208ac14e8ea70e623c9214ec7990456062c11481c10962) (q (ReplayFast.packedGroup 6 0x3cec70d83d5228e44f41d3912f1a262c5420387d31b0d077e01885c90032021c23b82e91afe24ac01a800900ba2f3468584070f4e0cd445889b30e7e34145e483d70e9a0c1428e8d9d070d021600c803105d2021c23b8f4a8033006404283eb159e1bac323419b864e0e82042c019010a0b1c567819a810b021c0428093030d02160438019214a04fc87b802b010a2c342e881df1d5e09b61f58ace83bf006430883eb033721241b44085810e4294042814503be066c00c8009006219c48da8e33091e467210fc30906dd077e00c83eb0729066e00c808708d60fac3164073947e28ec4c589871d0238ec1188539057500660048031010e01741f580930f2e087c0cd802104da006422f896f030d006622080211236024c55485c9127625e465b8cc1196a3cec1008b151c5a077c0c086cd1d123eac0f4812f0252006420083d3066e2eca00cc0211e763a2404983f10032001c02f8b2100e6414a00ccf3b0f2e0c241b8836f07ae00642738579078a08ac146889283d31104554891b127625e46608b15196e10142038e8704f60ce4802805f0c4e0f120efc93b088204548528405080e09ec7428011071a0ce40f48007164201ca0cdc08701260fac3cb821f001200c402e86eb033605940ef421f810e1474238893e83bf021c23581030311059621a893915521e744bc8cb7198232d465c8b351c5a2a340b2419b810e117c78b4165962a20dc2e4813502661e9c79f804914ea40242028e87135e27e4760838d02ca1b247598e1d075a18a41e24165871a2ecc3428c35185e12245f8857509fa066c2514009810e002410f84768017281c6788c83190e2fc44c686290ded002601881df00120b247c2400983be00c400482c90c410026259803106ca077c04386090b1a410c7eb80930cfa0a2c004800b0306059484a44b380620b2482443658062021c1648fde83bf021c04981de843f0fac10f4333873e0c9e5de8cf6843f348c3758c7683bf077c10f83eb15b6462a10fc03105d200ec8c541df843e14540438031064e0ba401d84771fbe371c691818703121e040ef80ad02c90c9e1f583651005087e018821f100e0c6e1f5803a843f00c410f82c985d20fac56d425182522ecc1b783f107a5087e586821f0aaa160c527421f961a160c10f860b0e55087e0438b0d0b060a5c0808295043e3584128803100ba0c6c16490491fbe109c23b85c912762a7448f887d114e152218dc087161a160c14b8101149e0b2656d86150d610b1e04382c187d611da128c087207e11dc1f58251010e40fc23b83eb0f2d021e2f9808685333a4c33a428792021b7213dc38f1262101212fcf3b1ab209f41eb818b060a12e2101c6550cb2080a129c11d022e35aa093cecb016e1072043c031010e049c023851d0f2e0c0c19980810531021e043831a84a32b3c86c821d90f6085e4228dc6810f1bb40188081010e2b8417186f9042e38f43468151043a1b8414f886f1ee10876018808105c6021c57086f9042e38f434686550cca323a10bc79714d619544e988770dae327a043c03101020b8c37c8326806715942bb8a2f1c7613c44d989de8063170c10b8087006600c4586821d03b613fc4238f911c7a1be437688590caa1b7a10ec0870b8600cc10b8774843703148ed41bf931228fa0d6cd6b02c744047c440878b86021a0a0c6990dc1021e019821715c61d8a019c033010e086c0188b0d0126137411481d9092212bc30d85c315c1021e01985c30f3100ce2e1803302c606b410d8033043a00c4586861701260502019c093010e06b4019891b04362aa40188b0d084e11c4235845f037e2b3c3098525127632dc6608cb51972356479d8e1b162a38b412887ed01c615e489f8fa9227a05cc1eb91470612094c34185c51d0e3ca40208d6884a73934905827a84a316243fc41bf88d600c4586809309fe086c30d82510b120e5c0df8df484a300c4586861b035a05062d284af22e100ce04985c3043600c458684ff13a61dec078818100660b247ec4033830207fc27f89d3045236ec797878d0066107c3e386b881e303c485e81d702823a5a10dc5c300622c347c1821b012613fc2598187108218341b442219f7621f210dc13b04be06aa043c031161a11dc1108f830b86021c10d8e930355086e7c18031161a2b8c23b8621095e021c7218cfb015e086c26a8e9084370b2c10d887a844311dc0188b0d0c3e170c571421d80622c3430b8ab30c7e08840dfc1d91a3606fa0d6c5c30359086631b86b6842b1f243e0841e840732a484f41ab858e06ac0ff41ad95b61e0c56d8ad1050d00c610c82150c2a170c57181ad0062173c246821d1ce610448d582d704a6080c2ef421d835a170c10a86f315c508560d680310b86173c12881ad0b8608542e7861b0062170c10e82d6843306b401885c30b9e086475782518a8e1bb420842198432076c2e18ae3035a00c42e782510822094c3c6877484a3170c57186f3035908662e181ad0062173c16b82158dda39ca101c21b0ee906b62e181ad1ce6085457182030dd641ba101c5c3035a39cc426821515c624e45708a9304063cbc01884bf0a5a109c238846b0c2a117c2bc879d12f232dc65c8d591e76386c8a380930af21e7489f8229045606040e081d70316030c85e868302e61fb4726827a842b170c0d68f2f1f6e00c42e782151306) (ReplayFast.packedGroup 6 0x371c11044738a76029c726407f80fe075c11440dd81ba13d2210ca75115629ca209c4771ba239ec8214409820206021f8c463220d0f3606a8da2878b24f420243bf97b2300c2e543ad926a24bc74043aba16a2af484d4395804e02621c3ce191d7a1b94463900a86d3112c21c836886e313ac8ee414191b236644b2814086d302546c4436581c244421b1c3eb1c110d1655d8e08864f0fac01a42c987d20d8c1f242918a1a212c235810307d20eac6cc428d801a04ec6c0420787d6385a082c03106ea04141b941e99f722d143be839683bb107c1688ded1ff101f6163802d0592110400481df05b6008407187ed0f3a15e40ee81e9155201f465b8d591e7630dc70d8ef10cf624441ea913d03a202a447a86ad07420f3460e8bba83d3077416483eb08be00b40108ae11a4a0a34424407d8296117c163879d005a11045548979125642540c382f700fa02cc05886e11d7a386432b900083bb0b1c3ce802d03be15e400482db00421fb416484410832038c1f781dd17862f1c79d8bc50d3e2e0465b8d0112220fac0f4850715520e9c611897900d23f8a0f4c0e315c23494148884883bb0b241f582c7005a0b24220879d03be15e489f800905b600843f68419040e35ac09780e31d120fbc193893b0b9207a4570829103b90c9e163802d0592110400481df05b62b3c4248d250a0e381c37842078592077c01682c70042002418d8206859311dc0c94207885215e4071879d07ae0c2c1d88d7905b61fb41f78e8917be33d4866820715262a5c55488491a49081e16d80e30f3a1fb421483ef0af225e465b8cc11ab2386c1df8ef103a226ec50441dfa20a11dc0ef83eb040d0b0607080cf1ad5094642d8edc840f2b847d941df80420b1c8828477123e117c213802d0012141c0ef8fb3070a2a4c567893b0a4a32dc6608cb519723cec1008b151c5a2a3416085c9064e094408a8e85080e101474381e906720e345d9852b235a262c2ba8207094509462e4893b1f662a4c010891f220a109c0c082c901863c2c8238e891f5600e43b381e913c626cc12843278b9224ec03182f706ea0dcc82990e701360c2c19c8bb3226a3cfc15585be859321848828427004206042288f0b072e196444986750616188c84242c1a20a3ecc3068021029239cc72784111dba093400786591d19077e1609104805b11c4882809508e2077c164802d04dd0b2601082c71b0e247c04a847111c60fac84a832d030e00bc21781150292236c12e88e7059219d43b3877d10c21e243cf883d0d2a1b7449590b50b922a744bc8cc119722c545468407066a0e1c27385130a121c044d48adb1b8e14f2164c00905b60454217891f01c6199c36c887b10ee2a4c5678adb0f9a24ec2e48579150225e430e8cb7198232e46ac8e1b162a2a34778913d074e101c6268344858f11ac1454291902e247c49d843500121fb454b86f51ce617244bc84350af20b6c20c8cb71982356479d8e1b1c4209f44888173025628fc3778f9d025e175a146d0950296061c17b808900fa02cc05882c7051a24ac1488408858f174c20d84d30c3d0a3684a814b030e0bdc05880b300fa0a3475e8291a1261b82146d0950296061c17b80b100fa205c145891f088225946e18f57111e106c2d483eb107a3e2c43087131a3e366455488a707010a2e84a8fef01f60bdc0efd0a5030d077621a8d2510f621e42838a9d1c0e1df44308dc712f21e7c2bc8cb719723cec54683b10e01064e1748e4882cb19640f640b58202062200cc31b003202540b282e908ee35fc49580350032018c09a80091c120bdc04491071e9634f4339850701da02d405b85c911ce21f40ef87cd100e1e4c2148a9521520cec0ee8e1b0e82188414884a90379059600c80950326006417b910701da02d405b81df0dd6201404381cd052e05942c941df8b1e0fa20c9c46b08e21bac4028087039a05940c941cd95c21e5443e4087959e2d62042c5bd1aed00c627d904c80330064235849a8033021c08086eb08ee006402e8031010e040406180090a0e10a409a82e91afe3d2c042892b1a7a172443c887d206a239c1b088610f3e077c2ac85931bea1e7438084bb206233746738f3b162a073443f913483bf1f0c00486211f4a12a47cf41dd88522eac5e6852b06ea3a14082c30b2009021e00c805d0062062423b808715b62b3c3758164810f0024042887910fa21843c487c3052e0a4c2c581bc810b0e5c3c988050efa21ec3ac841280bb03e488d818080632b843ca887d10f60e5c3c988050eb2136200cc471031204043758d86801300c4043801905d200ec23b800921e2024c0c48f0b00aa01648c587970f260412004c0870062006423b81dd05d20174004879d010a2a547a541dd8032021c80981dd1bd1021600c803105d2021c23b8d7f22660064043847700620ba46bf808503be404c239842912b9077e0428019006207741718031003200ec043847705d210a428e8d9d208a161c0c4828b09b640820eec03100320ba404384771afe22dc0ee408580620064174808708ee35fc45b808503be07767e8888712e223fc146851d1b3a41140ee8188851b021c018801905d23f4423b803b01261e5c0c381890b6a446c58684210afe0f920efc03100320b8c00c803501c600242bc8031010a20dc3f6808708ee0ba46bf892b00ba172409a8a8103be))) (q (q (ReplayFast.packedGroup 6 0x843f888050f9a2b1c76a8c091816303470d869f158a28fc24584590d7625cc69c448b806a00844018ab10f3a20143e6863713a22d645638ed51812302c70d869f147e1166558879d0f9a2b1c2818ed5131606046048c0712f2018c0498e1b1cfa24bc49a86c70d86439c1b9807309861bba220c92b12f10e6e01087f108aa351c1f384990d3a1aec1afc2f70c6e1162186c0351562008402181770b7620dc49c82af1812301c6058c0d1c3638b45468ac50d5e29d44fc82dd08aa32341f38499061a245450f8d991d421dcc6a9430d806a2ac44bc42dd927216ec13142af956205dc2dd88371272406c603419d800205c2014c427004200d40c28171031204f401484410d760f9c24c90dc80032014401804313a61cec3fe87f10f9a00d41868d591702302468182af0002109c223830f1cf212ec121819d12ee341a000c8051006010c1868b7f169e356460482af00122b145be869f008e01dc4e9873b0ffa1fc43e6803510c21bb432a834500c60d7c7c58175152e045416e86e50dbe17c433b892b12ca023c2838979111e00041b9435f8012195403b85db159e21144b68a8f2142045426c42af900a011c03b8803006a113c0bb82ae861b201402380771006010c4e9873b0ffa1fc43e68035061a113c37682af10c219541a28f8b02ee018c6068b4f02ea045408e86df05fa38f2157c9d3108a00d422787f110061bb44308655068a25b403190a10dca1b7408a8c93055e05d21a2c655193e19d431a8964861b010c03b804704f208bc778827d0966002417e8191031e04740328457189a2ee467a8cc917be12ec18784470f3a05d45a08f3b1c360f5418683a111ea2aa44408f9d14790c3e22989551cf10c363ce83d514760e84910803685fb09e413e8ef1226d010e2bc857108a63bfa000c04701020bbc54b850716121e74484830f06ea00045a08b631812337468584d91d06045c02184531dfe0f9c73c838912aa12ec1868b811a062fa417e9023143e3aec4ea882f14dd0c3617785950ea10006484879d008e11346ac88cb0966115c6268bb917363a041cd8001067e0a046f1830d17bd0c3e5d58baf1ab2232c67184b308ae3a843a1833f1d01089e28382ef089a2a7418789790d261e741af83730d3e302c74185d9044e0d121afc2ef0a0e1e742458d131a0a339c584833506be3a0c2b88c0918160bf46ac869f143e262c2ca8375063e2e5460989af067e29c42d78aae891708041ae83731d060cd41afc5d90b9a0d1612c8410861f32dc6608d5904020d741b98e83066a1764208822d04b217342bc80d704f10ad649689331d0109de64980210e161b742f98f8a84c3122c2468a911432240c445842500a20d7a120c00915720d1211fc7ab0f5a28e46c28276807f16dc546843509b635ac5ce803f0cb608cc15d82b5102e207441687ab0f4207040e2915d0bf630246068d59169e09dc13c84d9031e07cc0fb802106ea038c254831f158222646a982a1036619546e4403f8b6e2a3421a84db1ad600fc15d82b5102e071c0e286391b7245742fd8c09181a35645a7827709b21f343f587df0fd21c7438a80211aa620dc55e879510e900fe2db843509b635ac13085fb180e303473a8ac5007e433420384051df6239c4778979156e366201fc4350b6e09842fd8c0d169e13646038e7518123cec11884db1ad62eec11f830f066e0d9c35f818f007e2cb448c83d70c4a26144ca898f01c62a94120430f86de0c2c47942618b6e383c21a84db1ad62eec5ce8cd50ada15a4130915d0dde0cdc0e2830f167a083c5ed8e7510fe1cf460384570c061dcc55289be89b70ce4034837289b301c40238174847f0dcc11f83371c7500fe28085b7086a17ec6058231045e01a46b58b0317760c3c47986bf06ce2cb44cc87090c7200fc15e44b985760ad40e3883887f72b0450581b31ac62a1c4e7879484db24ec49e892b04da12e41f584d507f61be449d893d109224ac84489d3192614ca1fdc4d9001224ac49e893b04da12e41f584d500e210d4023812302ea2d0c546869f1c1e2cfc73e8b411ab224dc4988aa90a0e2c241f1837306ea0fec19c84db0fb208cc77884b3056a09d42bb900503ee364a26dc0fd229e33f226cc92b127a24ec13683eb109213644018875211221843be8a0d0d12358c54386dd0cae273a26cc4b9125624f449d826d07d61be426ac849004221ec43c807d1b8e1b3c3aa8a0b1ac512e6004826d1276177425c426d927609b225cc93b127a216c49587a31c6e0854709800d229605543e2922b05a9085620f82150aaa1dc2259c565068708c413c42ad95c22902150c3eb0f2900fe39e82a10e920ab425f8231045e20cc41182ab106a1d1c39d84b30972302c7078343007e140479c403f8422083c00a803f0d7d0d0e19b84eb0686084410780150fba01d225ccdd91b8e2b046b88795156e3d32259c4bf00421c0c39d84d5097238ec6d283ff1772332c73a8c071bb212ca26ac4eb1666301c5b0860f0bf512fe2b4818f09ee083c71185fa8973008438387030e7638ec6d28bb919ee332c01b84a90967371c2598ac10f2a35c2259cab70a0a3d346048c0718163cec73a8a8d11e627842b680e31ada2672254c5710fda2ac46ec891b1651128e3ce80e30fda356479d8e1b04fa09e41eb81d1147e1ecc3908e2b1bba3c1a24dcad715a2) (ReplayFast.packedGroup 6 0x9e01381b48143195c4b390a0804f009c01a893b014a1f34050800901ba00840dc85c9026a20dc00c82db064e200c54b88e3086a07342bc879d083225e465b8cc11c36388458a8a3f0dde265489a41cd81420294193824315c2037423582910e2d06e605081b90069037613b80a1814a1f340138035127610e42dc80dd0042028409a8837064e274c40288030e760b7c2b882af02ee30246038d591c3639f473a86af053a454471f83c5080e133402288b11382333c66b8bb5000e2d741cf917903a5028606e8021006a2a9401385b9087202943e6893b064e1e544e988051006142c68a857105e218046048c071ab2386c73a86af11c6032c48a8d9921fe060408a81ff078a101c0088efb014e028413c415d838243e206ec6ed004e02042dc80350872029449d832713a620144018e73192638bc17a815510b2098c654815c814b0c9c0e680a500420ab441b8027026a172401a893b08722a941e082e509fa238c1bb8c071cfa39d47168d5f053a021409983c5080e09ec3d38ee3014e1ecc0e3833b092a0dac6678c4f16de001c6288a07048a245406e44fd855a0f041728035154a009c21c80a5004220dc09a85c91276238c1bb8c071cfa39d47168d5f053a0f1420387a71dc614ec05381c7092a23d46678bb5073d0f061938795014a009c01a80570126238c23d8189030e153c2da42ad864e1e540528027006a0ab48c288771f6e18cc471847b1cc509de0138035010206e61f582ac814b1bb41938795004e020472e4027837202941938795039a274c68a8027000106e619386ed0372274c32a915904ed06e6052832715c20f02052c0a5036b0c9c0dc40a5864e02944018d48814b06d427e850d006a11140108939014a16ec289c2df04c506d627e850d006a11140108939014a16ec0da850f85ca098a286c4fd006a2a9419380a502061154471844b008614346cc84991eba445c6cf84ad0b42150c4e88e188a1b1154081915f01690d363ce844f00ee16ec552856f0c02302479d83d7061204ac6068ac5169e301c73e8d5904c61a4c49988851af2094c0ba8067160608bc488834d02d113f601a844f154a1bb419380a51b321a2c6e18c9f20b6010c5b2440988be441c8ab80b4851b455c0c441b5820200843cd80930302050c4e88637034a233c79840a5806a13f41938795055a143405284cf230a2ac449c842708b611542b7879d0a1606d417881e6836b461422a8147100a040420491fb05ee09247958297036a167c2f2848f0519142e8be809313e2142a286c6ed09f908ee402823a8a171e544678509845213fc0eb8f1b0cbe326a27ec3271ce605648ac8c930dc50f7601a81530dca0b5416b868b0caa196419581ed09be0f7227dc2b5198d13de4fd82310b822fa42a08b811a263bc413980491b7104c60988d6a82e304040b844f1820605c20cdc8f5033501ee238807a837f46640df870880f737ec725807b217913ae48a8c1084432b444e9822089bb213434741d596be0752262c5d9029a056420882d515ca216a261c9e30e8e142a248c50f0a321242245c0bd0d3911ce4988937110903c60c090bd01e2075c246848f0a4608a222cc9c313bd111e7b5874286ef14041bb439b84a635e21a2cac722310296569917c813b029404e83d4864738fc8f98084861f187c2c1850c842b085470842dd9ce61d6a15fc3371f31003e00082dd100a011c00082bf0dda003a15fc7f113a6018c43086ed0689003e004880505de0c143fe88031f160afc0ab811502a2003c0ba832316821e742bc919a85bb201400482ef060a1ff4038850706ea2ec477086ed09b23e2c08a82bf93a6195437288a312c9009e22f80268087200c0008805006a0b7c187802100860b7422a8027830a062401389d080871f34402880313a61cec000830f060a0afc16f857102e2010c7b1879d1816115434f818906b3018c3bf42bf80420b7c01a82bf0f3a0b74021430f900a200c4e9873b0ffa1fc43e6830d0f1a1bb41a286551f1638f40a886de861b011c16f8571061e06e41868176861f011c17a85710a0a1814186cc09181a35645a782fd023a01940ba4153925624e40a986e2844f2ac42b885051d0630246068e1b158a28fc8a3913d130e115c15a897883cf032c7b1404385be008401a8ab10ae205c40dc8ed51812301c6068e1b1cfa2b144bc913d147624bc49a85e30d8e1b0c262807280532b847e940018ffa1fc4401880513a61f340008fb70052089c1ac8009044e0bbc2ec80430e7600d416b82d503ce08b418784470f3a035c13c8b7f17022b14681808720822a5c82783a904c324cc4bc4227828e117c0c240298002201401482f105ea051c76140298002201401486ed02b2274c3f887fd1f6e0c3411386550dbe09821acc6ed02b10c360ed86ed02b21954589426190c2023c1a242278052000403881590ffa3edc4e9873b0fe2200c40287cd006a38bc32a868d19261b9430c892b12ca223c113419d8f3a356479d8e1b04f20f5451d87b308e500a601a88030ffa00047db880500861fc44e980210052051c0b88185030211543ce82f712a606742f582d506b20b5c05e81e70d76124431a896904c106765588939019637647b181db1bb500064028001061a0b7c0ce430d88be458a0cec0010052201440180430f9a0674186839b16b2200c3ce80351562)) (q (ReplayFast.packedGroup 6 0x6dc119818d04e506de2ae856917b1042e085873882030c9c67080ab804e028428180b5006a0084227805d05ea2adc19381010ece1e5c4308d2d0f3e1fc415b81550ada3d8c0558c0b181a06440c68e0f169e3b7c08b84d882ab1a2419387f1004232a432c90970dba03741e041018142017401080b5008e00d422782f5004e2adc19381f10f9a274c401873b0caa15c476a830d14d630340318e3d169e05d408a86de81ef05c407b8e3c81eb3a4c64f40a1816a008402e832702aa218441e87f1056e08ec85f80a1015b314c08040a1806a00842278027156e017417a832702aa1e5c282823b0ada18146048f3b016a011c43087f1107a21e40db8ac10f3a0f541c483d71c3644f42d180a1181a2d3c6058a8d056e1a243cf876712da1b8c08a80ad02ea01ac0de89f5146e13ac4c5831d01ea2e5466689b513c506f634483270fe220f402e87cb037a09520dbc32702aa21843f8883d004202d404081b703a619a4850423b82aa0c9c43087f1056e1a246548083193e06dc1e04155864e32740aa88432075089608b914e82ab055464e832703e2274c35a8655053238ba0f8c32710ed06f64b6805d004e178412b41b7816a0084193808103a6327a0aac155064e210c4e9850c82ab02d401a8021089e017417a8027156e0c9c28689d3008619540028b1882030c9c43087f1056e1a2413b40b5806a00842278027156e017417a8327016a1e5c2828e7310c21fc415b8689020e32a42b68605181a2d3c0618277022a21640ba8637044a434207ac06b00ca0c745ca8aef0726304a05ac327004e02d408080f513a61acc32a91e51d2629aa085c1b703e245da080c0b5064e327408089d30d6a195414c91e4820f0c9c739815482030c9c7398c9d016a0a4413b40b5864e39cc01a8021089e017417a8027016a140c07a89d30fe21ff440186550ae229ac76a80631812302c79d869f06ea0c14000847f1f86414c08081072132042c0a780d70f3a2e120a7c3270a8a0002085c68b12c21b72083c3271ce6017478d8e3d029e2c4a080c027006a0c9c07a880315ce3dea07ac3271cb902d61938e73230232741938e7306d603040a78859011e18dc27286b880bb02d408086ed016a3c9c0808327100a1964083808701ba425c43088771ee2017401a8027064e02d479386590202041c04380dd212e218440289731cba01dc43b8533102e29ac02883850b662a5c7d9800900e2141c22680f50216030c7ba860d0c2610941c4825b076a0a54296818b037a25e40518cc1196a32e446e8e2d151a04f41f185c71162111a0dec07700e211344968933027a2f0c5a183d31f8e0c2c184839a827b383c34f820b06e600c46994107816a3c9c32c810702160404061805d064e009c01a8ab7027a1e5c43082fb212e045442c81571f92290c87d413d806a017405a810b020212040138f270cb203d4193880514d63a4c02885251ce614cc4b98f711ee902d61938805047602d417684cd081200646688fb6816b08ec1938805016a21f474e8860816b08ec1938805095e0c8419384cd00ba2014013803515ce04f423d9107016a452417b413d85da08ec24a8361064e133402e8805027a0b9421182650d7a27440c082f7017a0a5c149859903790c86193823b100a009c01a832115ce12ba190c327099a0bb411d8805004e166c6b086bd05360c843e1848a899b1bb417644af908a20fc669449584760c9c0138035099a07a2176c23b064e20146688f8a84770bb41938805047614943cb88610dda1af488b86910f8e0a9481384af052d08ee1938805047621dc4308789049a219c14b84af19d606f2211c0350896009c55b85bb1272032c58743798cde0602176c327100a108a15bc32706f105c6193802708fa29aa02ec327092a017404382b702023c9c04080830dda05c428e42b780ba0c9c04384950a2a142c040801880bb0adc02e81011e4e020c3768171864e20f47c5865910c218cc33a405d856e205c176849505ca009c01a8ab7064e20140b885b708723d346038e7d0a66357c11686ed012a017414b8293095e33440de4533864e00840408848856f125415b81011e4e1bb432c851d214202044ec43db90ea0f6c430451d8cb2055c64e829e856f0bb424a82e5004e00d455b832702e216dc21c8f4d180e303473e8e751c5a2b1428a893d026a101428e827b068e16ac1c6852510c21e7c2998263056d14ce41b917305762ddc4424525864e201443b451d8dda025423380b48a2b327419388050d7905c61938171100a1bb4286c32720e9125624a8327100a1bb404a8101192d142e376817089fb0c9c0138035099b21347db8ae72139125619388051cba39cc4308689092a3c9c0aac65902aa0a7a24ac327100a0e7672e83799c3e2182176c327100a0c0c17681010d7a0c0c1768101064e060405a8797100a21dc05c87bf07060342176c6ed04760c9c3cb839c84770c9c3cb88050476397209ec0930202060409e89d10c6e06941bc42658c6e041c13242e785ce0bb400443c1a18a42d213bc6e304ee0a7a1b5c0c10dc50b0e3458dc30dc50ab61c1807e8523216431b87d084ef1b5c84042438586088a0e9d1e112c9073646d8968837325cc7a29116836b11ac8c240dd82ae02040aa40c180421af435d86330c6e18d44b2808110a2216414f86570cb20302052c5a70c01) (ReplayFast.packedGroup 6 0x4c0c1895b022a1c8a019c45502060a3410440218dda0002007c9af07c100161938027006a002457382208003017419380350042028400482ef0002003c56d8803148214cc00280f510ea42d45098860801f00d405580a100ba008400482ef000209b403880270a0e11341938aa9161200cc0078acf1482011c09184d916822d0c7708d591c1e1a7c65f83e306ea3f0c4bc8355112a35e40b58c4d02d208cc13a4033806a009c55480ab01420174010800905de00041368071089a035c3ce8579014625e419b833b2171003e00080210102003c019810719520302019c001006a1a2c2bd400f864e02840008021010239cc5208009015601c4013850700ba00d41778aa9161209b422680ad0216426400787cd13a61ff439d86551f1e3f7436e8099072a19dc3458011029e35ec3068389076e14b42a8841f03821ed40198339067603dc48a89091d023b9c062845681ef00d40138aa90156028402e802100120bbc000826d00e211344bc8bd5198245945a4821b02e903160558027006a008422680a10012141c038800100ba0bbc13680331552245448490051df6262c2bb818f018a08dc58e823f189100ce1b990a70805003e193839c80030c9c000800f109225b407a400f864e000440180a115b6003c6e189650c6a4512007c00f064e02840558009004201740198001064e0c6207ac3271006028456d887510c20adc07a82a6801f0c9c000880301422b6c055845309c20cf42c882c91952080c52784990746055c84b8861143635c2000c0a1001202ac010805d064e0004424896d001e042c019d0bf23ee327a007c32701422b3c5208849006a0084055844d004e003c15b8874800302840048021015601c4013850700ba00d41778aa91612113400080d70f3a15e48188bc1061600cc0f880b508ae268c15a81b71f9100ce02e80010af21e7401080d7006a009c55480a1001202ac0388507089a0bbc1938a411ce6176426282dd045a0704019892b12f232dc6608d5911ba09e41088767059d00ce1938e7302b20b0c01a80a1004e2904262832b0bb2002401080ab00e211341ee8425066a028a000c32701ee210c4e98f7101560c9c07b883d10c205c440b80010142114c01a8027155200240108071089a01740198109020205546548e930072196402886e11d7a3b2c33b83890b520a040e981bd126626bc1be897883a724b434989f71d5106f602e80a10012009c01082ef006a02ac2838071155207c46dc8b09189a2e94023844d1af233f44c3837514da2ec45be8b4315e209cc15184d88203009c05080090042017417780350156141c0388aa9000207c45848109189a0c9c07b883d10c205c4229844d0aee15948b28c01136607140aa8ca91d2600e432c80510dc23af433b8389050236e40808b6716c22b145d78b330d260dd419f8cfc82ab0c9c67080f6821300cc055832701ee20f44308171102e01740108001008e02842298035004e2aa400480710a0e113417782330fb227e405a8565021232a4749865900a21b8475e8ecb0cee0e242d48bfd188e1bf41408b611c42408c0fb82b882130c9c670403381560c9c07b883d10c205c47c586331086274c05080350002114c48a86b71da219dc3698ca90072014475e838912ea00ca07bc0ab00020c9c08489650c6a05544308171037a32a402686b310ed00ce01a802101561134050800900e20174140802705de141c55481f1008e2c24484803309ee074c7508c4d17de115c6dc8ba51af230846f1864d041a08645be8d0d01ed08660508009004e02ac2838035151a317419f8742841b00d40138aa90142002401080ab00e2141c226805d05de13643738b43145a29b20f8c3e316d234720e9c233105e3bc43ec89f9211500ce01a89090142002401080ab00e2009c283805d05de2aa45848577145e289c0198ea111763a7c4ef4033944e28cc02e8021008e00d40138aa90156028400482ef046620bc5fe86fd19b606346f18032837b00d401080ab089a02841938027001e3b420aac32702aa0d4a084c001006a0084055844d01420c9c013810b001e0adc084810b815a32a47498eb882130c9c00080a1006a0084055844d004e003c43b40ad81560c9c23e8171237e1b72000c0ab0142002401083270bb2056416e80ad009e32a41ca80011c7102b6055832708fa315c0b840ab8216008402e80ab064e0424430883d0fe20adc0aa90bf0159017e3ce8f3b1c360f5451b898b00bd02ae084832710c21fc434480ab02120c9c430883d0fe20adc04786691d261b7a0dbcee1197e25e2085c327021221843f8883d056e1a2413b821910b104261938c9d0212274c42186551c5e428408580c11631042e35a82988213327419381f1201a3e2a080c20b041a13cc3b68c4c81ef09cc15482ab070103ce118822f01e502d67788d85228d02ae19390c512ca327a050c02100ba028408080f7217e02d48fb8327015602d47c586331086274c71e868d0d6d02d601a80b500ba008402383270156212401380a101ee0d3441e886114d61b2c40540f78202017401082f5016a02ac40b8327109216ec0138035156e02842278b0f180e39f41128c0b151a1a7c6048d591f1618cc389884313a620f443085330a06011c0b88ca9021203dc03180391a3a0dcc43e897315ce042c4c28a6d13be2e842658bef000e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0108005006a4614063847b02063b4427e911710ee00760ff83788037009c0098503006a00142dc8439156e000449e805d064e15c457385fd1812301c6068d591cfa39d47168ac512f20d5448a80750f9a274c3fe873b076620dc16f8135055e196c15d8f3f07b2065c5a3800f003a006c5984075806a001421c802700262adc000893d0b72140c02e85710bfa30345628979122a0d546058a8d180e38b473e8ae7064e031c8c5812d05be04d432d807387021dcc3804013800a16e401a8439004e2adc000893d00ba0c9c0098803008a011c2b685fd180e303473e8e751c5a2b141a38073106e0b7c09a865b010a3b8c758827b0962281a039c005006a10e40138ab70b720c9c0098803008a0174023856d0bfa30345628c0b1c1e301c7168e7518123cec6ac8021000224f48c2807305e201d406190bd02f200e404c88770ece21843cf80a103220acc4188db90d8a0e341e240a1841e0574139409980ea030c02e8021002601cc1788005006a10e40138ab70b720c9c4018045008e15b42fe8c0d158a301c7168c091e763564000893d102e3edc771871305661e9436040758042004c1938803012a325a039d185064e200c3cb921f1da20ab485e40478042010a022c021012a0004193802709ce14143cb822910ee070440b8043008a23442844045804e00d455b80050002017416f829d1cfe43aa021c095020607ba009c021012a00142dc80350872009c55b8001127a0174193857115ce010c2fe8c09180e386c73e8e751c5a004c3e687fd0d5e0ecc41b82df026a0abc14e8eb1080e26cc022834b00e62e8448a8c508027001401a8439004e2adc2dc805d0ae2008404a8ae7008617f46058e0f180e38b473a8e7d18123564000893d064e031c8c5812d05be04d404c82af053a196c0248f3f22a23b8c758840708ce26cc0e18ebb1b7227dc8c880131b520f6418b8b3080870c9c01384e70a0a1e5c8c5887b04521d744e94011864e200c3a58026800b0c9c0028087000a0c9c008803395822d62008c027006a2adc010800100ba15c400882df0066112c76a8c09180e30346ac8f3b1c3639f456280750f3a44f44bc86c70d8624bc02180c3217a04ac1eb83d500720eb418480a301e62d447838272808700d4019844b0022009c55b8021064e010c02380350066112c02e801105be15c40138ed5181a2b1455b80750f3a25e449580010d861b1c605869f180e39f46048f3b0a0600840028ec307fa028405183d106de0e2419a84248147000402e8035060e0c2c37783ad069101d602e801105be00d4019844b0ae2009c76a8c0b0d3e140c55b8021000a0c9c0818043222e34ec4e8896900e902862d48a8309261bba03ac02108aa040c0c1806305ee0dcc1d29168806700140e680330f3a00d4222802108b6017400882df0ae2009c55b8075018642f40a1835100f23af42828389215901d601a8033088a008422d80950022009c55b83270306010c023d11713a100ce01084f0802301742b88027006a2adc0108005064e17ac4268147230a0b5c213845b08aa140c3ce801105e23d8c6048c0b181a3cec34f8ac5088200848c2845b08aa109c00285eb028e0c9c42682d705aa00cc0c080c3217a0f5402d83891eb500ce0a3806305ee0dcc05d83351eb50046193879703b614ba002c0210142001402e8033008e0b6c0008837006a24e40138a9d0b7614142228325180e302c6068e7d1c5a1a7c56291511d620d1c0088423121a35e403a806900de35aa03ac02700ba000416d91510a56439c09886ee8023009c01a8a9d000224e401985bb106e017402382db000a11141928c071c5a29dc4d98a75181a2b141a3804918162a346048f3b1ab215b42828021012a116c0088183018607ec288912f0e3a1c544f2401180ba00040198837008e0b6c2dd8005004e00d42228325180e39f48a88c0b1c1e1414010811513a236ac32d82bd002208c431c81c3000e1dcc5908075204500160108327000a200c0818455222e34ec35e8ed113a20d7c0c180bf1a8e444c04a4047804200040198837064e001440180351272009c54e805d0012024c2dd82df0ac23c5c222845b064a140c2118c07181624644868e7d1c5a1a7c88b91511d6229dc4e88d791366060485e80390362087c6b54033864e00144018001006a24e40138a9d00ba05340108147230a109c22d84550ada00cc1788f631812302c6068d590d3e2a34562834712f2243402380ab10ee3edc84e90bd02fa028a055c05d05e2009c2818035153a0c9c3b388611aa6278c3cf8ef71d41028e0008327004e00d443b8fb70c6618f433a865d11c9011e06183cb06b20602019d18508b6051c193805d004e1e5c04991fb10ee03c42f282cb035e088a002c0330042001402380990143117c8b691628133017416d8001006a24e42dd844504c5011e002802100661e74000805d00120b7c211845b1e2d0016010805d006615e43ce8001006a24e40138a9d000a4614213845b08be0bc40658ed48067000401a8939004e2a7402e802102061154646918505b620dc01985bb0ae214142ff8c09180e302c6ac8e7d1c5a383c0248a7714ea26cc4fb801307b2245421184f08027009c76089f913f601740009185106e0b6c8a8801320461dcc22b8f411672063c598801d01d1004e02e8001230a0b6c8a8810300c6) (q (ReplayFast.packedGroup 6 0x462110c1db0445086e7db87f50352090a092c115024a45544248fed0dc621d432b8236800b39cc002812110ed07e60b58212823f17cc08b86ed0709045e2f980d7022e1bb408f41e18322074e3b98212823f2b044248b2b0efa347a08cc96d0441045e2f98117010208fc21980d903a60bd42818aa10b721bb45878e73181630347078a8d169e035c56b849b00e205d408c811f03c21f3407b88750ece084c68e8db883c308fc08b808103a62a8421982f501b2140c37685b9161e303406b8b4f093601c40ba811503c2047c08c8c0b151a1a7c6048d590b2a09f413c83b9031e347482991b31b71078656b8e730ab2392469e897d0dc6435c385825483a7045c04086ed043505b60fc8d3c822f17cc06b81170dda2b5c4af81591ce61b9432a86670365045e37680d703c22a8417a823f15ae291c2dd8b0f181a2d3c6058a8d0d3e301c7168e7d18123cec6ac850301b2257c12b856d1a7a239c139879703a605b408e811706ea14ac184830b04a62e9467a8cc914da352c13241d381b23f1c036806703a61f3403d887507aa205c07982ba83a7244413e8279160603cc0e983cf110a0c1c4d78f5913c509ce17a80d91f92347c08a88610cce14c2132cbbb0cf609e41d082330556074c503825b884235e212bcdb71c91078656b82e308c2176475781e115f621f212acdc70366293c3e28860847f035c6c3423b8ada08ec300860509da0efc29b85351b2209e211dc4f90ad2181211bc6d510c108963cb8f7a84432b04106421f8caa195c36a8861036508364248d2b1b7e083210dcadb1ce647f410cc87b0fe62182106c861008e19540d9400189460002104c4a90001080e1e6800083ef0b0400041f19f8200020f7c365000107561de800083a734bc00041d183a200020e6c451000106f67bc800083731b3c00041b79fca00020dacec5000106be3668000832f1cfc0004171994e00020b7cf9b000105a6744800082cf1a6c000415d95ea0002089c1130001055e400800082ab20540004111822200020a7c16700010536746800082630e9c00040d981b2000206dc0db000104b6354800082171a8c00041098fd20002083c7e70001040e3ed8000820319e400040f78fae000207ac7d5000103c63e78000819f033c00040cd819a0002064c0c900010386070800081bf037c00040d581aa0002071c0e3000103a64b7800081cf1bac00040d78df20002063c6e9000103163f0800081831f8c00040bb924a000205cc917000102b648780008157244c00040a592160002051c91f00010266350800081171a9400040878d56000203dc6a7000101d6356800080bb1fb400040479a6e0002022c6410001010e4908000806b246c000403390561ecc53a4027a32a1242010c31d17322dc200dc2fb1e9900464038878801739cc1fa808b0b12154a002ce7302b20b52000c00b064e000456d88a5004d00060058009000200d4002893d00ba0c9c0138aa90022141c21a808700361e742bc897907fa007665b8cc119723cec70d8201151a44fc89e914709b634746b4401b801600840028011000206d4081846b0412062488d82f7017202dc35d84ad07ce18d41984011808e002c004805d1cca008404a807b08e20624061805d0af200d40138aa900160c9c043879d016a0004002893d026a00242e4861d085e20dc8048979196e330465a8cb91e76386c7108b151c5a2a341eb913d057a101c53a816f09923d02005c001006a001449e805d064e009c55b84390016006c281801d10062b0433180c7231604d42db90fb180e302c6068e750d3e2b142d883c5002216ac1a3838d03ea01bc89a4011864e002c00e8ac10042200c0818d3b213a3b440088a0d21a50076013801b0a0600d4005800508722adc000893d00ba0c9c019801d13a61cec02282df026a16dc87d8c071816303473e8e75151a2b1402185b1080e25e41aa833b122a3a041978cd508ae1c6422c404580ba01141788074808b0c9c019801d13a61cec02e8571004e006c2818035000a10e455b8001127a3b546058c0d1c1e1a7c562897906aa245403a84db008a018c7e1905302d622140ea820a808b00840198103003600040138035030204ec02281fe80eb008401981030036000401380351d86207c09d80458c6e06e2019c027006a006c010800508722adc000893d00ba1e7423d8979230a330416f911c803b01742b88027006a006c0058021000a10e455b8001127a040c00e82df026a16dc87d80a5180e302c6068e7d1cea2a345628043080e25e41aa833b122a221474086bd177a00cc0228833065e1dcc22b40458002001409a805d1c7e45441cf40338036002c0108001064e009c01a87971d8621dc4b980b9107e1a7200ec00b00420c9c4268877222e0074768401b864e006c00580328037006c01a805d000a000449e843905be16dc13180468087017416f8005000208cc4168d5e803701742b88021012a001401a8439004e2adc000893d064e4614021879d0036274c1c1897909fe330417880e68037008419380430f3a002c426805d0ae2001401a8439004e2adc000893d008a21dc3cb801385e2032c302400b800a00d421c8027156e000449e805d0b72004c00d8075106e0b7c09a90fb180e39f473a8e2d0cb6454471f8133078a01247718eb111ea002c042c333140d01d6193801b1006) (ReplayFast.packedGroup 6 0x7843fb40d982a21482020c0410485034e3de8860811b1a5412e401b81ae006a040ce7323ca35f4090806c8037006c6c340678f721ef4036405f93ee27e4343401b80be006c0408009022e141c03386ed0119020604082e2811b00242f980d305de2b8c06d80711ce647f41f6876710c21df43cf87b90f7a01b408a8fc716862a347ea406d8dc60b4414f86db02c9019e00d846d0dda39242f98ae28037006c6c3406584be302200dc6ed022e006c3ce856f0886036c2f98503011a34f447380d900ee18146048d591e7607bc1ea806500ba09e4079811d00ce10fa032c01b01b6110c08b856f0f3a140c2f986ed011a036403b860518123cec1ea838907ae0c2c0f78169181a2d3c605869f1c1e301c7168c3700be16ec4af8065202a260403680630f2e411c06d80dd0cea188c08783970e22099c31d8735001a058408882a4821f1c2c421857d0dba1f34075c67700e903763cb80ea80db05d4036837281b334f44af8e7302b21b8c37289050cb2199c1c389811ef5019603b80db00e23f244d1825316a2019415881c51c7627ec1c8825a811b140c376811700361e742b7844301b617cc02f80810b7239cc08f85fd1812302c79d869f076207bc1ea838d0e52018c0388d2d033e48646be828f044101b619a84168037361c3768117003615c417a805d01b217cc02f850308923b546048c0b181a356470d869f151a2d3c13e8279026201b40408ef1045e017c08b8d3d1faa239c38d8ea113be262c046817506e604545b5408d80ce3d62036ce7300da36dc4af81590dca196475b838680db39cc06c82f5022e01742b884491daa30246ac8279045a09f40c58c0b0d3e301c73a85030b7234f4473816b00c601c40368d2d00ce31c411582230a46070424684930d0617bc6b382d5022a0ffc77d82352009006e6c386ed00be006c0408db70b7601dc2f981170a0611245878c0b0d3e02340388d3d06e61dfc24c8335060a043c1f380dd1cd102364af8db70f2e069c82389c90b0a34f450b8499120e1a6471e81dc8037361c02f85f30dda086c2dc843703d2045c2818d3d12f6239c04682fb00e2006c6048c0b181a386c707869f151a2d3c15f8fc306e61dfc68e823718c21bb47398117169a21dc86b87cd022a065c0438174846f140c2af856b155e40141d78b4b062201920eec0d11bda134c20e408d9ce61e5c90c808d1afa0a24147851b1392076c0ee8c7084631c3c0f641a79b6e1e5c8238d3d09321d7c6ca83e5034e129c3c8421b9ce6257c0ac86e50caa199c6be408d9ce61e5c0cf8b4d011a216486b4203838601920cfc21b1afa21dc0ed84ff0446069c141852309a2107a032c20b1a7e084202fc11700ca017c00485f30192067c6c382e300e2141c3ce857905de017406c842d024613645a08b431ab23cec70d8e0f04f20ec40e8913d07c6178a0cfc0090c86177442683ed10c21ef43dd82d5083e2a2c092c0551c250326566846d1e95017e03280d9022e0bd42b885f315962dd4064812500be066c604864b1b0d066e3ce805d1ab23cec70d8ef1122212cc1ea81d1033600da02fc79d0ae20bd402e80d91dfa0fbc6048c0d1ab23cec70d8b4f04fa3bc41ea83d703a244f402f815f806e3e5c7834125822e03243ce85f315962dd403282f500ba0364092895d0bd608ec7308c0913ea386c0e841258be603245658b7500ca045c6c3811f8f3a15c417a805d01b2192c6048c0d1ab23cec70d8001169e09e40f781d11f920ee43d98b731c5503262f98acb16ea019408b857105ea017406c8d871daa30246038c0d1ab2386c73a8b4f01aa09e409880c9046208bc09185b71a7a05d4473806700da057a06acacb224903265ba81170ae20bd402e80d90a063b546048c0b1ab2386c34f827d02621bb411280711a7a239c0b5406580ca17cc035c6ed01a5019608b85f3159607a45ba807702321414064856f0c0a30246068b4f00be25746c380db023207a403b8fc90dda04540928fed0caa0e5a02fc0db0f3a3cec1eb83d51c3601dc09183b11f560e340ba8fc9065201940358cf5173a0c0418e84831316017c51f87a5006d032656591251596067c282807716ea045c09185b70dda006c2348c0b181a383c34f8a8d169e34f41f18fc309b60afc0ba837311ce032406a82031df6335c4c3845882331e5c814918a822f045c08c859b01ae08dc55f8d3d1416293c2f9880682331bb408f811901ae08dc55f8a311c9108de08c80d7022e02042f9815b900e2b5c5a2411981ae047c08b823f15262ae45508d87100e140c224918b168a449417d8071024a036c7e38b3f16862d3c73e8e0f0d3e30341f181190bf6056c2ac83db0ab6205c86d82bd05761c4c0e181c5046e2f7c11e8c4c8233047c11f8ab9022e2a4c4038b450dda046212acdb712be05641a74243840e084211fc5f301ae047c08b8d87100e2b5c281844923162d1417d80710dda095c06d81190036301c6058c0d1cfa38b4707869f169e0f8c7af8fc7024a08fc0e28d8313662f6c3b38773067e21d440b82b914e629dc47887b317ad08fe08b880701ae2b5c5a286ed04ae361c8c5807101b6047c17d84490232006c6068b4f1f8e049408e850318161a7c7af8e0f07c62a346038e2d1a7a14ac1b988e7036226bc4568a7113be278c53b87ab0e32194a11bc5030ab623aa08cc5a90b76))) (q (q (ReplayFast.packedGroup 6 0x89c02880531d7a3dd448286e081a31e64823814b01260b240a080d0823b2b8c0ac8009023a3fac31040b5830e257c09281010dc602cc0b740839ce605240ac83ed030a04040b780b30cd20a7a019c1490bb2053c2088185020202bc0b7402180420bf40418033048e3eca010c2fd016a052417d80b5005a08d404a82c300420894123cae711c50086014879d01c601742228a810b720bc479e8209181227e46ac8f3b1c3609f413c9179227e01ac51f8597048e226401042fd87d6361a05ac05d0052038c11a879d05fa172401682df085643ac05a8c09180e356479d8e1b1c5a09f41d8806b147e165c390801f11320c745ca8b9d1736304c6668b53198e251c0248f9d1e0d0bf604a82c285f706cc17bc0950201020e0d982f50106023c113813f03090bd60568101028a089a137c1d3024a0b0c0418226846b00a42b78579006708d413780ed044e023c0a28100805300cc70483eb005200cc704402981ce00a2176c095015900a617680ff0066015c01481490302052404082930d323662014c0290066015c17680ff05de01cc49d8439006a16e4065837685df08ec12d808f01590bb6039893b005210e401a85b90066015c17880cb1bb10ba61ef822f1ad5006e00d8e3085bb006c6e242cf8036135203ec01b00f90b2e00d8412805b006c01642c980361eba0efc01b03bd0a2e00d828a858f006c1f84019803600620f8c01b03e10b0e00d832c8583006c37f42b78036395a02bc01b00ad0ace00d86fa8563006c32242af803617d2156c01b0ec90aae00d87ee8357006c0d542a980361daa153c01b09dd07ae00d81ea84df006c13742a58036346a151c01b20c10a6600d9106852b006c882429380360bda148c01b14210a3e00d9062851b006c6f84289803639da141c01b1ac10a0600d867e84f7006c705417f803605fa13bc01b1bc109d600d8de884e7006c819426780364292132c01b21d901e600d807884b7006c7f7425780363fa2129c01b1919093e00d8ff28487006c79a4145803605120a1c01b028508fe00d8dfc8293006c0a441ff803607fa11ec01b1bed03e600d80f881ff006c07f423b8036119a11bc01b08a908d600d84708127006c0494095803602520bdc01b02f505f600d817c844f006c78542218036365a10dc01b1e19077600d8d8883a7006c22d41b3803611d20c0c01b0301061600d8184834f006c23541898036274209fc01b027d061e00d84628307006c72841798036272a0bac01b08dd056600d847682a3006c3c7414f8036117a0a5c01b0295051e00d81468277006c7954137803604da09cc01b027503be00d80ee821f006c0bc40ed803603b2044c01b0111040600d818681f7006c0c140ad8036062202cc03512f1015600d80931bf900ce00d802900662ba429f83eb0067006c0198765005200cc02a8ae703d101560148571003600cc0148765024601cc01a8ff5084e16e449d8503019617f2019c01b005200cc57483eb0a7d012e00d81388087070412740338036012c02180ff09de018c728811508de00a42dd9105012601cc04a82f7106e1414172894b086243ec04d861d180e302c73e8e751c5a383c6af85b1080a3b8c0198d5d1c52074a025c0430096006c23780930f2e13bc0c38e5701f6016402a86750446235439a8044809700a42b8805d0b760b7c28285ff1812386c0988c0b151a1a7c6ac8c0f008602b40a78d87086234f468e84db11ce043c06680df00963bec57789af06de2e544ef849f063d02b62b8805d0b760b7c28285ff1812386c0988c0b151a301c716883722e634741d480ad1af20404317870082030404465414f803611bc0ac4043808600a4573811f81ce3eca039c01b08aa0562021c01b00520b7c02e857115ce16ec021809323161e5c2b0887b127610e40dd88170f6e08246048c0702aa27dc4fc8e1b1c5a1c4c0988ea114ed010e00d8035005215c402e85bb05be14142ff8c0918162a346ac8d1d01ce089c0ba83688053006c021876507d600a2021c31b0053006c2358123003600a4235815102b100a600d846b0246053c00d800905b6047c2358ae31afe24ac02e802900fa361c1718d3d106e141c2e4813511ce23fc30e81a7018605d48178b7916fa05941198e2d151a010c03941a7803613bc1f384ad01123e020bac01b05b601740618e5700720bf20b2cb79170239f46818f15057905863e382d082b3006c76d812082a3006c00c82c68053006c23580290245045e0668d6a8053006c014855908d6045c174862114be0fa41f280fb06fe129c7c0414f80362b8403e879510fa21ec3db836102a9049600d914c8243006c8b140298036156423581210bb23abc092802907d62b7a092c01b0242156423585d91d5e04945728764824b047c571412380363fda090c559003611ac08f82e9023a35fc3108f77082a129c1f2411f8036039c163411d85d23aba08bc01b01ce01f2035c79d00d504462b78a9b1ec5043e02e857105f9036e55083711366350c60540d781ee3132005c027001503266b18a870fc901de16a8125083d011e3ca8abd109221d40d987f30caa236485a83ab1416011a038cadd1f7901ae2b783d68037006c06b8e088037045c00d8aad1556053c54a8aa900120b8c03b8d870a0e01c421981230192036c7e48b411686356479d8e0f0d3e3f0c7af806b07c6) (ReplayFast.packedGroup 6 0xa4036802f085616e400e894b0ade1e740738041016a30246038c0b1e76386c73a8e2d0d3e07bc02f8a3b147e04cc4fb89fb019e038c01c80a700e206d201cc0c3085616e427483371d0e100408a8038819f0074017894b00da16e4014842b02661e742b7805f03de35ac0b48d6d036a44d46bc86c5225502d6014806d005e10ac2dc856f1c6a17f2053cd07032e20c48b94071932a40ac038403987760604031836c805f007406380410072061c01080a701261e5c1298101028e06240a1802b005e460c11187610ce9029e02e802901c601b421e856f003a1e741788111083213d4604835d1ab23cec70d827904fa01ac1ea9147147e14ec0538721061648841d08bb718d619242448bf109c606dc41881cb0eda1d3a054c1d3028e0bda04ec1d30f2e094c2da82f680db0074063806d0072056400e809d00ba0064028409d8052010401c806d013a00740ac8ae31a7a239c0048e090a0e10a44a5879d015207a4071902d07fa2a042d480b51a0a2f241008b1507ae04141858063226a045408040b58052002401c815915c6010470480a903d240b42d4879d00da10a40718a810a0e007404e83fd1a7a239c4a59147147e413c89e8b47016a278c7038817059a0e040808d1300c6080408240b5805210a400e894b19ba339c66d8f3b162a38b489a86c5225d02a60148041007201b404e8ae31c1200744a5815900121e7441b8019023a172409a82db01c640b430e854302ca17dc25d8510813b38240ac85590af20474028408382b2131a036c041005200e4571815900120b8c0108e090bb240b202fc0cf071a0f52028c299027207fc14980f9015901066c3803981ce0072010c121053203e40c4401d80521e74010801d018a0fac028843d0ade01b40a4805f058e16e40418c091e76386c0f78a3b147e27dc4fd804102ba06bc148816907aa35b401c865903ae0e340da8b0300c212ec44288a906b50106014879d003a0314028856f00420fac21e806d00be052416385b90106302470d8a3f14763cec0f78c0f1ca6302c7078c071cea0bfc103850110d620845308041226a3a1c4ca89931e8101060f7809d015201a402040a999062cec09b40838bfa140c704405f80da00a4028856f004210f400e80c50f3a038c17c80831e7a30246078d591c36000472986510cc2081c02f886b16e220845f8408380da00a4028856f004210f400e83eb0f3a061c14782070a0215cc6048c0b1c362a343308fd480db00a4028856f004210f400e83eb018a1e7417388290b76068430082671812301c6078d591e76386c73e8e2d1ca607bc51d8a3f10d627dc4fd82070e3205740d783d502d235b40188291058e00e41c681ad1c1100c6488827d04f2482c6f28031025e36ca028c01d07d6031401080290f3a002410381df00fa0564139850701c615e41798149030a0404031816f013602bc05980b123ca1ec403684291502205c4358c7b190a356479d8e1b11ba080413c8169228e413c1088fc31c9a072c1d440318712061c0a5895f01e609c470c8ebd007222a4805401d803a008401480310562130402881491ce6050405a805f044a2604147405f8b72017401480e30ade10f43ce850105e217f46048d591e76386c13c91471c55014601882c1056600a400e856f004210f42dd805f025a042c083805d01ea115c0288235048e20d478183771bce058a02fc01d0b7600c41578c19056230ac014856f004210f43ce805f00a208d4123850706ee30246038e1b1476413c51f89f713f227ec4c58989200a138c0418aae80bf00a42b78021087a1e74071817705be30246ac8f3b186e386c488827d03de0f5c0e88a3f00be1c84185863100e900c600e80311ce602a43e6805d168a21dc57382a0815300c40a480210052007421e80a9127616e423d8263051e0bc414c40a9806239cc0a480210052007421e879d053e034490c822500aa2b9c0548cb712f224ac0a986e50f7202cc32a87110e6227c43c840a98052038c2b78021087a1e7479d8c371c3607bc1ea812b228e074451f89fb015201d438f8631227606da068c02901c615bc21e879d05e23d8c27a8c09181a356479d8e1b033a2b1413c83d502561abc2438979014e24cc1384031804200a400e843d0b7600c449d847b04c600ce16f8294806300740a58031025a041c02e80f51f662b9c06885bb005215bc010843d0f3a140417283772062098c6048c07181624cc79d8e1b1c1e05a409582b516a2331c22b81a3036e071c51b820b14b60822018c01d004200cc7d98ae7006203464f880d08063052c2dd80290ade008421e879d0a020b941bb82631812301c60589331e76386c34f8a3b147e27ec52d8209027a00c41ba8721061613ec4cd42098a0216ec2b7843d0f3a018c0c080c302d20f5c09591a106ce020e0e28b32806716ec014856f087a1e74071817705be302460682091ab23cec56289f713f6244409583d504c209c200ec009004200a43ce81df00fa038c2bc8033010639cc21a893b051a141c4bc903100390a365708d2481db061c129828d01da38f217dc149052a11ec23c8093052219640eb822300c217e42058464828305040f442c38caa19a46be429f9ce605240f4829515ce1e548238d7d0caa1b940a6840d1db9091e0a09014846b2b747da414193020a52028c1870296257c17a812501da)) (q (ReplayFast.packedGroup 6 0xa6c007879703520e62007c0891276009c017801d0b36201c07f829b03160a0c1168029086216ec172811b180e302c606835d1c5a2a34562804912f2033c052807b01160264053800f090a02843cf882f188e21844fa83990e6e2942050c01d1d4231347b08a70801f00a42dd80490142003c750882f1406311a053c7130ee62fcc1cc898510c21f2452840a1805216ec0138503003a29dc4ef882f0ca502260178021030e039c0178021030e109c0398029004e052c04482e50f2e024c06e908f009d022601380a3005e00a42818d5518163034707869f158a25e4495892d1266013c031829321ce14ac7af809b056a22145a88b030406024a027c1810222089a017c01d005e2b5c02781050efa45fa027c01d005e2b5c0298029004e291c2dd82df1aaa30246038f3b1cfa39d4716804f01c615b4044894b106e04d4758832314ea101432d874d11ea281c05d84b0811300bc00e8ad7005902160e2868280a7061c775404f803a05d41448eeb129620dc09a915114ea101432d8e3f11ea0212026c237028e39cc12d8125049e0adc029804f009a05840a6402f804e0074044802f01ce024c3cb8e5d0fe607346e3402f804e00a42258503003a16ec16f86031812302c6068d591e762a34562802f00e6038c2b680a302e604ac1ea8979056a24b44998cc7014203dc0848d4b17590286071867b122209c2017c0270052140c22582df0b76180c6068ac518162a346038e2d18123564044893b12f20124067807b014a021c05080a7135e00bc6bc827d18c61c6c3bc40a7805216ec02480270a0629dc4ef882f0e321752050c02905be009c281844b0b76180c6068ac5127625e404380a500f6033c6058a8d1812356400e8d5313c626bc0178c1304fa330c25087211339022601380290896140c00e82f10112029c071856d0146181427a8c09181630346ac8f3b1c1e2a34562812b01ce25e415a81491ce624ac4968cc70dca19546e388770ece354c6a580a0814f022401482f1004e112c281801d024601cc49d85b90c06039c6048c0b181a0524739802d1ab2383c34f8a8d158a25e4067807b014a021c050876710ee29143f98dc70caa07348f2814d00c605f405f87270efd028601482f1004e140c00e8d5313c626bc079802f18261c140508cc3031e2672044c02905e2009c2258503003a35546048c0b181a356479d8a8d158a3474073808901c615b40518173025625e415a892d198e029c3b9899d08ae277c07b867b001d029e013802908960bc46aa8c0d158a028c4bc80e318123cec2b6812b056a331c0b9850318162a3468e8d59003a036c6a98d4b0a210226013802908960bc46aa8c0b0d3e140c0998773014e24ac49d82370242018c149808906e60e9428f40a7804e00a4281844b05e235546058a8d1a3a30345628c071c5a16ec00e8979019e029c0528a7713be29c441780f48267009c014844b05e235546058a8d0d3e383c28180db1aa6278c4d780a7125624b449d844b0a060484031877f04220dcc44c81c3036104860a581eb056e04464b981bc814f009c014844b05e235546068ac5181235644bc80cf00f60294043802f1dde03ca014c029014e007456c815921bd029e1f580298012009c00e8adb014e05640148593100e3e144bf84d1081d00a6053801d0052042e56d81050efa211c1f641059b8e2cac491887c8053029c0ac801d15b635fc495800905b600a407180270a0e064c1718d3d106e04d40f88429023a1724473861d0646018c33985592086041443e84bb17561f34083cd590a21029e00e8adb011b039c016cd1f10c21fcc7d84029803a05b41f581a70246069c00e859115b61884004802712fe1344293848d0bee01ca013cd8701ce029c00e802707d6373a013c3eb014e00a40a4801d1ce6009c6e39218804f0c0c0ed802709fd00a61f580ad005a00a4053801d1ce6201c43b8149010202344304029805216e421780a312760bc40658324815b08ec14540a79b0e0fac05680a7003a201c3cb887701ce1e5c1818295208e210c1c183c2814f0fac08380a3014e0b940568029127610e42e4801d1b42032c08d4107815a03e607f823b05d902b6014893b014e10e405680a3019643aa056c0ad0476039c12b40ad91c6029c01480ad087224ec2e482df0236303456280a312f102b6056882f0052029c21c893b0b920b7c08d8c0d158a033c6038e2d0092302c5468c091ab2141400e825d12f2239c03d808701e629c44f189df0ee603d63298c4d090a3d82079c02f1dea3a82068c0fb016b196415b40ad847600a405384391276172416f811b181a2b140678c071c5a012473a8e7d1812356475880ad0f4e29d44d980b5022a04a404a80fb0cda030c4bc807b014a00bc13e40cf817225e205ac407080a0d2c47a8194814f029c6c340ad825e1c8a053c0e7005900a66c383eb005101c60e1820e80db3694457404181c60f22014c01d0052074c01cc0e905ed00be2ae8569001d00a656b8958803b0074063802900da00bc21585b9003a252c2b7879d00721f3402080e7025a029c6048c0718163cec73a8e2d151a017c0b48fab026606d403887951d4d029e020803900ba00a4036802f085616e42b785fd016a139c280912308f6024c14c85b5015901c63e6806d005e16e400e894b09da26cc5388a77144241cc3b389e08073) (ReplayFast.packedGroup 6 0x262480f4083800615bc3ce842b155a017416f90eb01c630241f78d591e76386c13e8ef1076201ac0e8904f0b2e007c18e8a0915f22e5203bc2e51e99019e001856f05be019a029c003000a014c523806d00ee3d2a03ec0030ade140c2db8aad0bfa302479d805f03de301c73a8e1b1ab2017416f80e303a2413c1f781fb076244d4504812f15ed01de00180050b6e291c556805919820d740dd8377023101b60018005155a00842b882df1daa30246068ac500b20354033c0e30335014e02980671b0e001408f842b0b6e144a033c005155a361c07c8061887200d40f140538072361a01ec003012a088405a81dc805f000c2ee884d159e190c008887b1b8e1d5c3aa8214805b000c2ed814f1d5d00a600185dd109a2b3c004864310f61c9400e81550e221d5c3aa8e5b1c4d007600187bd0f7601dc708400580062b3c00281591e95001607380048033000c701877d1c223a2c45f89ce800b000c567802d00062b3c424887b10f2002403e88610efa0524033400380060014550802e800b007400c803d000a252c014403d803a0064495800315262a740ac8d7e803b000c5498aa7153e2a64551803b0595006600c8e0901ce0072014c003152600a454b8082803300f4029801d00062a740308429154200242838159152a2a4c0858837026a047400c81f10ab2410c16d80e300c60a4c33984bb0646026c43e81f50f9a371c5d5873b020d01860018aa1153a2a540b6405380062a745498052807b000c54e8d86803b000c00e8005005f2a94704401d80062a4c54e8aa102b23922002c01d000609cc54b8004803b000c5538003153e2a8c1394003803a000c0738e0880532b540a780291eee163428b402995aa0c3c4bf401d803a000c1b14027871e02ac1ea401d803a000c569802c801f15a41e3400785be15741a1400595aa0fe2001c005018e003c017814900060214013801d000e024c02a82a9052219640308029096e0d6c4c184d304fd00a644589570379001e017800f055a052401480850b72009c21880050a06081c17f837b1812302c79d8e0f151a026440b8821014e022c01e89e513c612844c789af000d00f60138029005e02140a48005086216e417f837b1816026440b80a70116206c4108a8d1c1e302479d82070a0627944f189af007a1c844c68006807b00a401380850862140c00e806d0ca60e2c05d8680800f00f41098b5700de01a462880070156017a045c0050132206c4108029004e021421885b905fe0dec6058a8d1c1e081c01785030116215c5ae8b6d0079029e25d86830382039204cc029000a009c04284310b720bfc1bd8c0f1ca6301c7168c091e76302c103809910d604b403d80a707ae07bc1ea805f170a0c2c183838b071e072434140a7800a03c40818029004e021421885b905fe0dec6058a8d040e140c06d808a800700140638029000a0be40608027010a10c42dc837b180e38b46048f3b1ab2302c007802f014e057402a82ad018615b413c827d0316000c3b388650ed21dbc1158c710446026429181c109261a0c5c280ab01763a0471d823908ad000e0148005004e021421885b905f20dec6048d59005e003c0608c0f1ca6029c156856d00aa030c13c822d04fa05246058a8d0a0621ac7a88817104208f416881c103b21a0c2f7852d0332000c3c28b92814f00bc0a48029000a0be40608027010a10c42dc837b181e394c6058a8d18123cec6ac800f0a06081c4358f51014e038c2b682790ca222bc25e8e2b015602ec07989e2814f05d4144897b0436090c04fc66b056e03ea044c05505f603fa042c02f028e003c0c3808501260402042c005005e003c0c38051018200a4788801d028e009c2818207018e257c69e90d70e26021415680e30ada15cc6048c0b181e356479d869f151a394c020916b172634747a8830b0ca5021621e8d290bca0952017c02700520014017828518162a3404485bb001e027c0128503018e021405b901d000a0b9c0138029005e0a146078e531052003c01285bb013e02240638085016e21ac03d80f10206099c0538093035e301c716809918162a346048f3b017d021605380290b760014414802f004e0a146038e2d0132303c7298c0b151a302479d82e7010a081c435810301e204b403d80bf81162e1205bc7670126099c72482c90cea25f446a86e50a62448402240a7804e001400780a1804a05d43034099928e3ac2045c0270052140c2b3855b00d902260028027001e009441482e7005216ec00e80c1005e10c41428c09180e303c0638d591e7638b4729828910d6038c2b682070ed21dbc33d82e104fa31343848cf516aa3c1c1eb80ab0176281c7508a72805f0014013800f004a014a007c3eb000b0074017800f000a056a025c223027638f2002c00f003a00bc4038029004e0144002847b01fe0a0c126824910c20a4c43b82c503010016013802f003a201c00780e70009010e4308871049a0b52002c14700a239cc90c8005010221dc2068861009e1a5c149400f8052022422e8027086216ec00e802f100e003c56b918b1f6621f443c852905ca046c4a58837026a218460387c11cfa39d47168a4f053a101c3d380431b79003e0078029004e0224017847b0093039c14a400f811200bc00e80ff0b36003c56b817503060a24153804b016e3efa007c0e7005e00742cd880701fe)))) (q (q (ReplayFast.packedGroup 6 0x141c03182db156e43ec605869f09b6301c73e8c091c36004c0738849125604b406f80cd0262378c01f81151fda195432b83fb1119023e00180190896011c283806305b62adc87d8c0b0d3e136c7078c071cfa30246ac801301ce16dc4988937219a309c63a803d0c9e023c0378d6b05d204a413c80f70971023e28384db007a0b6c0b581e107c6035c13e40638006004c023801901ce21242258ab70a0e24ac03185a90136023c029409b846e036464582b7052607aa031c0470032039c2258ab706ee302c34f8063011f000c6048849002624ac0a586e304422adc0338ac1043d018e009892b0296112c283823700c60dcc19a8ebd074a0a4c090406380c6023a048c2db04d600f403481ce807b037c08b40198006004c49580e700322b3c16740198006039c0238013156e141401e84390b6e01dc6048c0718163cec61b8e7d151a024405180e30ada0f541eb83f7003235b444d8313062a2794377876d0ee603f43d480f700e900660018047007a02440418ac1156e16dc21c807718123cec05180e30ada0f5c7d4805f1816383c6ac850501ce0b6c0098473219a2e7c00c87670eda1dcc6b88c4d0f9a3bba048c0e70159023e0018013125603447f6403d8006011c2828ab701ce2124009892b02960884371803d088a014c60480950caa195c03381dd07f62b040554047811e000c04880e7008d024600182db158e004c495803500ba039c42482cf156215c4471844b0a023d8c6048c071816386c73e869f147e28ec47489f51d162a1c2d48091126e17b4296809b014e33c450482330f5629540f982b8814f321c4ca88990e1a122204dc375057e226424f81fc8123000c009892b158e0b3c558806700e5004e0018013013501fe00189f3138e0242009c01300fe3822047c003158e023a03fc00300262b1c03f879901ce0baa03fc01301ce01fc0018ac71f6901fe00180e700fe0014009804705ca112c55880350ae2079a04dc84d00262b1c692408f9b621e4c1cb90db1a410236073826e80ff004c4714059822a0aea029c2df1e25004e001801300a32b0401cc003011a085c052401985ca408c00b8d6b063a070c25f4013800600e4002801300321e5c0498053109a21ec43b8acb00b20144021819f18e211ec4e44059955a109c02c8cc106ba024c28185710bfa16a403f847b01ce052411f82d703ae0ada03fc0030126051c0c082d501ce02bc315897302e1014e001801901260014009803900a60464565807f08f603fc0c080e7010f000c08c8acb01261e5c8238145039a081203fc003000a00e4009801900a60464565807d81ce000c04980dd0441014e556842701163034562805902ea061c3ce807c8033000c00c805303d22b2c01c80050026010c23d80ff155a109c02c8cc106ba140c03f85fd0b52039c040c00302920944149818080ff000c0f48acb000a039c001855903d221340a4808103020a4c128824907ea1a5c53d82971ba61d847f64043800621342f5814700860b54124829280a7000c00c8013000a2ab401c842705ca014c6048c07181a3cec70d8e75158a01645658175030e3ecc052879d0ade07bc2db81350f9a04c489a4053955a43ec32582368033000c00280130a522ab401c84270ae201741788ed5181230346ac8e1b158a01645658175030e1e742d180e30082074403e8a3f033a27d442689850976029443d825f238a0062009c0390026014c030c38300061e5c04a8229045606a40d290db10ee0e5c3b080ba80a700e40d98035000a2ab421380cb00a600142828013007208ec2b781b3012a2ab421385fd0b52026c021c00303d221340c082d70086089c0f28d7c80a7001401c823b0366074c21385b70a1d007e00b801f0425004e0018039036608ec04a81d3000a109c041884d00261e5c43d887700a6471453d8a790a3206ac25a8181016602c4483825c80a7000c04a81b300a619d412e838311a20b4c03f822b0cbe1cc40a4896121ad014e396815501ce1ef416e40138ade00d455685050025014600184dd034a07fa024c0ef04f500e6001803900a62b045658a93000a01440918571088a029c02c8cc106ba3b5417880e7051d00e6001805315960124001805315962b04549800500c200e2036c44b1dad019e22280668073000c0298acb0072000c0298acb15820014225806c80a7000c0298087109a023610c80a48037000c0a385eb011e006c11380ff06a2465c20d89630769021e0018f4b011a014c05f8087100e02960019038810f00142db844b156e140c16f90fb1812301c6058c0d1ab239d434f8ac501aa136c067897901a60294043807b000e003c802840708020dcc094806f021902fe0108053017e03560018797043a462a05fc00505be023455b80bf01a7112c051856d03cd02fe001808d00a6039c0ab80e9109208844b686570caa0e1c37183fb074a1b540b3408d8006014c04681508177236c0228674811b014c04640ab8daa02cc0b34053800a014c05580bf1dd610c4001884d10f21f3443d8aad03d2048c05d879710c215c43ce85a301c6302429482f1003a030e70d91c5147e261412f40bf800a2ab4225805919820d7405dc003109a07a443d8ed705e21e5a05bc003109a21ec06988788157361c02980a785ee026e07381488133000c20e8a891c6e0e8c836408b85be3b5a042ca3f1476) (q (ReplayFast.packedGroup 6 0x15bc215801f05be038c1f7802d00522ab40458c091ab23cec70d8ef104fa01ac1ea913d02be28ea014c003005a002c00c801f01c6001416f80110856001c56580d50ade1e742db90170f9a004c3cc802910f6252409a8817108a20fc86d902f0e261cbc398822f00fe139c2fd8c09180e356479d8e7d04fa05a40f78497170900b60018019003e002c008800715960354002808311bd007e00180071596046200cc01f0032000c0038acb014a0e5c422877d10f50066001800b000a15bc3ce8011085616dc172801301c6017400b83ef0832006428085fb1812301c6058d591e7639f4778804104fa244401383d507ae064431c83f307ee0c2c15e910f01fa1d145ed809b17bd006602e879d0af20b6c214841901c604d44a489430b6e14042fd8c09180e356479d8e7d1de2010413e891107aa0f5c5c286ef032218e41f9830b221e2cca00bc003000e2b2c009892b036635fa008c003000e2b2c009892b001b061c6bf400b8006001c5658013125605d46bf40078026001c004800d002224f40a480170032002c23d80790545002e0018019001a004c008893d0292213400383030016075c1484019802e004c0068011127a001c004801908f60a3a00cc003000e00440068013127a24ac13280170f2e0524181823f020202cc089802b070608aa00bc003000e004c008893d125600340a48fed016a0152008c003001a21342f5814705aa004c4958011002e039c13287c7017a25cc0b34017801a02a2008c003001a21342f5814705aa2b1c6a8400d800e0024009800d127a24c421c85b704d2005c01a80110ade00a4016850308f617f46048d591e7630dc70d81ef00be0a5401980e3003204ac77885e6805b001c009800d127a00a400b80110012020c181806105e900a60018849158e127200bc00315820352008c013001a24f400382570476015c0048269125600440498087009d004601a8503087224c416f8ed700ba15c46048c0b1ab2386c34f8a3f0262262c23990cd173e004419c9005007a12ca008c37306de005c18f400d800e01f4003800900e6111416f800d156e007c0338c0900a601b4273809c801b000c003800900e61114563879901aa462c43d826900ce211441f90db18121cbc398805309ce01fa003c007001a003e014802e801b000c00380131256003449e81491fda003c00882950cb211ec113809503010046001800f002624ac003800d127a05247f6884d01fe0b0c0c0400f8006001c009800d127a003c2828ab71256099433b81491fda10e442682f1002215b43028c091ab230dc70d801f00ba45e400c401f8006014200cc0e30146017489e8075209e18c460e90cc8023052432a8659056e060414980bd1d49003e0018013125609942678db10f721e2a006c0070086000c003800d0a0a2adc42681470bd60b5411682f1001e038c222856d0c0a02dc6048ac11ab2017413c400f8006001c42685eb028e0b5c16a80131256013411b85631c323b2c1d184df00b608c412c400d800621342f5814705ae0b54009892b158e398471b87c90aaa2714709878b0e2200341a282590f25001e00180131256001c0078acf002224f44248faf10f20e5c3aa875303720a1c6b140118006176c0a7802d0c3e163c6fa858109a6135c21d400f800e003c0738011003211ec14a40198006003c02380110026039c424800712560a547d98ac100321d9c43b9047072e19540e6817b1fd9006600182e5156e43ec6058a8d0d3e383c2db8931126e112c2828d93235a27944f1847318a226245cf8b55199e07e403781a3063e083c38681c7138500460738047001e001c001822102962124009892b0586013a007c003000e004c007893d1092006400f856f1582004200fc003000e004c007893d0032028c0238ab7087216dc03b8c091c363cec4988fb31582007c67a90cd209e0c040968faa803f000c009800f127a001c21c8047156e0b9400c80a31f662b042db807718162a347078c071cfa302470d8f3b0a0a00fc4f2898708e62e7c00f403f80063ecc5608849002624ac3b3876d0ee621dc62687cd072e28ec32a87ab0f6601647f6401f93ca262c4c4803f07ae007c18e403f96a603840fb81a300e1006607f82ee801f0234003c003008e004c49582db0032001c567826d005a176c0a7861f094a149c24784d309ae3ff40938a8912060ed404c8590800f011c00c850705b6004c55b844b01ce018c49b90fb1812301c6058d590d3e2a3426d800f011e00fc0718006811f000c02380190a0e2adc00980e71092018c16d90fb18162a34007844b0d3e136c7078c09186e356460385b7126e24ac2ae85690ae22b04106808f17be2f646d28c270122333c239864f0172029c3838705138607544ef889700e9029e0018c751cfa141c16d80a700de35ac17481290971029e16d81e10a95023e00185b70976071419b85ed17b6283c6b2403f808e00642838ab70026039c03182db21f6302c546800f08961a7c26d8c091ab2301c49b808f007e001e0558006801f000c424801312561f3402e8ac11ae21d9c05340078b6e141c16d800f04fa09e40038bdf046608bc0e283371b7226dc5ed40ab8006212428380131256309c327809b0f9a017407b8109158231346b8876d014f21844f18a0d1ac9026e16d827d04f20634174403f8006223c00c844b008e) (ReplayFast.packedGroup 5 0x2afa037c00b18e101b6005822a80d7002c04940698006358a033c01700063d22032c003150d018e2f6800880c3005c09f405f8006054202ecc450009016e3b4800480b3000c50540578ede0012029c8230009014600581a4809f2194002404d800a0be4004404b85ce0012024c56d0011011e21580088087005c32a40418a06002201fc0c5000900f606080048077005c370403990d6001201ac5b7001100ce00b86e2805f15bc004402d802e0a52014c009000a000c55c8084803700140048ab9087a3b4a00cc003001617ac0a3817f046e09dc02482d6801b002c1548019001a088a00cc00b03521c2c1548f19009500360058003034a0d5c0ff868e80130024005c003001a002c00b885b0292001c0ac8f490cd60402005c00500060034005801710b605241f5905d1e92089c32a8081030217a414981ed07e9002e0028017001615c42b683eb00062afc0bc400b800600140098ab9002e0304005850105fe003410380070032038c21e86051812302c6078d59151a394c328827910d61eb426140198006003482e814910b63d240ba809e8023000c0e981470bd60b54124824b00350036002820705ce003c003803b0026141455c800b087a009400690fb1812302c79d8e1b1c1e2a340088019103a208c00e856f003f00143ce81bf03de017c581401d8006001401d8ab91a7a23544f18a0b135a0d0200cc0050016001c01d80130a0a2ae4173800d21f6302c7078011181e394c6038e7d0b6e003c103886b0206030407880190ab6007c42b8c4d038e0f8c00e904a803f0014003803b001e00642ad80131572002c173800d21f6303c729820710d603c406085051816383c0088c071cfa16dc0e28d83057a007615c806f025233a200cc0050016001c01d8013157200342db800f087a0b9c87d8c0f1ca6081c435807b01e20304081812d0a0a302c7078011180e39f46048f3b003207bc1ea805f16e618e41c58245057100360028003000e005c6e6800b004a003200cc42b0bf6302479d805f03de378a00bc0c70009004e1b1800480230014173820700d20b62007c0050016001c050400b9b0e001e1f580058006004c495800715960014426887910f6002c56880970f321eec064400b8006001c56580390006001c0028acb03d2000c0038005001e006455680170a52002c2b7879d002210ac565884d10f221ec39287cd05e2038c2d181551dae00740618c088033000c0058007000a003c2b7879d002e1404008842b1596213443c87cd10f6004c4958fbd0f160bc407185a3003a1eec2d491c51ac617ec4f589e900c9001600180071596001400c901701aa1f34008800b0f3a))) (q (q (ReplayFast.packedGroup 4 0xb40d98025012630246038c0b1e7630dc70d8e75151a005c00e879d147628fc4fa8989005e1d9c04680390f3e0214029807517e2007c032806319e204bc29680031cdd00be009802d03660104012807d00d602b433a8623114200bc050808f035e03ac01d402f809e46e4052401d8026012c01681b30126302c5468041004a008c3b3801d0071008e0358d3d00b2235401681b3004a00d40568675005e0284047804503021c2c40687330046294a017c07d102e01d4033806500c615340478dbd0155005e03e806b0ab200bc46a8d3d00b2292c527872f1a82025c4d484ab00d9002604180088017002c00b8089001100c60058009002e00c2058c00b002e03b2057c01705e90156005801700a900de00b80d88003002c0004005800a002c1204003800600da056c00b002e0b22055c00b0555029e1708004814b0d0400240a3802e14c2050c1a10009027e00582a4804b0094002409d8016005c147409b80161e1204cc00b00060a02011c00b0045025e00580170da10256005801704e9024e0028285001102468758008811f005c133408d80163292045c01700064172043d0fb001102160018017109d020600b865880ff005c32b407d802e44ca03dc003002e25b203cc003002e216a03bc0030bd501d66f7800480e7005c0a440718006) (ReplayFast.packedGroup 3 0x254023807900e601f4019806700260134024806b013a0154021807f036602cc00d8113181200ac00089811a7a199c02c806f139e01a2007c06b01160a42001c0070006061c6c380251dd500260c380208007001c009804b000632141ae80871b0d000e0078013000e000c00a800900bd005600180e3008e01240488c091e76009c6ac80a7009609f4488867b18162a3434f8c071cfa386c00980070082009400b88d51a7a308c02c8015003a00e402b805b00ba115c1838e051bc5007602980a5013627ba00bc0e30092029c025867b00261e74098913d02d207bc1ea802900a600c2001c013000e01f4023804b006a)) (q (ReplayFast.packedGroup 2 0x1946de400f800a0004005800900fa0a44011808101460232000c03f0001002e01e800080071f34000c005000601e4000800f0162002c008400f80060004007807300f201dc16a822d0026013402480e304f23564604801b0151003e03b807b00f208dc00c8037052500060038003000201cc00740018006) (ReplayFast.packedGroup 1 0xd600040058003013202340064003800e0014001800b000201f402f800900e202bc01a800f00c2023c08780510142027c14d88170b3a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h36 h40 h80 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u100 := (R Z3907 u36 36)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2368,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z577,Z3115,Z577,Z577⟩,⟨Z1170,Z3601,Z1170,Z1170⟩,Z1630⟩,⟨⟨(R u100 Z176 100),(R u49 Z2491 49),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z703,Z3251,Z703,Z703⟩,⟨Z1253,Z3762,Z1253,Z1253⟩,(R Z1892 u33 33)⟩,⟨⟨Z288,(R u113 Z2724 113),Z288,Z288⟩,⟨Z797,Z3326,Z797,Z797⟩,⟨Z1411,Z3877,Z1411,Z1411⟩,(R u40 (R Z2056 u36 36) 40)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u116 Z2884 116),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u116 Z1031 116),Z3456,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1529,Z2256⟩⟩,⟨⟨⟨Z61,Z2388,Z61,Z61⟩,⟨(R Z612 u80 80),Z3164,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1198,Z3644,Z1198,Z1198⟩,(R Z1658 u80 80)⟩,⟨⟨(R u1 Z200 1),(R u116 (R u113 Z2551 113) 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z728,Z3271,Z728,Z728⟩,⟨(R u25 Z1298 25),Z3789,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R u40 Z1927 40)⟩,⟨⟨Z307,Z2751,Z307,Z307⟩,⟨Z920,Z3352,Z920,Z920⟩,⟨Z1440,Z3903,Z1440,Z1440⟩,(R u41 Z2127 41)⟩,⟨⟨(R Z483 u9 9),Z2985,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1068 u17 17),Z3500,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1549,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2412,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z639 u9 9),Z3188,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1214,Z3692,Z1214,Z1214⟩,(R Z1763 u97 97)⟩,⟨⟨Z244,(R u113 Z2613 113),Z244,Z244⟩,⟨Z761,Z3293,Z761,Z761⟩,⟨(R u25 Z1345 25),Z3832,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1977⟩,⟨⟨Z331,Z2802,Z331,Z331⟩,⟨Z946,Z3393,Z946,Z946⟩,Z1471,(R u41 Z2173 41)⟩,⟨⟨Z512,(R Z3023 u57 57),Z512,Z512⟩,⟨Z1104,Z3528,Z1104,Z1104⟩,Z1569,(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z139,Z2435,Z139,Z139⟩,⟨Z677,Z3225,Z677,Z677⟩,⟨Z1236,Z3729,Z1236,Z1236⟩,(R u100 Z1846 100)⟩,⟨⟨Z266,(R u116 (R u100 Z2673 100) 116),Z266,Z266⟩,⟨Z781,Z3309,Z781,Z781⟩,⟨(R u89 Z1382 89),Z3861,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z2026 u104 104)⟩,⟨⟨Z350,Z2827,Z350,Z350⟩,⟨(R Z988 u81 81),Z3432,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1508,(R u105 Z2211 105)⟩,⟨⟨Z548,Z3075,Z548,Z548⟩,⟨Z1138,Z3561,Z1138,Z1138⟩,Z1594,Z2343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z581,(R Z3131 u57 57),Z581,Z581⟩,⟨Z1177,Z3615,Z1177,Z1177⟩,Z1636⟩,⟨⟨(R u100 Z180 100),(R u113 Z2507 113),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z707,Z3259,Z707,Z707⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3767,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1899⟩,⟨⟨Z292,Z2736,Z292,Z292⟩,⟨Z895,Z3331,Z895,Z895⟩,⟨Z1425,Z3881,Z1425,Z1425⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2958,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1042,Z3463,Z1042,Z1042⟩,Z1537,(R u100 Z2260 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z616 u80 80),Z3168,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1202,Z3651,Z1202,Z1202⟩,Z1732⟩,⟨⟨(R u1 Z213 1),Z2575,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z738,Z3275,Z738,Z738⟩,⟨(R u89 Z1317 89),Z3806,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R u40 Z1939 40)⟩,⟨⟨Z314,Z2759,Z314,Z314⟩,⟨Z927,Z3359,Z927,Z927⟩,⟨Z1445,Z3910,Z1445,Z1445⟩,(R u105 Z2146 105)⟩,⟨⟨Z498,(R Z2996 u121 121),Z498,Z498⟩,⟨Z1076,Z3508,Z1076,Z1076⟩,Z1553,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2416,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,(R Z3205 u118 118),Z646,Z646⟩,⟨Z1218,Z3701,Z1218,Z1218⟩,Z1784⟩,⟨⟨Z251,(R u116 Z2659 116),Z251,Z251⟩,⟨Z768,Z3297,Z768,Z768⟩,⟨(R u25 Z1355 25),Z3848,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2003⟩,⟨⟨Z335,Z2806,Z335,Z335⟩,⟨Z956,Z3399,Z956,Z956⟩,(R u89 Z1480 89),(R u41 Z2183 41)⟩,⟨⟨Z520,Z3035,Z520,Z520⟩,⟨Z1113,Z3534,Z1113,Z1113⟩,Z1573,(R u105 Z2321 105)⟩⟩,⟨⟨⟨Z149,(R u40 Z2449 40),Z149,Z149⟩,⟨Z681,Z3229,Z681,Z681⟩,⟨Z1240,Z3735,Z1240,Z1240⟩,(R u100 Z1853 100)⟩,⟨⟨Z270,(R u49 Z2682 49),Z270,Z270⟩,⟨Z785,Z3313,Z785,Z785⟩,⟨Z1399,Z3865,Z1399,Z1399⟩,(R u40 Z2032 40)⟩,⟨⟨Z354,Z2831,Z354,Z354⟩,⟨Z997,Z3437,Z997,Z997⟩,Z1512,Z2229⟩,⟨⟨(R Z559 u73 73),Z3081,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R Z1145 u118 118),Z3570,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1598,Z2347⟩⟩⟩,⟨⟨⟨⟨Z35,Z2376,Z35,Z35⟩,⟨Z590,Z3140,Z590,Z590⟩,⟨Z1187,Z3619,Z1187,Z1187⟩,Z1645⟩,⟨⟨Z184,(R u49 Z2527 49),Z184,Z184⟩,⟨(R Z718 u80 80),Z3263,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3774,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1906⟩,⟨⟨Z296,Z2743,Z296,Z296⟩,⟨Z899,Z3336,Z899,Z899⟩,⟨Z1430,Z3885,Z1430,Z1430⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z472,Z2962,Z472,Z472⟩,⟨Z1051,Z3469,Z1051,Z1051⟩,Z1541,(R u100 Z2264 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2399,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z621,Z3177,Z621,Z621⟩,⟨Z1206,Z3666,Z1206,Z1206⟩,(R (R Z1736 u33 33) u36 36)⟩,⟨⟨(R u65 Z226 65),(R u49 Z2590 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z742,Z3279,Z742,Z742⟩,⟨(R u89 Z1321 89),Z3820,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1957⟩,⟨⟨Z318,Z2791,Z318,Z318⟩,⟨(R Z933 u81 81),Z3366,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u25 Z1453 25),Z3916,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R u105 Z2150 105)⟩,⟨⟨Z502,Z3005,Z502,Z502⟩,⟨Z1083,Z3514,Z1083,Z1083⟩,Z1558,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2423,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z658,(R Z3209 u118 118),Z658,Z658⟩,⟨Z1228,Z3708,Z1228,Z1228⟩,(R (R Z1789 u33 33) u36 36)⟩,⟨⟨Z258,(R u116 (R u100 Z2664 100) 116),Z258,Z258⟩,⟨(R Z772 u80 80),Z3301,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u89 Z1368 89),Z3853,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2017⟩,⟨⟨Z342,Z2816,Z342,Z342⟩,⟨Z968,Z3417,Z968,Z968⟩,(R u89 Z1490 89),(R u105 Z2197 105)⟩,⟨⟨Z531,(R Z3051 u121 121),Z531,Z531⟩,⟨Z1117,Z3540,Z1117,Z1117⟩,Z1583,Z2332⟩⟩,⟨⟨⟨Z158,Z2467,Z158,Z158⟩,⟨Z691,Z3233,Z691,Z691⟩,⟨Z1244,Z3752,Z1244,Z1244⟩,(R u116 (R u100 Z1860 100) 116)⟩,⟨⟨Z277,(R u49 Z2692 49),Z277,Z277⟩,⟨Z789,Z3318,Z789,Z789⟩,⟨Z1403,Z3869,Z1403,Z1403⟩,(R u40 Z2039 40)⟩,⟨⟨Z367,Z2839,Z367,Z367⟩,⟨(R Z1012 u52 52),Z3445,(R Z1012 u52 52),(R Z1012 u52 52)⟩,Z1516,Z2236⟩,⟨⟨Z565,(R u116 Z3096 116),Z565,Z565⟩,⟨Z1160,Z3578,Z1160,Z1160⟩,Z1602,Z2357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z599,(R Z3156 u121 121),Z599,Z599⟩,⟨Z1192,Z3635,Z1192,Z1192⟩,Z1654⟩,⟨⟨Z188,(R u49 Z2531 49),Z188,Z188⟩,⟨Z722,Z3267,Z722,Z722⟩,⟨(R u25 Z1291 25),Z3780,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1913⟩,⟨⟨Z303,Z2747,Z303,Z303⟩,⟨(R Z904 u17 17),Z3341,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1434,Z3897,Z1434,Z1434⟩,(R u41 Z2120 41)⟩,⟨⟨Z478,Z2966,Z478,Z478⟩,⟨Z1058,Z3491,Z1058,Z1058⟩,Z1545,Z2268⟩⟩,⟨⟨⟨Z88,Z2403,Z88,Z88⟩,⟨Z628,Z3181,Z628,Z628⟩,⟨Z1210,Z3680,Z1210,Z1210⟩,(R u100 Z1752 100)⟩,⟨⟨(R u65 Z233 65),(R u116 (R u113 Z2603 113) 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z747,Z3283,Z747,Z747⟩,⟨Z1340,Z3828,Z1340,Z1340⟩,(R Z1972 u104 104)⟩,⟨⟨Z323,Z2795,Z323,Z323⟩,⟨Z942,Z3376,Z942,Z942⟩,(R u25 Z1460 25),Z2169⟩,⟨⟨(R Z507 u73 73),Z3016,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1095,Z3522,Z1095,Z1095⟩,Z1562,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2427,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z669 u73 73),Z3221,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1232,Z3716,Z1232,Z1232⟩,(R u100 Z1798 100)⟩,⟨⟨Z262,(R u116 (R u100 Z2668 100) 116),Z262,Z262⟩,⟨Z776,Z3305,Z776,Z776⟩,⟨(R u89 Z1378 89),Z3857,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2021⟩,⟨⟨Z346,Z2820,Z346,Z346⟩,⟨Z981,Z3425,Z981,Z981⟩,Z1500,(R u105 Z2207 105)⟩,⟨⟨Z544,Z3062,Z544,Z544⟩,⟨Z1122,Z3555,Z1122,Z1122⟩,Z1587,Z2339⟩⟩,⟨⟨⟨Z172,(R (R Z2485 u80 80) u104 104),Z172,Z172⟩,⟨Z695,Z3241,Z695,Z695⟩,⟨Z1248,Z3758,Z1248,Z1248⟩,Z1873⟩,⟨⟨Z284,Z2705,Z284,Z284⟩,⟨Z793,Z3322,Z793,Z793⟩,⟨Z1407,Z3873,Z1407,Z1407⟩,(R u40 Z2046 40)⟩,⟨⟨Z382,(R Z2862 u52 52),Z382,Z382⟩,⟨(R u116 Z1022 116),Z3451,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1520,(R Z2245 u36 36)⟩,⟨⟨Z573,Z3108,Z573,Z573⟩,⟨Z1165,Z3594,Z1165,Z1165⟩,Z1606,Z2364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2369,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z578,Z3121,Z578,Z578⟩,⟨Z1171,Z3608,Z1171,Z1171⟩,Z1631⟩,⟨⟨(R u100 Z177 100),(R u49 Z2495 49),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z704,Z3253,Z704,Z704⟩,⟨(R u25 Z1256 25),Z3763,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1894 u33 33)⟩,⟨⟨Z289,(R u113 Z2725 113),Z289,Z289⟩,⟨Z799,Z3327,Z799,Z799⟩,⟨Z1412,Z3878,Z1412,Z1412⟩,(R u41 Z2085 41)⟩,⟨⟨(R Z402 u104 104),(R (R Z2890 u104 104) u118 118),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u116 Z1033 116),Z3458,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1530,(R u100 Z2257 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2389,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z613 u80 80),Z3165,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1199,Z3645,Z1199,Z1199⟩,Z1712⟩,⟨⟨(R u1 Z205 1),(R u116 (R u113 Z2552 113) 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z735,Z3272,Z735,Z735⟩,⟨Z1314,Z3792,Z1314,Z1314⟩,(R u40 Z1935 40)⟩,⟨⟨Z308,Z2752,Z308,Z308⟩,⟨Z921,Z3353,Z921,Z921⟩,⟨Z1442,Z3904,Z1442,Z1442⟩,Z2143⟩,⟨⟨(R Z484 u9 9),Z2990,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1070,Z3503,Z1070,Z1070⟩,Z1550,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2413,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z640 u9 9),Z3194,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1215,Z3694,Z1215,Z1215⟩,Z1765⟩,⟨⟨Z247,(R u113 Z2614 113),Z247,Z247⟩,⟨Z763,Z3294,Z763,Z763⟩,⟨(R u25 Z1352 25),Z3842,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R u40 Z1985 40)⟩,⟨⟨Z332,Z2803,Z332,Z332⟩,⟨Z953,Z3394,Z953,Z953⟩,(R u89 Z1474 89),(R u41 Z2174 41)⟩,⟨⟨Z517,(R Z3025 u57 57),Z517,Z517⟩,⟨Z1105,Z3530,Z1105,Z1105⟩,Z1570,(R u105 Z2315 105)⟩⟩,⟨⟨⟨Z141,(R u40 Z2437 40),Z141,Z141⟩,⟨Z678,Z3226,Z678,Z678⟩,⟨Z1237,Z3730,Z1237,Z1237⟩,(R u116 (R u100 Z1847 100) 116)⟩,⟨⟨Z267,(R u116 (R u100 Z2674 100) 116),Z267,Z267⟩,⟨Z782,Z3310,Z782,Z782⟩,⟨(R u89 Z1383 89),Z3862,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2027 u104 104)⟩,⟨⟨Z351,Z2828,Z351,Z351⟩,⟨Z989,Z3433,Z989,Z989⟩,Z1509,(R u105 Z2212 105)⟩,⟨⟨Z555,(R Z3077 u52 52),Z555,Z555⟩,⟨Z1142,Z3564,Z1142,Z1142⟩,Z1595,Z2344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z586,Z3133,Z586,Z586⟩,⟨Z1179,Z3616,Z1179,Z1179⟩,Z1639⟩,⟨⟨Z181,(R u113 Z2511 113),Z181,Z181⟩,⟨Z714,Z3260,Z714,Z714⟩,⟨(R u89 Z1272 89),Z3769,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1900⟩,⟨⟨Z293,Z2737,Z293,Z293⟩,⟨Z896,Z3332,Z896,Z896⟩,⟨Z1426,Z3882,Z1426,Z1426⟩,(R u105 Z2101 105)⟩,⟨⟨Z459,Z2959,Z459,Z459⟩,⟨Z1044,Z3464,Z1044,Z1044⟩,Z1538,Z2261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2396,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z617 u80 80),Z3173,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1203,Z3661,Z1203,Z1203⟩,(R (R Z1733 u33 33) u36 36)⟩,⟨⟨Z218,(R u49 Z2586 49),Z218,Z218⟩,⟨Z739,Z3276,Z739,Z739⟩,⟨(R u89 Z1318 89),Z3813,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u40 Z1940 40)⟩,⟨⟨Z315,Z2787,Z315,Z315⟩,⟨Z928,Z3361,Z928,Z928⟩,⟨Z1446,Z3911,Z1446,Z1446⟩,(R u105 Z2147 105)⟩,⟨⟨Z499,(R Z2997 u121 121),Z499,Z499⟩,⟨Z1077,Z3509,Z1077,Z1077⟩,Z1555,(R u41 Z2288 41)⟩⟩,⟨⟨⟨Z113,Z2417,Z113,Z113⟩,⟨Z647,(R Z3206 u118 118),Z647,Z647⟩,⟨Z1219,Z3703,Z1219,Z1219⟩,(R (R Z1786 u33 33) u36 36)⟩,⟨⟨Z255,(R u116 (R u100 Z2660 100) 116),Z255,Z255⟩,⟨Z769,Z3298,Z769,Z769⟩,⟨(R u25 Z1356 25),Z3849,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2014⟩,⟨⟨Z336,Z2807,Z336,Z336⟩,⟨(R Z960 u17 17),Z3412,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1484 89),(R u41 Z2184 41)⟩,⟨⟨Z522,Z3044,Z522,Z522⟩,⟨Z1114,Z3536,Z1114,Z1114⟩,Z1579,Z2326⟩⟩,⟨⟨⟨Z152,Z2458,Z152,Z152⟩,⟨Z688,Z3230,Z688,Z688⟩,⟨Z1241,Z3738,Z1241,Z1241⟩,(R u116 (R u100 Z1854 100) 116)⟩,⟨⟨Z272,(R u49 Z2686 49),Z272,Z272⟩,⟨Z786,Z3315,Z786,Z786⟩,⟨Z1400,Z3866,Z1400,Z1400⟩,(R u40 Z2033 40)⟩,⟨⟨(R u40 Z357 40),Z2832,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1003,Z3439,Z1003,Z1003⟩,Z1513,Z2230⟩,⟨⟨(R Z561 u73 73),Z3088,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1146 u118 118),Z3572,(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z1599,Z2348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z591,Z3145,Z591,Z591⟩,⟨Z1188,Z3620,Z1188,Z1188⟩,Z1647⟩,⟨⟨(R u100 Z185 100),(R u49 Z2528 49),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z719 u80 80),Z3264,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1288,Z3775,Z1288,Z1288⟩,Z1907⟩,⟨⟨Z298,Z2744,Z298,Z298⟩,⟨Z901,Z3337,Z901,Z901⟩,⟨Z1431,Z3886,Z1431,Z1431⟩,Z2117⟩,⟨⟨Z475,Z2963,Z475,Z475⟩,⟨Z1052,Z3470,Z1052,Z1052⟩,Z1542,Z2265⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2400,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z622,Z3178,Z622,Z622⟩,⟨Z1207,Z3668,Z1207,Z1207⟩,(R u100 Z1749 100)⟩,⟨⟨(R u65 Z227 65),(R u49 Z2591 49),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z743,Z3280,Z743,Z743⟩,⟨(R u89 Z1322 89),Z3823,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1959⟩,⟨⟨Z319,Z2792,Z319,Z319⟩,⟨(R Z934 u81 81),Z3368,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u25 Z1454 25),(R u105 Z2151 105)⟩,⟨⟨Z503,Z3006,Z503,Z503⟩,⟨Z1084,Z3515,Z1084,Z1084⟩,Z1559,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z660,(R Z3210 u118 118),Z660,Z660⟩,⟨Z1229,Z3710,Z1229,Z1229⟩,(R Z1791 u33 33)⟩,⟨⟨Z259,(R u116 Z2665 116),Z259,Z259⟩,⟨(R Z773 u80 80),Z3302,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u89 Z1369 89),Z3854,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2018⟩,⟨⟨Z343,Z2817,Z343,Z343⟩,⟨Z969,Z3418,Z969,Z969⟩,(R u89 Z1491 89),(R u105 Z2198 105)⟩,⟨⟨(R Z536 u9 9),Z3052,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1118,Z3542,Z1118,Z1118⟩,Z1584,Z2333⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2473,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z692,Z3234,Z692,Z692⟩,⟨Z1245,Z3753,Z1245,Z1245⟩,(R u116 (R u100 Z1864 100) 116)⟩,⟨⟨Z281,(R u49 Z2694 49),Z281,Z281⟩,⟨Z790,Z3319,Z790,Z790⟩,⟨Z1404,Z3870,Z1404,Z1404⟩,(R u40 Z2040 40)⟩,⟨⟨(R u40 Z369 40),Z2840,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1014 u52 52),Z3446,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1517,Z2239⟩,⟨⟨Z567,Z3101,Z567,Z567⟩,⟨Z1161,Z3579,Z1161,Z1161⟩,Z1603,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z600,(R Z3157 u121 121),Z600,Z600⟩,⟨Z1195,Z3637,Z1195,Z1195⟩,(R Z1655 u80 80)⟩,⟨⟨Z194,(R u49 Z2532 49),Z194,Z194⟩,⟨(R Z723 u80 80),Z3268,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u25 Z1295 25),Z3782,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R Z1922 u97 97)⟩,⟨⟨Z304,Z2748,Z304,Z304⟩,⟨(R Z906 u17 17),Z3345,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1436,Z3898,Z1436,Z1436⟩,(R u41 Z2121 41)⟩,⟨⟨Z479,(R Z2970 u57 57),Z479,Z479⟩,⟨(R Z1064 u17 17),Z3493,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1546,(R u100 Z2269 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2408,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z632,Z3182,Z632,Z632⟩,⟨Z1211,Z3689,Z1211,Z1211⟩,(R u100 Z1753 100)⟩,⟨⟨(R u65 Z237 65),(R u116 (R u113 Z2604 113) 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z748,Z3284,Z748,Z748⟩,⟨Z1341,Z3829,Z1341,Z1341⟩,(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z328,Z2796,Z328,Z328⟩,⟨Z943,Z3385,Z943,Z943⟩,(R u25 Z1464 25),Z2170⟩,⟨⟨(R Z508 u73 73),Z3017,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1101,Z3524,Z1101,Z1101⟩,Z1563,(R u105 Z2308 105)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2428,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z670 u73 73),Z3222,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1233,Z3719,Z1233,Z1233⟩,(R u100 Z1800 100)⟩,⟨⟨Z263,(R u116 (R u100 Z2670 100) 116),Z263,Z263⟩,⟨Z778,Z3306,Z778,Z778⟩,⟨(R u89 Z1379 89),Z3858,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2022⟩,⟨⟨Z347,Z2821,Z347,Z347⟩,⟨(R Z984 u81 81),Z3427,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1502,(R u105 Z2208 105)⟩,⟨⟨Z545,Z3068,Z545,Z545⟩,⟨Z1124,Z3557,Z1124,Z1124⟩,Z1588,Z2340⟩⟩,⟨⟨⟨Z173,(R (R Z2486 u80 80) u104 104),Z173,Z173⟩,⟨Z696,Z3246,Z696,Z696⟩,⟨Z1249,Z3759,Z1249,Z1249⟩,Z1874⟩,⟨⟨Z285,(R u113 Z2718 113),Z285,Z285⟩,⟨Z794,Z3323,Z794,Z794⟩,⟨Z1408,Z3874,Z1408,Z1408⟩,(R u40 Z2050 40)⟩,⟨⟨Z385,(R u116 Z2871 116),Z385,Z385⟩,⟨(R u116 Z1024 116),Z3452,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1522,(R Z2247 u36 36)⟩,⟨⟨Z574,Z3109,Z574,Z574⟩,⟨Z1166,Z3595,Z1166,Z1166⟩,Z1627,Z2365⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2370,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z579,(R Z3128 u57 57),Z579,Z579⟩,⟨Z1172,Z3613,Z1172,Z1172⟩,Z1632⟩,⟨⟨Z178,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z178,Z178⟩,⟨Z705,Z3255,Z705,Z705⟩,⟨(R u25 Z1257 25),Z3764,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z290,(R u113 Z2726 113),Z290,Z290⟩,⟨Z883,Z3328,Z883,Z883⟩,⟨Z1413,Z3879,Z1413,Z1413⟩,(R u41 Z2086 41)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2946,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u116 Z1034 116),Z3460,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1534,(R u100 Z2258 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2390,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z614 u80 80),Z3166,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1200,Z3647,Z1200,Z1200⟩,Z1730⟩,⟨⟨(R u1 Z206 1),(R u113 Z2556 113),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z736,Z3273,Z736,Z736⟩,⟨(R u89 Z1315 89),Z3803,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R u40 Z1936 40)⟩,⟨⟨Z309,Z2753,Z309,Z309⟩,⟨Z922,Z3355,Z922,Z922⟩,⟨Z1443,Z3908,Z1443,Z1443⟩,(R u105 Z2144 105)⟩,⟨⟨Z496,(R Z2993 u121 121),Z496,Z496⟩,⟨Z1071,Z3505,Z1071,Z1071⟩,Z1551,(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2414,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),Z3200,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1216,Z3697,Z1216,Z1216⟩,Z1782⟩,⟨⟨Z249,(R u113 Z2616 113),Z249,Z249⟩,⟨Z765,Z3295,Z765,Z765⟩,⟨(R u25 Z1353 25),Z3845,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R u40 Z1986 40)⟩,⟨⟨Z333,Z2804,Z333,Z333⟩,⟨Z954,Z3395,Z954,Z954⟩,(R u89 Z1478 89),(R u41 Z2181 41)⟩,⟨⟨Z518,Z3031,Z518,Z518⟩,⟨Z1111,Z3531,Z1111,Z1111⟩,Z1571,(R u105 Z2319 105)⟩⟩,⟨⟨⟨Z146,(R u40 Z2440 40),Z146,Z146⟩,⟨Z679,Z3227,Z679,Z679⟩,⟨Z1238,Z3732,Z1238,Z1238⟩,(R u100 Z1848 100)⟩,⟨⟨Z268,(R u116 Z2676 116),Z268,Z268⟩,⟨Z783,Z3311,Z783,Z783⟩,⟨Z1392,Z3863,Z1392,Z1392⟩,(R Z2028 u104 104)⟩,⟨⟨Z352,Z2829,Z352,Z352⟩,⟨Z991,Z3434,Z991,Z991⟩,Z1510,Z2221⟩,⟨⟨Z556,(R Z3078 u52 52),Z556,Z556⟩,⟨(R Z1143 u118 118),Z3566,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1596,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z587,Z3134,Z587,Z587⟩,⟨Z1183,Z3617,Z1183,Z1183⟩,Z1641⟩,⟨⟨(R u100 Z182 100),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z715,Z3261,Z715,Z715⟩,⟨(R u89 Z1273 89),Z3771,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1901⟩,⟨⟨Z294,Z2738,Z294,Z294⟩,⟨Z897,Z3333,Z897,Z897⟩,⟨Z1427,Z3883,Z1427,Z1427⟩,(R u105 Z2102 105)⟩,⟨⟨Z470,Z2960,Z470,Z470⟩,⟨Z1045,Z3465,Z1045,Z1045⟩,Z1539,Z2262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2397,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z618,Z3175,Z618,Z618⟩,⟨Z1204,Z3663,Z1204,Z1204⟩,(R (R Z1734 u33 33) u36 36)⟩,⟨⟨(R u65 Z221 65),(R u49 Z2588 49),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z740,Z3277,Z740,Z740⟩,⟨(R u89 Z1319 89),Z3816,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1949⟩,⟨⟨Z316,Z2789,Z316,Z316⟩,⟨(R Z931 u81 81),Z3363,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1447,Z3914,Z1447,Z1447⟩,(R u105 Z2148 105)⟩,⟨⟨Z500,Z2999,Z500,Z500⟩,⟨Z1078,Z3510,Z1078,Z1078⟩,Z1556,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2418,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z648,Z3207,Z648,Z648⟩,⟨Z1220,Z3704,Z1220,Z1220⟩,(R (R Z1787 u33 33) u36 36)⟩,⟨⟨Z256,(R u116 Z2661 116),Z256,Z256⟩,⟨Z770,Z3299,Z770,Z770⟩,⟨(R u25 Z1357 25),Z3850,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2015⟩,⟨⟨Z340,Z2813,Z340,Z340⟩,⟨(R Z962 u17 17),Z3413,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1485 89),(R u41 Z2186 41)⟩,⟨⟨Z529,(R Z3046 u121 121),Z529,Z529⟩,⟨Z1115,Z3538,Z1115,Z1115⟩,Z1581,Z2329⟩⟩,⟨⟨⟨Z153,Z2462,Z153,Z153⟩,⟨Z689,Z3231,Z689,Z689⟩,⟨Z1242,Z3741,Z1242,Z1242⟩,(R u116 (R u100 Z1858 100) 116)⟩,⟨⟨Z275,(R u49 Z2687 49),Z275,Z275⟩,⟨Z787,Z3316,Z787,Z787⟩,⟨Z1401,Z3867,Z1401,Z1401⟩,(R u40 Z2034 40)⟩,⟨⟨(R u40 Z360 40),Z2833,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1010,Z3441,Z1010,Z1010⟩,Z1514,Z2233⟩,⟨⟨(R Z562 u73 73),Z3091,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R Z1147 u118 118),Z3575,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1600,Z2349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z594,Z3146,Z594,Z594⟩,⟨Z1189,Z3632,Z1189,Z1189⟩,Z1650⟩,⟨⟨(R u100 Z186 100),(R u49 Z2529 49),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z720 u80 80),Z3265,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u25 Z1289 25),Z3776,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1911⟩,⟨⟨Z300,Z2745,Z300,Z300⟩,⟨Z902,Z3339,Z902,Z902⟩,⟨Z1432,Z3893,Z1432,Z1432⟩,(R u41 Z2118 41)⟩,⟨⟨Z476,Z2964,Z476,Z476⟩,⟨Z1056,Z3488,Z1056,Z1056⟩,Z1543,(R u100 Z2266 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2401,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z626,Z3179,Z626,Z626⟩,⟨Z1208,Z3670,Z1208,Z1208⟩,(R u100 Z1750 100)⟩,⟨⟨(R u65 Z231 65),(R Z2600 u52 52),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z745,Z3281,Z745,Z745⟩,⟨(R u89 Z1323 89),Z3826,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1968⟩,⟨⟨Z320,Z2793,Z320,Z320⟩,⟨Z936,Z3372,Z936,Z936⟩,(R u25 Z1458 25),(R u105 Z2152 105)⟩,⟨⟨Z504,Z3007,Z504,Z504⟩,⟨(R Z1093 u81 81),Z3519,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1560,Z2300⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2425,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z665 u73 73),Z3211,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1230,Z3713,Z1230,Z1230⟩,(R u100 Z1796 100)⟩,⟨⟨Z260,(R u116 (R u100 Z2666 100) 116),Z260,Z260⟩,⟨(R Z774 u80 80),Z3303,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u89 Z1370 89),Z3855,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2019⟩,⟨⟨Z344,Z2818,Z344,Z344⟩,⟨Z979,Z3420,Z979,Z979⟩,(R u89 Z1492 89),(R u105 Z2199 105)⟩,⟨⟨(R Z538 u9 9),Z3055,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1119,Z3543,Z1119,Z1119⟩,Z1585,Z2337⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z2482 u104 104),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z693,Z3235,Z693,Z693⟩,⟨Z1246,Z3755,Z1246,Z1246⟩,(R (R u100 Z1866 100) u104 104)⟩,⟨⟨Z282,(R u49 Z2699 49),Z282,Z282⟩,⟨Z791,Z3320,Z791,Z791⟩,⟨Z1405,Z3871,Z1405,Z1405⟩,(R u40 Z2044 40)⟩,⟨⟨Z374,(R u40 Z2843 40),Z374,Z374⟩,⟨(R Z1015 u52 52),Z3447,(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z1518,Z2242⟩,⟨⟨Z568,Z3105,Z568,Z568⟩,⟨Z1162,Z3591,Z1162,Z1162⟩,Z1604,Z2359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2386,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z601,Z3158,Z601,Z601⟩,⟨Z1196,Z3639,Z1196,Z1196⟩,(R Z1656 u80 80)⟩,⟨⟨(R u1 Z195 1),(R Z2548 u52 52),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z724,Z3269,Z724,Z724⟩,⟨(R u25 Z1296 25),Z3783,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1923 u97 97)⟩,⟨⟨Z305,Z2749,Z305,Z305⟩,⟨(R Z907 u17 17),Z3347,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1437,Z3901,Z1437,Z1437⟩,(R u41 Z2123 41)⟩,⟨⟨(R Z480 u9 9),(R Z2971 u57 57),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1065 u17 17),Z3495,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1547,Z2272⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2410,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z633,Z3183,Z633,Z633⟩,⟨Z1212,Z3690,Z1212,Z1212⟩,Z1755⟩,⟨⟨(R u65 Z238 65),(R u116 (R u113 Z2605 113) 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z749,Z3291,Z749,Z749⟩,⟨(R u25 Z1342 25),Z3830,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z329,Z2797,Z329,Z329⟩,⟨Z944,Z3390,Z944,Z944⟩,(R u25 Z1465 25),(R u41 Z2171 41)⟩,⟨⟨(R Z509 u73 73),Z3018,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1102,Z3525,Z1102,Z1102⟩,Z1567,(R u105 Z2309 105)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2431,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z671,Z3223,Z671,Z671⟩,⟨Z1234,Z3724,Z1234,Z1234⟩,(R u100 Z1801 100)⟩,⟨⟨Z264,(R u116 (R u100 Z2671 100) 116),Z264,Z264⟩,⟨Z779,Z3307,Z779,Z779⟩,⟨(R u89 Z1380 89),Z3859,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z2024 u104 104)⟩,⟨⟨Z348,Z2822,Z348,Z348⟩,⟨(R Z985 u81 81),Z3428,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1503,(R u105 Z2209 105)⟩,⟨⟨Z546,(R Z3073 u52 52),Z546,Z546⟩,⟨Z1127,Z3559,Z1127,Z1127⟩,Z1589,Z2341⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z2487 u80 80) u104 104),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z697,Z3247,Z697,Z697⟩,⟨Z1250,Z3760,Z1250,Z1250⟩,Z1879⟩,⟨⟨Z286,(R u113 Z2719 113),Z286,Z286⟩,⟨Z795,Z3324,Z795,Z795⟩,⟨Z1409,Z3875,Z1409,Z1409⟩,(R u40 (R Z2052 u36 36) 40)⟩,⟨⟨Z391,(R u116 Z2873 116),Z391,Z391⟩,⟨(R u116 Z1028 116),Z3454,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1525,(R u100 Z2254 100)⟩,⟨⟨Z575,Z3113,Z575,Z575⟩,⟨Z1167,Z3596,Z1167,Z1167⟩,Z1628,Z2366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2371,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z580,(R Z3130 u57 57),Z580,Z580⟩,⟨Z1173,Z3614,Z1173,Z1173⟩,Z1634⟩,⟨⟨Z179,(R u113 Z2506 113),Z179,Z179⟩,⟨Z706,Z3258,Z706,Z706⟩,⟨(R u25 Z1261 25),Z3765,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z291,(R Z2731 u118 118),Z291,Z291⟩,⟨Z894,Z3330,Z894,Z894⟩,⟨Z1414,Z3880,Z1414,Z1414⟩,(R u41 Z2090 41)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z2957,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1036,Z3462,Z1036,Z1036⟩,Z1536,Z2259⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2391,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z615,Z3167,Z615,Z615⟩,⟨Z1201,Z3649,Z1201,Z1201⟩,Z1731⟩,⟨⟨(R u1 Z211 1),(R u113 Z2557 113),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z737,Z3274,Z737,Z737⟩,⟨(R u89 Z1316 89),Z3805,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R u40 Z1938 40)⟩,⟨⟨Z310,Z2754,Z310,Z310⟩,⟨Z926,Z3357,Z926,Z926⟩,⟨Z1444,Z3909,Z1444,Z1444⟩,(R u105 Z2145 105)⟩,⟨⟨Z497,(R Z2994 u121 121),Z497,Z497⟩,⟨Z1072,Z3506,Z1072,Z1072⟩,Z1552,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2415,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z644 u9 9),Z3203,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1217,Z3699,Z1217,Z1217⟩,Z1783⟩,⟨⟨Z250,(R u113 Z2617 113),Z250,Z250⟩,⟨Z767,Z3296,Z767,Z767⟩,⟨(R u25 Z1354 25),Z3847,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R u40 Z1987 40)⟩,⟨⟨Z334,Z2805,Z334,Z334⟩,⟨Z955,Z3397,Z955,Z955⟩,(R u89 Z1479 89),(R u41 Z2182 41)⟩,⟨⟨Z519,Z3032,Z519,Z519⟩,⟨Z1112,Z3533,Z1112,Z1112⟩,Z1572,(R u105 Z2320 105)⟩⟩,⟨⟨⟨Z147,(R u40 Z2446 40),Z147,Z147⟩,⟨Z680,Z3228,Z680,Z680⟩,⟨Z1239,Z3733,Z1239,Z1239⟩,(R u116 (R u100 Z1852 100) 116)⟩,⟨⟨Z269,Z2681,Z269,Z269⟩,⟨Z784,Z3312,Z784,Z784⟩,⟨Z1394,Z3864,Z1394,Z1394⟩,Z2029⟩,⟨⟨Z353,Z2830,Z353,Z353⟩,⟨Z992,Z3436,Z992,Z992⟩,Z1511,Z2223⟩,⟨⟨Z557,(R u116 Z3080 116),Z557,Z557⟩,⟨(R Z1144 u118 118),Z3569,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1597,Z2346⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2375,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z588,Z3135,Z588,Z588⟩,⟨Z1184,Z3618,Z1184,Z1184⟩,Z1643⟩,⟨⟨(R u100 Z183 100),Z2522,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z716,Z3262,Z716,Z716⟩,⟨(R u89 Z1277 89),Z3773,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1905⟩,⟨⟨Z295,Z2742,Z295,Z295⟩,⟨Z898,Z3335,Z898,Z898⟩,⟨Z1428,Z3884,Z1428,Z1428⟩,(R u105 Z2106 105)⟩,⟨⟨Z471,Z2961,Z471,Z471⟩,⟨Z1046,Z3467,Z1046,Z1046⟩,Z1540,(R u100 Z2263 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2398,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z620,Z3176,Z620,Z620⟩,⟨Z1205,Z3665,Z1205,Z1205⟩,(R (R Z1735 u33 33) u36 36)⟩,⟨⟨(R u65 Z225 65),(R u49 Z2589 49),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z741,Z3278,Z741,Z741⟩,⟨(R u89 Z1320 89),Z3817,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1955⟩,⟨⟨Z317,Z2790,Z317,Z317⟩,⟨(R Z932 u81 81),Z3365,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u25 Z1452 25),Z3915,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u105 Z2149 105)⟩,⟨⟨Z501,Z3004,Z501,Z501⟩,⟨Z1082,Z3512,Z1082,Z1082⟩,Z1557,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z652,(R Z3208 u118 118),Z652,Z652⟩,⟨Z1221,Z3706,Z1221,Z1221⟩,(R (R Z1788 u33 33) u36 36)⟩,⟨⟨Z257,(R u116 (R u100 Z2662 100) 116),Z257,Z257⟩,⟨(R Z771 u80 80),Z3300,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1366,Z3852,Z1366,Z1366⟩,Z2016⟩,⟨⟨Z341,Z2815,Z341,Z341⟩,⟨Z967,Z3415,Z967,Z967⟩,(R u89 Z1486 89),Z2195⟩,⟨⟨Z530,(R Z3049 u121 121),Z530,Z530⟩,⟨Z1116,Z3539,Z1116,Z1116⟩,Z1582,Z2331⟩⟩,⟨⟨⟨Z155,Z2464,Z155,Z155⟩,⟨Z690,Z3232,Z690,Z690⟩,⟨Z1243,Z3749,Z1243,Z1243⟩,(R u100 Z1859 100)⟩,⟨⟨Z276,(R u49 Z2688 49),Z276,Z276⟩,⟨Z788,Z3317,Z788,Z788⟩,⟨Z1402,Z3868,Z1402,Z1402⟩,(R u40 Z2038 40)⟩,⟨⟨(R u40 Z366 40),Z2835,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1011 u52 52),Z3443,(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1515,Z2235⟩,⟨⟨(R Z564 u73 73),(R u116 Z3093 116),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1148,Z3577,Z1148,Z1148⟩,Z1601,Z2354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z595,(R Z3154 u121 121),Z595,Z595⟩,⟨Z1191,Z3633,Z1191,Z1191⟩,(R Z1653 u80 80)⟩,⟨⟨(R u100 Z187 100),(R u49 Z2530 49),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z721 u80 80),Z3266,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u25 Z1290 25),Z3778,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1912⟩,⟨⟨Z302,Z2746,Z302,Z302⟩,⟨Z903,Z3340,Z903,Z903⟩,⟨Z1433,Z3896,Z1433,Z1433⟩,(R u41 Z2119 41)⟩,⟨⟨Z477,Z2965,Z477,Z477⟩,⟨Z1057,Z3489,Z1057,Z1057⟩,Z1544,(R u100 Z2267 100)⟩⟩,⟨⟨⟨Z87,Z2402,Z87,Z87⟩,⟨Z627,Z3180,Z627,Z627⟩,⟨Z1209,Z3672,Z1209,Z1209⟩,(R u100 Z1751 100)⟩,⟨⟨(R u65 Z232 65),(R u116 (R u113 Z2602 113) 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z746,Z3282,Z746,Z746⟩,⟨(R u89 Z1324 89),Z3827,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z322,Z2794,Z322,Z322⟩,⟨Z941,Z3375,Z941,Z941⟩,(R u25 Z1459 25),(R u105 Z2153 105)⟩,⟨⟨(R Z506 u73 73),Z3009,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1094 u81 81),Z3521,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1561,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2426,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z666 u73 73),Z3219,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1231,Z3715,Z1231,Z1231⟩,(R u100 Z1797 100)⟩,⟨⟨Z261,(R u116 Z2667 116),Z261,Z261⟩,⟨(R Z775 u80 80),Z3304,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u89 Z1371 89),Z3856,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2020⟩,⟨⟨Z345,Z2819,Z345,Z345⟩,⟨Z980,Z3424,Z980,Z980⟩,Z1497,(R u105 Z2200 105)⟩,⟨⟨Z543,Z3056,Z543,Z543⟩,⟨Z1121,Z3553,Z1121,Z1121⟩,Z1586,Z2338⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z2483 u80 80) u104 104),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z694,Z3236,Z694,Z694⟩,⟨Z1247,Z3756,Z1247,Z1247⟩,Z1871⟩,⟨⟨Z283,(R u49 Z2700 49),Z283,Z283⟩,⟨Z792,Z3321,Z792,Z792⟩,⟨Z1406,Z3872,Z1406,Z1406⟩,(R u40 Z2045 40)⟩,⟨⟨Z380,(R u40 Z2856 40),Z380,Z380⟩,⟨(R u116 Z1019 116),Z3449,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1519,(R Z2244 u36 36)⟩,⟨⟨Z569,Z3107,Z569,Z569⟩,⟨Z1164,Z3593,Z1164,Z1164⟩,Z1605,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2387,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z607,Z3163,Z607,Z607⟩,⟨Z1197,Z3641,Z1197,Z1197⟩,(R Z1657 u80 80)⟩,⟨⟨(R u1 Z199 1),(R u116 (R u113 Z2550 113) 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z727,Z3270,Z727,Z727⟩,⟨(R u25 Z1297 25),Z3787,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1924⟩,⟨⟨Z306,Z2750,Z306,Z306⟩,⟨(R Z908 u17 17),Z3351,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1439,Z3902,Z1439,Z1439⟩,(R u41 Z2125 41)⟩,⟨⟨(R Z481 u9 9),Z2984,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1067 u17 17),Z3496,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1548,Z2276⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2411,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z634,Z3184,Z634,Z634⟩,⟨Z1213,Z3691,Z1213,Z1213⟩,Z1756⟩,⟨⟨(R u65 Z239 65),(R u113 Z2612 113),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z750,Z3292,Z750,Z750⟩,⟨(R u25 Z1343 25),Z3831,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z330,Z2801,Z330,Z330⟩,⟨Z945,Z3392,Z945,Z945⟩,(R u25 Z1466 25),(R u41 Z2172 41)⟩,⟨⟨(R Z510 u73 73),(R Z3020 u57 57),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1103,Z3527,Z1103,Z1103⟩,Z1568,(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z676,Z3224,Z676,Z676⟩,⟨Z1235,Z3725,Z1235,Z1235⟩,(R Z1817 u97 97)⟩,⟨⟨Z265,(R u116 Z2672 116),Z265,Z265⟩,⟨Z780,Z3308,Z780,Z780⟩,⟨(R u89 Z1381 89),Z3860,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z2025 u104 104)⟩,⟨⟨Z349,Z2823,Z349,Z349⟩,⟨(R Z986 u81 81),Z3430,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1504,(R u105 Z2210 105)⟩,⟨⟨Z547,(R Z3074 u52 52),Z547,Z547⟩,⟨Z1129,Z3560,Z1129,Z1129⟩,Z1593,Z2342⟩⟩,⟨⟨⟨Z175,(R u49 Z2490 49),Z175,Z175⟩,⟨Z702,Z3249,Z702,Z702⟩,⟨Z1252,Z3761,Z1252,Z1252⟩,Z1880⟩,⟨⟨Z287,(R u113 Z2720 113),Z287,Z287⟩,⟨Z796,Z3325,Z796,Z796⟩,⟨Z1410,Z3876,Z1410,Z1410⟩,(R u40 (R Z2055 u36 36) 40)⟩,⟨⟨(R Z400 u80 80),Z2875,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u116 Z1030 116),Z3455,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1528,Z2255⟩,⟨⟨Z576,Z3114,Z576,Z576⟩,⟨Z1169,Z3598,Z1169,Z1169⟩,Z1629,Z2367⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
