import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s700048 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (lf 99517413499013) (lf 56630151028807) (lf 1892551)) (node (lf 5033517067) (lf 4228243471) (lf 113813078204559) (lf 132507191861423)) (node (lf 7600842271574514024582) (lf 9076653869361651826838) (lf 66526426882073) (lf 1139548161054572732)) (node (lf 981871590655615114) (lf 139101174472861) (lf 9298154428528259072156) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 1477229061188648968) (lf 16711983273)) (node (lf 42333143932933) (lf 7583686701) (lf 114912858284177) (lf 68727597867109)) (node (lf 117108257235077) (lf 101717107875993) (lf 136903762026649) (lf 9445881521099197104318)) (node (lf 990878240020267148) (lf 69823216607263) (lf 123710025162959) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342749833) (lf 120410282221707) (lf 16846250187)) (node (lf 112710479093893) (lf 7583834129) (lf 1761493) (lf 66528305946681)) (node (lf 118208171532423) (lf 12685107371) (lf 14698504347) (lf 70926889590849)) (node (lf 855771350710796430) (lf 140200551768223) (lf 12987084341976450695256) (lf 3342663))) (node (node (node (lf 110512261111941) (lf 1572928) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064422538) (lf 121510062301325) (lf 69826572574767)) (node (lf 113809185431691) (lf 16443220149) (lf 1761367) (lf 139105067163867)) (node (lf 972861642219094152) (lf 68723839311901) (lf 123709890977949) (lf 141304224686305)) (node (lf 4362313753) (lf 140750441922744) (lf 1892581) (lf 3195219)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (lf 1026919682631049348) (lf 118211393167559) (lf 16040911015)) (node (lf 13624254603) (lf 131403384971431) (lf 131406606491847) (lf 131407143362735)) (node (lf 114908697043081) (lf 35737953542185) (lf 53332287234073) (lf 69827243728959)) (node (lf 33537051025421) (lf 139100905906333) (lf 53332689936415) (lf 3383707))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 1035927981531652230) (lf 13490495625) (lf 16174882985)) (node (lf 95117487743115) (lf 4362461201) (lf 123709085556937) (lf 139104664461493)) (node (lf 117110136348821) (lf 136902151184565) (lf 136903761928345) (lf 70927023841401)) (node (lf 1302559) (lf 106115691372719) (lf 123710025097375) (lf 3506479))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270539) (lf 1053962173398212746) (lf 68726792478797)) (node (lf 7526974222789667537028) (lf 1532087) (lf 102762974726248130400518164) (lf 13872528070710259286072)) (node (lf 1253401) (lf 12819325083) (lf 53332555817037) (lf 141304359002353)) (node (lf 999903581552427150) (lf 1581121) (lf 141302345490649) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 33538124849165) (lf 936861435992506508) (lf 61030076637231)) (node (lf 96217938927759) (lf 9002857885867424645268) (lf 14564384967) (lf 1144052309766652090)) (node (lf 1269787) (lf 95507501207548606221221916) (lf 139103322218709) (lf 141303956250817)) (node (lf 6510092317) (lf 55530505183301) (lf 1876069) (lf 3391829)))) (node (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1035945575865450695) (lf 16175128745)) (node (lf 11476885643) (lf 855780147877691534) (lf 8781587041621250719886) (lf 1974385)) (node (lf 114358941237384) (lf 66524279119913) (lf 136904298930391) (lf 115457138711704186634747966)) (node (lf 103914386186389) (lf 69823350956091) (lf 69825364451359) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 101716168335525) (lf 50033081294923) (lf 1117024664419893416)) (node (lf 112711552835723) (lf 3020234769) (lf 123709085556881) (lf 1135041811574325428)) (node (lf 47832446984199) (lf 136902151184553) (lf 8255135771) (lf 70927023808625)) (node (lf 105014032031895) (lf 140200686117039) (lf 122609976598687) (lf 3227955))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 129204361732267) (lf 42336231399437) (lf 68727060930637)) (node (lf 1171471) (lf 3825639445) (lf 14564368533) (lf 17249018073)) (node (lf 84628054252196339615170568) (lf 16845856923) (lf 68725987057741) (lf 141304358969569)) (node (lf 6509813789) (lf 532537) (lf 141302345441489) (lf 3440973))) (node (node (node (lf 7379454317793297612932) (lf 2080894) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 103915460059277) (lf 43435743043599) (lf 140203907735787)) (node (lf 113810124955787) (lf 12416639127) (lf 16577716439) (lf 114852675792889672658419772)) (node (lf 87421711769739) (lf 103916399599773) (lf 139103322218653) (lf 9482770506747171700928)) (node (lf 6510092305) (lf 117111747322053) (lf 1876133) (lf 3473755)))) (node (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 10847144912193109417990) (lf 40136939708425) (lf 16712081637)) (node (lf 1155085) (lf 1071961176664227982) (lf 123709085573325) (lf 141303419363537)) (node (lf 86321931657349) (lf 94298575369917379513745432) (lf 123709622493385) (lf 141304358887647)) (node (lf 103914386137229) (lf 69823216705583) (lf 69825364353055) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 120410416455883) (lf 109412288176133265261412394)) (node (lf 95118293082253) (lf 7583670289) (lf 132505178546321) (lf 69827109511223)) (node (lf 118208171548823) (lf 9150449853405433594008) (lf 16846135515) (lf 70927023743041)) (node (lf 105014031999119) (lf 140200551866527) (lf 9371954918371161129118) (lf 3211577))) (node (node (node (lf 92918464454789) (lf 1294366) (lf 92918464454789) (lf 92918464454789)) (lf 102816082649227) (lf 12249124504285601103884) (lf 68726792429613)) (node (lf 43433863536647) (lf 12416622741) (lf 16443416773) (lf 69827377979483)) (node (lf 101715094462601) (lf 68723570860077) (lf 68725718556701) (lf 141304358772929)) (node (lf 4362330129) (lf 106115624304824) (lf 1153045214564909264) (lf 3440975))) (node (node (lf 1812062219) (lf 95119165653132) (lf 12322920488879339913230) (lf 132507192058063)) (node (lf 113811198697607) (lf 16577454263) (lf 9076798002144061472918) (lf 1153060609606975708)) (node (lf 120407060603019) (lf 106115557138589) (lf 139103053652125) (lf 3285391)) (node (lf 99517413531813) (lf 1026932878649892996) (lf 6912794663) (lf 3440993))))) (node (node (node (node (node (lf 141837671120900) (lf 3195235) (lf 141837671120900) (lf 141837671120900)) (lf 125906229502117) (lf 43435608825863) (lf 1892519)) (node (lf 9597722763) (lf 34637770711055) (lf 131406606491851) (lf 140203773485231)) (node (lf 1187857) (lf 1515577) (lf 66526426865737) (lf 1153060609204125884)) (node (lf 981886983818403978) (lf 103915996946589) (lf 9298167940976408625308) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 119310502125705) (lf 15369576617)) (node (lf 42334217674757) (lf 4362461225) (lf 132506252353743) (lf 68727597867093)) (node (lf 117110136316053) (lf 136901614297241) (lf 136904298930377) (lf 9445881518900173848766)) (node (lf 990895282651873428) (lf 106115691405487) (lf 140202833862871) (lf 3326251))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 12416524425) (lf 129206375243915) (lf 16846250155)) (node (lf 112711552835717) (lf 168229171806260) (lf 1794261) (lf 13872528070710259515480)) (node (lf 118209782210711) (lf 12685107355) (lf 16846119067) (lf 70926889525345)) (node (lf 999886538786652302) (lf 9371810785588751548590) (lf 123710025212113) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 1638472) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 121509793800333) (lf 62129856700463)) (node (lf 87420906365063) (lf 12148056213) (lf 6376054807) (lf 139105067032763)) (node (lf 972878684850667668) (lf 68723570810925) (lf 121510733389981) (lf 141304224686273)) (node (lf 6509797401) (lf 140750441906360) (lf 1925349) (lf 3277139)))) (node (node (node (node (lf 9262121092) (lf 3391845) (lf 9262121092) (lf 9262121092)) (lf 1368103) (lf 127007486189767) (lf 16577781927)) (node (lf 10403045515) (lf 105015105904783) (lf 131405532684431) (lf 140203773255855)) (node (lf 79724123619464) (lf 35737953542169) (lf 66526963769369) (lf 69827243532351)) (node (lf 33537050976269) (lf 9298023808194401697948) (lf 69825498701855) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 14564335817) (lf 16711753897)) (node (lf 112709673787531) (lf 7583834159) (lf 132505178579145) (lf 139104664330421)) (node (lf 954862087250813060) (lf 101716973658265) (lf 9150593986187843240136) (lf 70927023841393)) (node (lf 34636696838159) (lf 106115691372703) (lf 140202833862815) (lf 3522863))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380184383498) (lf 1679437) (lf 59930564993069)) (node (lf 7527046286980976582794) (lf 12483739828) (lf 14832836821) (lf 13872528070710125068344)) (node (lf 3825410071) (lf 16845889723) (lf 68725987057755) (lf 141304359002337)) (node (lf 2080612377) (lf 4362592317) (lf 141302345490641) (lf 3293515))) (node (node (node (lf 6198790635083801870468) (lf 1966192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421238057828838834188) (lf 990906280989769868) (lf 69826438291535)) (node (lf 113810124972175) (lf 1499191) (lf 16577667287) (lf 2072701)) (node (lf 50029859676187) (lf 106115557187757) (lf 123709890928797) (lf 141303956119745)) (node (lf 4362280977) (lf 42336097181701) (lf 13134604257418382180388) (lf 3359063)))) (node (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 1035945575462789254) (lf 16711999689)) (node (lf 13624369291) (lf 1071961176664260774) (lf 8781650092566125297806) (lf 1657395039200723052)) (node (lf 114358941221000) (lf 66524279119897) (lf 123709622509721) (lf 115457138711704186634616894)) (node (lf 103914386186381) (lf 69823350956087) (lf 69825364418639) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 58829174317131) (lf 1117024664285675688)) (node (lf 86321394720901) (lf 7583670313) (lf 132505178579089) (lf 2023543)) (node (lf 10256777044238889312262) (lf 136902151184537) (lf 104576584825608357357895706) (lf 70927023808609)) (node (lf 122606218076311) (lf 140200686117023) (lf 140202699579551) (lf 3277107))) (node (node (node (lf 110511187370119) (lf 1179664) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 12249124504285601153092) (lf 68727060930605)) (node (lf 43432789794827) (lf 7852204085) (lf 14832804037) (lf 9445854497302812229816)) (node (lf 84122774184073) (lf 9224227824150619963546) (lf 53332555702301) (lf 141304358969537)) (node (lf 2080579601) (lf 141300197744829) (lf 1013431976714764496) (lf 3457357))) (node (node (lf 7379454317793767399558) (lf 103915460010125) (lf 12322920488879339946054) (lf 132507192090831)) (node (lf 113811198697611) (lf 16577405111) (lf 14967038103) (lf 114852675792889672121417788)) (node (lf 102815008792731) (lf 139100906021037) (lf 139103053717709) (lf 9482770506747171569856)) (node (lf 1351717) (lf 125907840344261) (lf 16443547813) (lf 3318163)))) (node (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 1477229061188665412) (lf 16175112393)) (node (lf 42333143932939) (lf 3154485289) (lf 132505178595533) (lf 17248952529)) (node (lf 99516339658901) (lf 106115288719529) (lf 136904298930389) (lf 9445881521099734106334)) (node (lf 121506572181645) (lf 69823216705567) (lf 123710025195727) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 129206509478091) (lf 16846282987)) (node (lf 112710479126669) (lf 4362412049) (lf 132506252353681) (lf 1117028512710705334)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 14832853147) (lf 70927023611969)) (node (lf 122606218043535) (lf 105015642808479) (lf 9371954918370892693662) (lf 3244349))) (node (node (node (lf 110510650499205) (lf 1376296) (lf 110510650499205) (lf 110510650499205)) (lf 129205167055019) (lf 121509793849541) (lf 68726792233005)) (node (lf 43433863667727) (lf 16443187381) (lf 14295802005) (lf 69827377979451)) (node (lf 119307280507017) (lf 68723570860061) (lf 68725718491165) (lf 141304224751857)) (node (lf 6509813777) (lf 1153027620231151800) (lf 1153045214430691536) (lf 3457359))) (node (node (lf 2885804043) (lf 103365704237196) (lf 131405666967751) (lf 132507192058031)) (node (lf 113811198828687) (lf 12282290327) (lf 1777753) (lf 1153060609606975676)) (node (lf 120409073885339) (lf 139101174472885) (lf 9298167940976811344076) (lf 3293443)) (node (lf 95119098552453) (lf 1026937276696404100) (lf 13208400242012120989734) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 56630687948871) (lf 16577847527)) (node (lf 10403029131) (lf 91277957943849737030778894) (lf 122609439694991) (lf 131407411798191)) (node (lf 79724190736521) (lf 66524816023607) (lf 66526426865689) (lf 2089087)) (node (lf 981886983952621706) (lf 139100905971885) (lf 1826911) (lf 3514795))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 13490512009) (lf 16712081609)) (node (lf 42334217805837) (lf 3154452497) (lf 123709085573265) (lf 68727597867061)) (node (lf 99516339626117) (lf 106115288703145) (lf 123709622395033) (lf 9408965512754617893054)) (node (lf 990895282651873420) (lf 106115691405471) (lf 123710025162911) (lf 3391789))) (node (node (node (lf 40133852209159) (lf 3359103) (lf 40133852209159) (lf 40133852209159)) (lf 828755251310133384) (lf 1053955576194228362) (lf 15772246187)) (node (lf 112711552966797) (lf 1499317) (lf 1794263) (lf 13872528070710259515448)) (node (lf 963870386017198214) (lf 16845873339) (lf 9224371956933029609626) (lf 70926621089889)) (node (lf 999903581552459926) (lf 9371810785588751548574) (lf 141302345490653) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 1671244) (lf 110511187435657) (lf 110511187435657)) (lf 33538124898317) (lf 990906280989769924) (lf 69826438324303)) (node (lf 96216999387271) (lf 16443154597) (lf 103367511432038939215052822) (lf 1144052860663447770)) (node (lf 972878684850667656) (lf 68723570810909) (lf 139103053766813) (lf 141304224555201)) (node (lf 4362313745) (lf 1613893) (lf 1925351) (lf 3293523)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 113812943986823) (lf 16712081639)) (node (lf 11476787339) (lf 131403384971407) (lf 8781650092566125297862) (lf 9372026984762366017742)) (node (lf 936828446616682632) (lf 66524816023605) (lf 66526426767385) (lf 69826975227999)) (node (lf 85837127663780156267462668) (lf 9298010295745849426076) (lf 69825364451407) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (lf 3825541129) (lf 7969930299079227113608) (lf 1117024664420122824)) (node (lf 95118293049483) (lf 7583686673) (lf 114912724066449) (lf 1135043461982748852)) (node (lf 954862087519248516) (lf 136901614280857) (lf 9150562459341049888920) (lf 70927023841377)) (node (lf 86441664369572064459407374) (lf 140200686117047) (lf 122610245034143) (lf 3162419))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 102816082665643) (lf 51132458688581) (lf 68727060930661)) (node (lf 7527046286980775231620) (lf 1482805) (lf 14564368581) (lf 141303956299993)) (node (lf 31337759301641) (lf 12550758555) (lf 68725718605901) (lf 141304359002305)) (node (lf 2080612369) (lf 4362592313) (lf 141302345474265) (lf 3375437))) (node (node (node (lf 7379382255801213173892) (lf 2031736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103915460059301) (lf 990906280989720716) (lf 69826438291503)) (node (lf 113811198713999) (lf 12819308727) (lf 14564384919) (lf 68727732084797)) (node (lf 50031738740763) (lf 106115557187741) (lf 139103322218701) (lf 141303419248833)) (node (lf 6509764625) (lf 55531042054213) (lf 2007269) (lf 3359067)))) (node (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (lf 56628540137479) (lf 1035945575865442438) (lf 16711999657)) (node (lf 13624500363) (lf 1071952929991475342) (lf 8781650092566125265038) (lf 17248952559)) (node (lf 1220629) (lf 66524816023577) (lf 119311441666201) (lf 115457138711704186097745982)) (node (lf 121506572230797) (lf 69823350956079) (lf 52232641437727) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 11342766245) (lf 43435877294091) (lf 1925227)) (node (lf 95117487743109) (lf 4362444817) (lf 132506252353737) (lf 69827109511271)) (node (lf 87421443301511) (lf 136901614182553) (lf 14967087323) (lf 70927023808577)) (node (lf 105014032031887) (lf 105015911243935) (lf 140202699514015) (lf 3309875))) (node (node (node (lf 110512261111943) (lf 1245208) (lf 110512261111943) (lf 110512261111943)) (lf 129205167038635) (lf 12249052438445024641036) (lf 62129722466349)) (node (lf 43433863536651) (lf 12685090997) (lf 16443482325) (lf 2056315)) (node (lf 101715094462613) (lf 1548349) (lf 68725987057693) (lf 141304358904033)) (node (lf 4362330137) (lf 141300197744825) (lf 1153045214564942040) (lf 3359055))) (node (node (lf 7379454317793767399556) (lf 846771849111306380) (lf 12322848423038629232654) (lf 132507192090799)) (node (lf 96217938911367) (lf 12819292327) (lf 14430036119) (lf 114852675792886373586534460)) (node (lf 120407194837147) (lf 139100906021021) (lf 121510330736797) (lf 3219847)) (node (lf 55528894308389) (lf 112713432342661) (lf 15369543845) (lf 3375457)))) (node (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 1477220814650114056) (lf 16175112361)) (node (lf 42334217674763) (lf 4362461229) (lf 114912858316945) (lf 140753663541456)) (node (lf 117108525703317) (lf 106115288719513) (lf 123709622493337) (lf 9445881521099734106302)) (node (lf 121508719730837) (lf 69823216672815) (lf 140202833862875) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 101716168319113) (lf 113813212455051) (lf 16040943819)) (node (lf 112711552868493) (lf 7583834153) (lf 8855446076609906966728) (lf 2039929)) (node (lf 118207768879239) (lf 1531963) (lf 16846151899) (lf 70926889590897)) (node (lf 122608365592727) (lf 140200551833775) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 1409068) (lf 92919001325701) (lf 92919001325701)) (lf 129204361715851) (lf 112713566560397) (lf 1957999)) (node (lf 87420906365067) (lf 12685058213) (lf 16443416725) (lf 140204713140459)) (node (lf 119309428007063) (lf 68723839311925) (lf 123709890977997) (lf 141304224751841)) (node (lf 6510092319) (lf 1153027620231151800) (lf 876647) (lf 3490127))) (node (node (lf 2885902347) (lf 103365704188044) (lf 131406606508239) (lf 140203907735759)) (node (lf 6420178585566483398790) (lf 16577388711) (lf 66526426882121) (lf 9445872513900345000124)) (node (lf 102815008776331) (lf 106115557073053) (lf 8265136760400524181660) (lf 3318163)) (node (lf 125905692598437) (lf 1026937276964839556) (lf 1958119) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (lf 1026919682362613892) (lf 12027736550504451858438) (lf 16040911047)) (node (lf 11476770955) (lf 96218744414351) (lf 131405532717199) (lf 140203773452463)) (node (lf 114908697059465) (lf 66524279136281) (lf 66526963769417) (lf 69827243729007)) (node (lf 1286173) (lf 139100905971869) (lf 69825498701903) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (lf 1035927981128999046) (lf 14564270277) (lf 16712081577)) (node (lf 86321394720907) (lf 7583686697) (lf 132505178595473) (lf 136905641205973)) (node (lf 117108525670533) (lf 106115288703129) (lf 136904298930329) (lf 2105473)) (node (lf 990895282651824268) (lf 140200686117051) (lf 140202833862863) (lf 3359023))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 1053962173263995018) (lf 68727060930667)) (node (lf 6346382602072256233604) (lf 1532085) (lf 14631485652) (lf 113643749955258445950812216)) (node (lf 963870386419851398) (lf 12819325099) (lf 1810525) (lf 70926621089857)) (node (lf 999903581552459918) (lf 9371806279240076607646) (lf 123710025179345) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 1687630) (lf 110512261177481) (lf 110512261177481)) (lf 4094009357) (lf 8117504253868195217548) (lf 69826438324271)) (node (lf 113809185431687) (lf 16443154581) (lf 14967054551) (lf 1135045110511911098)) (node (lf 972878684850651272) (lf 68723570745373) (lf 123709890928845) (lf 141303956250849)) (node (lf 6509797393) (lf 46734412161093) (lf 15705358564) (lf 3342675)))) (node (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 118210990497927) (lf 16175128777)) (node (lf 13624270987) (lf 131404458745999) (lf 8191291231262545068174) (lf 9372022478413690945710)) (node (lf 114358941237388) (lf 31339638497305) (lf 123709622509769) (lf 115457138711704186634747998)) (node (lf 86322065875085) (lf 1564735) (lf 52232909873183) (lf 3326231))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 10920724715757726105608) (lf 1663051) (lf 1117019166727536808)) (node (lf 112710479093899) (lf 4362444841) (lf 132506252353741) (lf 1117027413064843444)) (node (lf 1237015) (lf 106115288604825) (lf 1794139) (lf 70927023841345)) (node (lf 87421577519247) (lf 106115691307167) (lf 140202699612319) (lf 3195187))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (lf 96218878664843) (lf 59928551710789) (lf 62129722662989)) (node (lf 7527046286980976582788) (lf 4094107701) (lf 16443449557) (lf 16712114361)) (node (lf 31337759285257) (lf 16845856939) (lf 68725718605853) (lf 141304358969585)) (node (lf 4362330141) (lf 532541) (lf 141302345474257) (lf 3391821))) (node (node (node (lf 7379454313395251101828) (lf 2064508) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 95119232770189) (lf 1695823) (lf 69826438094895)) (node (lf 96217938911371) (lf 12416639143) (lf 14967038151) (lf 114852675792889672658419804)) (node (lf 10404369013426366930954) (lf 139101174472891) (lf 123709890863261) (lf 9482770506747171700960)) (node (lf 6510092313) (lf 55531042086981) (lf 1876165) (lf 3391835)))) (node (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (lf 10847144912192706764806) (lf 1646665) (lf 15503794345)) (node (lf 7453250302387237781643) (lf 1071961176664260750) (lf 114912858317001) (lf 16175194321)) (node (lf 10182981059645284720644) (lf 66524279021593) (lf 136903762043033) (lf 115457138711701987074490430)) (node (lf 121508719730843) (lf 69823350956063) (lf 69825364418591) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (lf 101716168335497) (lf 12175328519691929477130) (lf 8255299691)) (node (lf 112709673787525) (lf 7583834157) (lf 123709085524113) (lf 69827109511255)) (node (lf 100615985504407) (lf 9150449853405433594024) (lf 14832853195) (lf 70927023743073)) (node (lf 122608365592731) (lf 140200551866543) (lf 9371954918371161194702) (lf 3326259))) (node (node (node (lf 84122371432581) (lf 1277980) (lf 84122371432581) (lf 84122371432581)) (lf 129204227498123) (lf 12249124504285601153036) (lf 68726792429645)) (node (lf 43432789794823) (lf 12416622757) (lf 14832803989) (lf 69827377979499)) (node (lf 119307280507029) (lf 68723839311931) (lf 68725718556749) (lf 141304358904001)) (node (lf 6509813785) (lf 141300197728441) (lf 1153045214564942032) (lf 3408207))) (node (node (lf 1138699) (lf 103365704237220) (lf 12322920488879339945998) (lf 140203907735783)) (node (lf 113810124955783) (lf 12819292311) (lf 16577650839) (lf 139104664395965)) (node (lf 102814874558603) (lf 106115557138605) (lf 139103053717661) (lf 3260675)) (node (lf 10773348927599102173188) (lf 125908377215173) (lf 7449927751) (lf 3408225)))) (node (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 1477229061188665352) (lf 16711983305)) (node (lf 42334217707533) (lf 3154485265) (lf 123709085573321) (lf 2007157)) (node (lf 99516071190661) (lf 136902151184567) (lf 119311307448473) (lf 9445881521099733975230)) (node (lf 846763051944411276) (lf 69823216672799) (lf 123710025195679) (lf 3522857))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (lf 12416524453) (lf 129207314784459) (lf 16040943787)) (node (lf 95118293049477) (lf 7583637521) (lf 185823505596500) (lf 66528440393785)) (node (lf 100615985488007) (lf 12819341499) (lf 14967070875) (lf 70926889590881)) (node (lf 122608365592719) (lf 140200551833759) (lf 1843297) (lf 3211591))) (node (node (node (lf 110511187370117) (lf 1425454) (lf 110511187370117) (lf 110511187370117)) (lf 1053944578930204810) (lf 121509793849485) (lf 69826572574799)) (node (lf 96216999387275) (lf 12685058197) (lf 9003002018649834291348) (lf 140204713140443)) (node (lf 828746454143238280) (lf 68723839311917) (lf 139103322218715) (lf 141304224751809)) (node (lf 1946361873) (lf 140750441922748) (lf 194620672491620) (lf 3539279))) (node (node (lf 5033385995) (lf 1433647) (lf 131405532717255) (lf 140203907735727)) (node (lf 7600842263877932630150) (lf 16577388695) (lf 48934106505241) (lf 1153060609606779068)) (node (lf 120409073901723) (lf 139101174472877) (lf 9298167940976811278492) (lf 3326211)) (node (lf 99517145063557) (lf 47834058006599) (lf 2023655) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p700048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d425d86ad0646058c489813b030a001c313806e8d5b214c1be886106e2236426e84cf0d5a17cc3f084c3030a04dc48581628fc3024413c477b866e13740d384cf0bb61d9c3bd47798ef220123cec4cf0f3a1d9c2ed84b50976189c03ac075000a01ca3cec33709ba069c3bdc5ed0d59113e41b87e08007177c3bd8002889b113c2264337899e003c05c83370f3a09c44b248b38eda0aa4430479d801e02b4005802f006622cc3ce885e92b3143421048b3852a19ec33a88b28f3b02e4429879d12b125d617282068f3b09042f6862704ee1ab617083890d591e063c0879c92e71c5438b86d70db225c635b86b50fc525ae1ff881892c709341484337801e02b400580b910a61374267805110b6258c19b86a786fa25b219bc85b066e1db44b64337899e175426e81a305b6130c19b82cb030a0c8c2d5896a866f0b6c1648349069a0f7c19b86a7040e09da4b7c3df10c125b615d886092d7130c2f686ad040e1bfc13b86430dd125a620f89678f9220ca4b2c85310aa07ac0e9886110b21db44a885db096a01d24b1c16302ce00c44b0c00f00150176028805d0015257e0b1885492bb16a42e94819886210cc3f1c4bf0bbe20643f1444d87ca113426f869f0de9256e36785ed0c5d2566152885a92af0dac1bb82ca92ab18fc130495392a20dec1b782cb110e232a4a8c3e307be0e944434805900a177a470c3ab11c1253e2d48866929b0a9442f494b864e0b2a4a4c3a502e607124a3c431086a22b24a2c16300220474091806f001200bc4a143dd86de0e941ee494383060b2c1d581c091fb043c08980dd11b9017e029805f001523be24b88ee8937126c47e47b78f6e12fc3c087e68f671ecc16148bf917e21c2391c72310e1244e48981a1034e05d446c84c7026e14840b1494182fa0d4a48ac0dd122924fe342885e8f331e1c3cc477f80061e043bf493d8806107a3bac7750f7d24ee1dd82ca92730b0c2ef87b31033206440247c98f061f2214bc29710bd0bfe17f8144926f05c40d0480780c61f1a38ec71d10e11dee3bd87f3100d0fe62f783f8926b24ac42f493390461f6a3e3c0e90215057e41887c680470d0c0b881751182059c0af8135027204dc00584c70596133416e802292630a6414b821b049a0b2a497c1fd0bcd24b62c387169257184430e85e70cea0944149823504f124a624d843b08d1249e16187810f6d160e46e824104ae09e22bfc583098615fa45fc8bf0d3924963fa8923908e1f52490c2a310bd2446488804b0225247e128885e923b09f442e491b869a246613d885c922f123c43348c18096230238fc71f11a92456071800a91bb013446e471f8996131a302c71f0e42181443e49138a2e04e40b143d187a22182488c10f0226037446048bd91b22172306c60d1179243e16082a90576187e435869d10be187c42d490d896a218a485c32112130aec42d4907867e0b2a45cc2d5067e22e2462c8c505c21b4a482c3011207216c10d885e91cb108447248e790d621b415d88e692030e9c1d682ca91ff216c0fc827c91fb1a0434e46798ce619e42f348fb90d6218c433889b8d3a19cc33c889a91f30db41bc82ca91ef19fc1db829291eb0944479c61d0c22179a478c7d5108e1f0a477c43908d522563a4889491bf142428586258c4a218a44ac8a310b60a8c44a885e8cef19dc46f47ad90ba216c0fd827c8c4b189443644b98972218a315c62b10b51e5e3d682c28eef1ddc00147858f0a1e5a449c61b1125187e33d86750c3d23b60b082f102cd23ae33d86750bcd23a6034885a91cf189c42d48e58c4a218a278c4f709e20712471c2a910bd238618f83e0917f19dc45f48df8ce2179a3d3c8470f4d237602c800a91b720a43d8457b898213142bd48219046208233ec8670cfa21aa46cc38306e20b2a46bc1c5038e038c0a248d582c6059c01881468e9f1d3c43647fd8ffe1ff2469c5a30e3e1c8c31d86e68f3f1e1c3cf48d18de61c54467c839108b211c422483b907a20ea466c05b10c5232e1d583e091931c7c4384885910a20ea463c5850b0e071c0758866918b1b4c26a85ed0d61230e1d58137063a07140b185350996139c26348c180ae002a45fc671117b18642f348bb85da058a45cc2ed059522de031885a916b0e3c1cb885901d20722459c5ed0bcd22c61ef83e3074a0eac19482ca8ad302d405b885d0caa21921dec5a70d1603b4252849484eb09d442e43b7876e0ef21c3c5690abe131a1bac38706ea0b2a457c15f10a9146e288851a877b0ef416548ad87d60f9c445c003111612fa455c5d70bb6139c2ce851b8a36131a454c0e501be002a453c62910b522962fe846b08da18f42f785e69143228442d48a38c221a74338861f8c3a179a309c61f0c26179a343c6830d0e179a450c62710d9227e35086ca913b1bd4365883b107a20b21d8c3b110bd1f3e41e87ce9137186c2f348998d3a21aa44bc86b112b19fc34e48938c1e179a448c8070bbd223e33e869c8c5718ac431488d8aba131a3bec0030efa1dea445c7e30eef20643bb48898e3621c2443c31b064a0b2a442c83d0fed220e33a885e8f2b20f43ca47478e8e1b2a440c50f0a32131a43fc0a9049e09e243ec2ff02721aea43dc4dd05ce1aba10fc85b043e217a43cc49707ea123421e800a90ef216c42e81fd04f921d6047844890e7123424a808f088d) (ReplayFast.packedGroup 6 0x3c038803100d215ac42b8855039621640f088610eda01cc2618791058e0ddc16b83df075e1a744aa82768f230cec164894284fb215402d80690ace15ac42b81e110c21db44b2827c8ceb1e1c3c84629863e255a1fbc2950de50cde16b82068387070c42c421b838a2162093c76d0bb101ae394897280b7016c429806b006600bc02a885b0c36183c2f38129129901ae034805b10a601ac433889b0eda1714430821b0d2a049a10dc2bb0552216c42f80f31241049e212849480d701a402d885309ae132c237821b121e2184093869d0bfa18a430d85e7066e18fc484806a866f130c26085d90b7a0cdc1d281bd07560b2c19381628437016c429876d04362182128c8e910a9086e15d88a680b701a42b58857009e016c032800b10aa02a408288d8824f1d5410d869c820b03740874069820a049c25d8069021d090632b83f680d3049c12080690152230442a876d10c2078442b41298cea0942093c2410eda21844a28128820b09043b68861128a216c4bb84af024e00bc082846d08d60054047800a92ef09043b68861128a216c034885712ca0aec42984bb03c2073c42a896b922221624b2c00f01060414064494580d2215c120876d10c2018e0f081e510aa018c429493b91ba02a42c188f280db001c036490b8fa6208c42042958dae1b643f1425184a20a52120c06910ae0904485851d10aa24be0f081cb10c22164478c8cb11e124ae2518804921701a442b82410bb612ec47188529213004c007827891e3255c4a848cb8636232a471c1cd03ca077c42c886110aa254419b88b38756255a3f0c401083d1e2632b85a987d21162036c00900d9090626182410b511bf63e187cd083e11c422b45a98dfa01d425d85d700d2215c3c485a910b2072c42a47898dfa01d425d85db0986146c42a85d700d2215c3f0827d001e04140388033116618bc2f1869d0f1223660e588588fb711e4478841e8fab10041ff88bb10321f5c3e784568f1316ac34783af07be09c414847838f9e1f1213ec0750976043c0178071000e004c13e88b30c5d1c2639488bb0faa1f6c3c48783105620e442686c90de61c244b948bb88ee25ac23c427d8bc61a7413c827d051a0dac130446d817a11b2459c5fd0d391f86430806910ae1bf40f088548dfb216c034851d0bb6175425d84a310a61bf44b6479d837606f414c46fd898613041dd85bd0d4f189c18e832712ae24041ef462787c60f841bb89008b8f1bf443743bb80de14742618337037e06f41d28943064e251219bc3df07c20c744ab427b88da219210dc61b0ced04a642d81278576214a049c29910bd01ce003800900e101be003800900dd01a6039817710a6024c19b812700d2003c00580330062130c10d8129031e064c26f8627077606141a6834905220f7c13d43bb8326063c0bb885302e6254443083bb0392171c48743bb92a22184154885f07760b2c0fc824305d104a6039817710a6024c034800f001600c435381c1025223641be83bb04f7238c430412980d2024c007800b006201cc0e0817710a609ec09381a3023a04a403a895110c20aa43bdc85f0d5b0ed449d46a780e605dc049800f10b21a9c08e84d103322592353c07302ee214c10d833709be14740e98854843709ec10d43f986460cb4165427b824e130c120c881096a176a093c093066e130c0938199048222043ce424180e605dc4298093024e06643b68861066e086c26f851d03d6215210dc093018a003c1fc412780d2024c007800b018a0cdc093851d023a014c35641278eda21840348093001e002c039817710a6049c02a8908824f01cc0bb885300d2024c007800b006601d4459885f11ea0a5433a867b125e09da049c07302ee214c03484c304821a9c3b685cb10c2024c0d3827b034a049c094834d030a002c1658031055207241dd885e81271a9c3b688610482172c34c85d1096a01cc0bb885300d2236404980750552217c10d88f50529024e261811d012604dc45d81c88d4f01cc0bb885300d21dec42a811d00ba069c353885a8ef7090425a807302ee052403a87e110c20df41ef877b034a0d2444347e180e605dc4298241096a05243f080748ef70df41f142418ef6242c34e82410c3a18442f3863f04f1248603080550015242e039817710a61db4430877b0fc3242c30e86110fc2179a489c29510bd242e1208278900b187433c869c888f123c24a863d088d1dee039817710a6189c3bd811d024e04a403a861b0c1e081c2f385db0eda218413c87e184a2238a3bdc07302ee216c42986a7034d189e26188810a3a01d20bbc0b90c4d01ce0348337098600bc0058015001e004426f88810a3a05dc0d081a7036a0df4430807300b203a4490885a80e700bc005800f10a601cc49588e282ef01a4017800b0022130c00780938342069c1b8818480d3130c2608007015a01a404984bb0c4e068448a80e109a2176c2e987550b79024e056806902ee024a1fbc6a10de905de08e81a08127002400383f700d901a6056817700d223641658129034d01a605680930ef601a23cec42909bd1dee257846a80d30b14056808b0c4e0024003877b00d20fde314806a80d3130c4408091015a001c19b811d00d2137c1fb820704f11dee0048007066e01b428e811d0d5b0fe426f46278976043a19bc4c3099e137419b879d0342069c46c83710ef6)) (q (ReplayFast.packedGroup 6 0x8ec42d42318462216a119c23310b508de11b885a843b217c10e885a844f08ac1134225844a217a114c27f0451088e111885e8443088442f43c784fe06a438283c68d771af435d41478352051a0a2c14902890e360c386eb04c60e321dbc871076e217a19dc6bd0456052419d437390de0dcc42e436b90ba0dac430424d90be093442e436f90de0dbc43046e38dc621ba0bdc17b10ad05fe0bf8858875b21841d68870836f06dc42c43c587921c140d483c485170a2c42f428f851e217a1d1c85f074621821d4c8610752217a0dec1bd10b106e60dc8858836b06d442c41bf837e21621eac3d510c10f0e13f83c90e0a0f0a1e0c87110b20f0442f43b990e20ee442c43b590b20ed442f43b390c221641d98870876321841d88870875f218442c83af10bd0eae43083ab10b10e9643083a510b112362468866892b125443343bd90d221c4429885f077a219a1f9c86507e6218a43cc86510ce21e443143f190ca0fc443143f590ca0fd4431476f8dd61af42df87050d221dba369c6d310d9059e0b3885482cb059442a43d987b221821f0c3e110c109de13b885c8e071c0c43746ff8dfe21ba1f1c3e310c10f6e1ed886080e3052420b822b00e112f62df846f08961a4420b84bc8c63105c35e8691045618c2319c22b0d7a105c348863284f309e442e405590c6015442d406790c6214c033885a821304244294107820e214a11ec23d10b5056e0ad885480cb218c429806510a922c6466885280af214c02b885480c3218c030885a84a30944431405990b60164429404d90a6013442d42078456081a317c6bd082e08ac317445b88b6219222ec45d10c9110e2218864888b11bc2258444889311bc22444418882219221fc43f10c910f6432843d10cd0336131818708960332063c18704c6040c06340fd84fe06a408180fc81ff09fc237810301fd042e0858852838f071c42c41c983922162088c11110a5124e249886687fb112c1fe412d830e04b2095c14902550fee20b83fa8a2321a4288886c8283050442c41438286216209cc859027221521bec86110ba0df442b438390ae0e0c42e438990ae21741c4886e86ff21bc430837f10b902fe42e80bf10ad02e605c8856817b219442980bd10b909c6138885c818721740618864816b214c05a885c8b7b11bc38281a90b79040613f846f03520402087c10f10a5043608688528227044c429487f90da21644588860818321940608856893b2194429849d10cd126643288690932219a058c86501622172055c8650156214a05bc865016e214a256c86310a612b443244b190ca21a42588852895721ac43184ab10c912be432886b095e21a2259c86b10a612cc432451b90da146c43445798af2215a22fc45f10c9118e23188648aef21bc2bb88568ae3215c437857110d10e1e437838710d11576432855d10d115d6432857510ad15ce432857310dd159e432856710d117162e288688b9f173c434446188c221922b6c86510d215b4437457d830e112c2df857c8acb21bc2b288568ac721942b188568adf219442b856f10d115fe37581870b7e112c2bf45a190ce168443445a390e2168c43445b390e216cc42c459d90e2167443445c38b8621a203ac46f0b7e1c140d480748b5b21642d688668b6321642d888668b6b219c43885b510b116be43885af10b106ee0dd88588b5721a443885ab10b11dce434894f10b1169642c85a510d1167e42c859f10d1176e2ed88688ba7174c43445d98bb221a23b8c85f10a621fc42e45818dd6061c22585808ed71bac35e83c90e0a1a443b847538dd61c141e485bf0d7a1dca344c86d10e21d4c430468590c221b43b588688b6f1a1434485e6838307240e0853f0b6d250e15d82af0173214c05c885c905f1fe4390c831105d1c6e39082f90e3524be32986550af321bc2bc88649223147428984c68a4b149442a49098bb2176c2d083868f7f14f4374429985220a6431f87be91d30ca418f82ca8f7f17f4346444f8d6e1ad420384bf089e1efa471c32b0236059a46cc6a30d4225c23d5c761070e175a247c43d091d1e1e3c387aa881f118c05b80ab0016013c207842c82c7188c0b146c58812123a0b0c16110a9141644d86c50d860c4c28285ba91671bcc37a86db0db2226e35186a50b75223604189608f6f159c44647918952175c2ec855d11011ab62dc803d0381185e08980b7122a04422ddc7b7058516e60e081c709e6051225ac24d07460a4a1ddc02f074f023400541638c2e179a03ac5b9098a16ea037c31d129501a60e0885880b701a426584d700b612d425d83a700de01d41dd8013001600c40b185f1066d0f7e00780c88777016c25a84bb074e01d442d806910a6173c1ef83bb12d90f7e15d8861063a0c9c4ab82cb07be0d1c13b43bb8996135c0b184c309820f8434e82f70e3d0ce60fc82e8838b0ce435682f103890e9e034856b00b612ec42b88530b9e238a13ec96310bd018e313888706d60e9c1ef405b80d215ac42b805b00c621843b688f1125e1e4442a405b80b601a42b58857099609f43c8889b10a60794430876d0776049a44dc8c1015224423c8c0690ad6215c26584c3098221640e681cf10a62184460876d01521764353810f01c216f213ec0690ad6215c42a81e10396218442c876d0d3a09f431488b08d3b0f8c45983e084fb016c03a827d021e) (q (ReplayFast.packedGroup 6 0x15ea33dc86b0cf6217a45bc93f10cd1a0e42f868310e1220e441886a8ce7219c339886a8ce321c4338886a8dc31b8443746dd90de1b7443841918322215a0cec19d10ad0496092885682e7215c0b9885882eb215c0ba88588d531aa443741af835e21620d9c1b310b106c60d8885885230a4442f413f827e2162355c6ab10dd0de6430837910ad06160d481848243048442a411990aa046442b411d90aa047442b411b90ae046c42a41238246215208fc11f10a921f642a88590d7a21f209ac855026a21620a9c15310a904de42a813710b10c8642d832110a9122e245886689131224433447b88f6219a205c8630816219a36fc8710dbe21ba345c86710be1a2c43843bf90e20efc42c431d90c20c7442a432f90aa2184197885a864721b41918854864f2154193886086572154195885a865b21b41968854866b21b442d833510a905660ac8854865321b41948860863f21b418f886082ab055442a415d82ba2152199c86d10aa0ccc43048a5914a2192121c24310b5188e431862310b51856436861510b51b3e367886c8c3321ac30c886c8c3721ac30d88628c1f21ac30788628d2f1a5c435438590de0e1442e437790ba0ddc430437b90de0dec430437590ae0dd4437438190de215c1c088608def1bdc4374197832e215a1b8c85706e221721b6c85706da2182214c42910c5109621288628a53218c436852910a91896312886a840b081442e41fd90ba07f442d423f847e216a101c20310b908d611a885a84db09b442e420184022172216c42d10c5188642d862110d918ae315886c848b091442d41f990b607e442e41fb90ba07ec42d41ff83fe216a192c85b064a218218dc8610636216a443c85b110e2182455c855116e214a198c86d10b60cc4430461d90d6187442d48a1914221aa453c863114e21aa308c85b0c2221aa451c86b10e2228c42d446988d2219209dc13b10a904f609e8854809f218c027885280a7218c029885480a32154028885a80972154025885282fb05f442c417190ae05c442c44818902219a06fc85f01be214a072c85f01ca214a073c86701ce214a070c86701c2214a07cc86701f2217a079c85f01e6219a06ec85301ba2162077c85f01de216207ac85f01ea2162071c85301c6216207bc86701ee2162078c85901e2219a074c85910be03a4429456b90d215ac42b451f90c6147c42a452190da148442a451d90aa147443445a790d221c42d388668813219c20488628877219c21d886488ff11fc43344838906219a242c48510cd121e2438866881b218c206886681db219c42f80ed10a519f633e88708d03219c435868110bd03ee433885f01f62162075c86710a603ac42c467f90e2217c33f886a8ac321a42b088568873219421c88668b37219c2cd886882f305e442b446b88d62192232c46510c9119e2338864915321c443688ab10d117562ea88688baf175c434452590c61494434415782ae2152213c42710c510ae21588628a2b215428a88628a2f215428b886c8a2721a428988548a1f21a428788629103218c44088688847108c431452790da21a429388548a3321a428c88628a47218c434852310d914ae2df84170d7a14aa366c6cd10d9031642b8865018a217205dc85710ca02ec429426f84de21720ccc19910ad09ce139885c8327064c42b40ad90ba02b442b40a990ba02a4429419b8336215a0cac19510ad063e0c788568167215c0598852814f215c0538852815f219405788568abf21bc2af88688943218c42984a110cd127e4348867093e218a23ec47d10cd125e4328863092e219a254c86510d212a443144b790d2218c25b885290f721a4486886a894721ac43484a310cd12ee43588690976214a252c86910ce129442944b990d612e442944a790d6214c25388668b93172443446d18da221b21e9c3d310c1172e2e588688ba31744434469b8d3621aa34cc69910d517362e6886887af0f5c43047198e3221c234ac69510d51d3e435874f10e11d4643688690ea221c23aec86d10de1d74434474b90e221a43a5886e8ed321b4435876910c11d9e435886d0ece21a23adc86b10da1d6c437475f90da21bc3af88608e9b2184438874d10dd1d2643588710e9221ba3b1c86b10de1d8c430475790d621c43ab88608eab21ac438875510d11d8643588690ec221ba3b2c86110de1d94434476d90c221a43b6886a8eb32184434875910e118b635e887a8a5b1af420b81490a59098e20b86bd0d2218b2104c2630411033e13181870206112c06740c9830e112c08180c890eb217c45488528197061c131844b0206032a2b4c56910a51a3623786910e0a1a32209c4170825104620b846f0821105623784148d0f21c4343885e8d631bac35846af8d7a1aba248c49110cd0a4e149885e834f069c42b461390da184c4314873889621cc43346e78dd61b9a372c6eb0e0a1b92347c46f10e909fe13f846f0e0a1a3a374c7050dd11c9639288708307061c0c1438b8dd6061c1e4838a830306a40c381808347068c42b419f833e215a0d0c1a110ad06960d2885684b7096c42f425f84c6097a12ac25510b9233648f885c851b0a3442f425784ae2172127c85d049e217a12cc25910bd097612e885e84a7094c42e426184fe0982380c70110dd1bee37d886e8df31be443742398472216a143c28710bd0a26144885e8477) (ReplayFast.packedGroup 6 0x2c44a9c24f1231254606187ac845717cc115494f91ea24621ddc2930776024a4a6c2bf05820ae4156837d018a246448e824d049e23340fd81f903fa221c165800b0bce0c061d489030bfa24c401b85ff060122fe30482268e9f1d3c45f494b84c209da4a4c67d0929251636c86f2928716d424949418a16142431547a5907a1e92497c75b1131248627a841490d707c40f481dd10d6044a488c59f10a52426279838691c707c40f481ef03ba012c47148e982e2067a471c86712190306060800a9127069c04281a290e715b4438c8a5113121be0fc886490db15dc2b284c690d70444059890090d31314273887290cf029c059800a90cb233413b486385b60b94122486185aa0b74122485f8b5e060a42ec32b10b7046c457485982e2071a382c0b510e9097612780a904e90496092838504ba1c1416082bd055607e441bc91d0ee202d446e800b043a0912382c125070a20dc0fc827711ea0b1c092883703f20e1448e82770e0a0aa40f480b88e0b021c47a82a904c218fc3824837824a0e1416382a3057620dc25d87610e0a225447588830bda066a41bc1e9106e0aec1518125070a0b1c42b891d12320b9417182030402093c46686fb11d621d4005819b0bce1b7c1128093078206140cf483785760a8c092838503d2215c48e820110ea1a6c08747d38c361f4a408c8cd02c51f4e15182bb11d612e444c47af91321c6e30d88ea8c6702d443a80a90016013c088425d824a0e1416b891d04ba09dc15188cd10ae0af416d82c70c66066c0f487608e0b12ec3b088988dd31cd435a87168dc3230408846dd904620442fd4633824a0e1416b891d04ba0aec42b82bd112a07a425d425d824a0e1416b891d06560974160863285d311641f382e88d57208c3e9425d865604941c282d7123a0974154863383c202e22bec6ad03920f1629f818284bb0e1416b88f504ed049615b82af024a0b6c16a825d0e921bec36e818684bb0494157832b05aa0b6c15b82b5053a18740c3823911d6097432186fb03de1d8212ec2c5058e0a4c48983c501d108ee04c810a83371bec38185390dd1049615782b7056a0a740928695033507fe41b87af0585066e14e82b5056e0abc092876103360774074419b853a0ad415b82af024a1a6c14e82b5056e0abc08888dd01be061c11d825c824b187c25984bb0c661aac0c3870503fe0b7c37d87030dc2135c2be819b024a21d4085470584762374083825d84ba244a355c6970c3d07fe30f86970c66187c25d82c5030e07fc0f4837485d3116422b83e9103107fe37d82e90c8608d40ff8875122518ce30f84b9114212ec17386ab03de22ac319852b02cd18ce0f788ab02ce13b445746318cee1c6a2dfc6330bc218c22dbc96f07c60e8c443446f90ce16dc42f41c18e0a11bc2df81c110b1215e4a188568e371c6c4384855925e215a429c855122221a23dfc86710de242443446918e0a1efa14cc46f0d22217c38282988f5721b447488608d7b215c42a88e310b518a643588690f5621ba247c865091e219a20bc86b1126218a207c85310ca103c431416390c6058c42d422b845625d219bc22b066d0f26430885d0c5221b20e2c22b082e256a02dc86b10ba016c434414990be0f240a486bd038a2162475c86b11d6217a1fcc85507f221b2470c86d10b22384430412790d62184093886891e7218c490885a8d8b218442d886f12a6216233cc85710c2252442c417790d2215c42e885302ee21aa225c8670d8a218a1efc8670cf221aa0c3c86b11e6216a081c1870206112c1ef444790ce112c223406d8292040c20b806c8cef21c433b886a8b7305242dc88588d5b052435688588ef71dec42c433990b60ce442e493f9282216225ac85f10c212d442e427d84fa217249dc86112ae217249bc85310b621ac49d885c80c72184438885b00c62172478c85d10c22164478885a900b21ac42d880510cd24ae435885b10ce24ac434446d90ca214c236885c8c4f2174430862710e104a6435885d0252217a3cec8590f3a217a082c859020a214a34ec85d10c21a7442c48cb90c22164465885a926b218442c895110b5017e431805f10a90f76430886f07ba216230bc85910ca185c429406f90aa01bc430405d90aa017442d46a790ba218443886a710a923fe434885912ba219a3dbc8650f6e21a2039c22b082e0524039479190ca21a43c888628047215442c88530046215a38fc8ff10b906a642a81a90e3d24c642e885f1262216a306c86b0c1a21b2494c86b10b624d442e48dd90a6237442d48c190a6230442a48ef90c6219c4778864923f216449b885691fb214c42d88fd10b10f461e483d08c0b21c435e88550c0a216248ac86710d624a4432458390ba216c2c18852893721ac42f886709362192486c85512d6214a17fc14905fd201e42a885f10b6214c40388588f8f214c42f87c710b12406429891510b122fe43588bf10d9223e4388867111e21aa46ac85503522352472c86b11ca21b2461c85910aa230c430489590d621c444a886e91eb21ac42e885f11ea216a47cc861120221c2469c85711f22182375c8710dd6234c43444f189e2216244bc871112e217a476c8ed10a9237e46f886a918b1bac462886c917b22f442b48d790a6052446b8858916b217c45a8852918f214c463885891ef21ac42f88f710e115ee2df844b0dd6)))) (q (q (ReplayFast.packedGroup 6 0x121421d8481091a10243db846b08ca020c00d800a890310ec21c8481110221e4216443b807600dc21d44858b4212142cd87b7098e0fc4232443b891a10e421d8881085a17bc1f885e709f2131a22ec491081a102c20487b7092a022421c843b08ba002c44084c70bce005c2f684de892b1edc24984650b36288a248c4950922166c22e8a0e901f188430a85e68a031404406c6b70d91202e2d087b690131fcc24a8493081a102421e800b0f6e1ffe1fa827a8fe716842cd87b7098e1fc61f8827a8fdf02c4061800a8beb00842fa47bd800a00dc01c885d048a17fe2f882088a2b147c28a84c689f317fc27c471f8876058a1e4c3f10a3e10b2112c3e1079225ba111c3770e3d080611282230016080416540238326008a3cdc7bd0f351e8e3de87a28f1f1ef43c747e58fe61f923e5c7f30f950b0e41482c28fbb1ffc3ee47ed90461fb22fdc8310bf517ae41e85ea8a6720f429944c9907a13223f5c8470fd51fa642387e88f63211c3d844e5908e139231cc8170c711fb640a86388fd7204c31c45fb901e17ea3f4c80d0bf517ae40585ea8bbf20242ef45338fde14ca3f3c7f10a651ec63f6853289cb1fac27244c98fd2132225fc7e7097d0b0e3d882c293d7243405488c113b51bbe39486ee93bf195c5064995858e2652375c4c50dd5008e0c88022918f27ac50f43dd93be276a11dc75f07b9027e04f823a88c3162c463440f88c2103a45ac3951169267e3b28a24893f127c4cf4a218e9a2882504c74d1411266e34289aa91c71a244cd48a9895622623a8c75111511f4e15e87d288db12cc23647498e92228a435c0a7123d13de471886a85ff13dc17f4a3f875e0a5a51ec90d0156230251dca3911a60c741d583e0947325bc1f183a500dd221644288b2818303d400540af815e030251bc11d098d158e2ba8563098d28d608c81a09467226c3654a31826e0722517c3af01f6024a516c1a7034a04640b8800a945703c40054a298d4a1b1a513c535098d289650a87bf0abe214a511c3f1098d267e4ce899f1101288650b8a1f06f623e2504ca0906f60dbc47c888707c1281e5038a08943f25bc1f0836f00dd287617681a5034e0d2416c82ca94370cbc1f149af935e16dc18d88d294330dec1b782ca942f0f8c4b7832711f1281618e8a04942b176c2eb859b10a5284e27d85070bb12486216892102c128462168161023a0ff2507c881085927de4fb81a28b3b16744404a0d87d209044858458941725bc1f082d5071a0b2419d4a0987c625bc19288f88f0711643c18420940f234c18d8a05875a0f82501c5d90ad615842d184c69403134409549ff833e15dc09549fd87c60f8419f83c7058a0e324fdc33f078d251e22b894708b127e61f3842093ef175c29f818491671ca445949f587c6274c4b749f38d721b224f8c3e3115e0b7c096401f8ade007a4f1c467016e02ac43a86e088cf044c08780df1181007e017801f0202002c00880150342119c2a089e2803f023c0458467003e136c0d049ef8bae176c273852d0b7b130c2de4861860e1b221a7c3b113ca1c74049808d069e097a227c167115e2184276821d028d083e10783ef089d27b64d7806f07460db44b749eb87520e8c03782cb06f60f8a4f4c5d70bb6167442949e78682097a401c99d133e214a3bac4c30a55083e2ef84070eea200a106c20f041a24e24d7c3e3135e0f824f2c3b10525278e0d081a708ce0db421e81848ddf1bbc35f871293c30db40c249a18b3e26824edc11113b6044a4efc04f1162240400580a9021d277647e89cb13b702d448049cd93ae230408889cd0225276605a800a93af02a4070810e8fcb1f9425f49d58d4a1bd24e9c2ed06760b1c1e34261811a0982228c47708a210824e8c37d0172044c08788ab00ae2304046808b04ea067c1718206939f02a44e6c0b501ce002a001c457086a10cc00149cb8222043c05488dc93931a74037836b074a25ba4e3c37d075e0f6403789c5849a24624e1c119033d2706126806e936b26cc037836b136906a60cf857b0a7606a24dfc37d12dd12d6443821f096926f622b8459086610d41f483eb000526ee34e83c910fd26e61be83e2936f26cc3d583c9136b0e8c4b749b387c60f841d4893a93630ebc1f0483585920b141d48834935f0ea446949ad89ee1b4a4d5c99707460ea43d588d307c526a619488f8803f119c0d0801f07f5269e0178100934b167c2eb49a38bb617642b5856113431694263499f8ac2166c2eb499d8bb617642b585610b42131a4cdc997075a23e4469899986520f8a4cbc3e112de0c7c46947b58f6a0b0a4cac4c70ac605ec4c9c1a50346005c09547d58faa11e241ac38d07b5033600780cc8f2f20d43cb4991885e15124c7c95f025a26360b2801112bd262e07884929313149c2ed49878b36131a4c1c3a51305236e16188db0f7526161c083e287bb0f8c47083dd06f60b2a4c1c3ab059526061a082608beb17d41fd497f8be2081a4bec2e50be608224bdc3a307520b2a4bcc21d025304a40c349778762024a489c91301260d1c12f4975830a068a4b9c08d123125b6321834f04c125ae2a1818492cb233448c496392ba002a4b0c0ad017e002a180c88706020b2a137c24d04de221c122495d815a254a3d6c0bf0f590f160e483c500d12236017888c92b7020c148495782ca22bc268812c92ab) (q (ReplayFast.packedGroup 6 0x5408281ed03ce0cbc1be80c509670f641118982820b005414f801f08be07b40f384b3020922c635286db0dae24e2082ca3b065e0ebc1ec88d3120604dc34a80930c3a061c077805d020922a63408a2e90e7178c2f0827e89670cbc057813500a222bc0b287bd09a212cc273852a8fc7134429547538eae228a259c32f00a204d43a988ae82531d8c362401f802a0aec00a845f003e12cc3f782a9043a03d40944753831e070a347c21d01ea024a00fc01f002a1a54487401f88be12cc44c854b003e24a43a981250ef5152e154801489670ad400a446d8c8218b4380445f83b60052217c3ff0fc50416457885b0232047410483fb048a11a410e84430015007e0c38929119a0edc0fc8278802b12cc00f8015011f185c02788b1107a24040874015803e12cc21780150ece023c3db85110b4a1762047c5db0bae167c28d4015885e0054259801f0c2e134c047876d020a03a41d7810f07c225bc055883d05aa2374019833b01260a44164888304bd0416259801f085e185c08280ab11ba023c3b6846d1132117c27bc5fd0c5e178c13f4105885e023c3b684b3003e134c00a8617020a043c43988fd01d613e427b8a0b037e175c44c84690c7a1a3a27bc56f04f50056259801f0c2e02f4082810f120203ac27c801504f510be259842f0a96299c259801f0a9603a452782af09ed152e217801f0a9622a43b489ba91530a8c27b454b885e12cc00f84d3053a1da4470887f03c6234a27bc8a1085f007c259808f0c2e10bc07483af021e02ac05e883d006600c4049829100d2220c26cc34d04bd10be259801f08da1ccc21780bd0966007c30b846d0e6610bc055829b11b910be30b84d30a1223f4087807301a203ac27c85870cde11a413d842f0a8e11dc49285c0811f023c05e82af003e02ac2598a5089a728f430b408f8966007c047849b81d2043a047c4b3003e0a8c47e401f803e023c31240b78a962512047c01f08da12cc269808f0eda22a430c88a7082e186c31d863d093602ec05b80bd107a013c088803b006e136427b8525079217d226cc56d09b113de4fe89d31415023e00f84f7011d1ba633586e8811f12cc00f808f101520c636d87149017044c087871b916221d230cc71b115117d652481648b070a6c19744d394c6134a26cc6f90dfe119426c82e10d5d134e00f849b8966294a047c01f0546229a00fc4b309a6007c04784878ece297a047c01f09a611b4259808f0eda126c4f189ef039615ba00fc01f090e299405e448789a6121c259801f0ece291430c810e890f298425984d3003e0a743b3889910e218342b3863f0c7a17d2241c59b0a35007e269846d0966023c3b688990bfa117c13f85e30c5e007c05d80b7015602f441e88dd022200e424181cb065d120e4fe856d1061007e259808f09a61db444c85fd08da117c13f85e30c5e044c08788730b06007c12189fc88bf202c24380b7107a1a44088803508be16843db848288bf175c22f8916811f134c25981cf03aa02ec2b78113021e2304047846a8beb11a42fa827894d7153c4a248738ec221ca534c6cb11b21b222acc6a30ab21bd2533c76914bf297c44c4a6585362282269c4d314c7074405d4a61853a02f2497c92f14bf220c30644d38966134c0874a5d854622aa4b9c91506fa25ca52dc9030489134e25981d70226245402b808f08d211ac2698a598bde0fea30cc76910e2226430c860d11d618f423484d307f6295e0028007020129563b48a45948a2262525c92f148b18641ef49159182044a27bca45017911b62598915149602f4438875509ee11b24a1c5ab0bad24562598a4b122a250c05e810f1202037400a86168c8b07ec13c4015802a004c234864504f1294e20b8113009e22c4214800b088611a248ac915149602f42598a530cee19c42f785f108d209e404a8a4094a712cc44c875503ba11b2322c6451481245652580bd0966294c070869101da044c27c8013122a260613c89811239294e52584b3149f02f40874a4b88da292c2598a4f0eaa226414e867e949f12cc23682af149e02ac528c8dd0c2d293e14e80e9149d250e259867d01d6250c22f810e949f04340f788aa949712cc23682af14960a74526c113021e037c46e4a4b88da073c05d4a45855e229a236c4b30eae226433f86770ce2061c2f78a45053611b2524c161064e04b2522c4b30eae226433b85ef0ce219f43478a4501791a3e23485370d1e043a523c5130bb129163ab84b3113219c40c38a43853619fa520c537089128963ac8a0694471d644f44a0f874609f24d9c9b30b6e0c6c49d4a0d93d2175c2ed85a3099a14b227cc02f09f1278614882970c121a324bec49707e61192452c21d065e014443cc5f10489031e0028009018d211e0028009018e1274073804d022120f605b80ab001520c612285f112fa08241bd87028fe71d7c1c089970dfe0f8c1a587aa8d23039c070800a89031be438183450d2110f624c846b087a22943f988f309022022414c4970e3e12322b9c5730fe1208e1be891c902f1a240314815834e27840d048138b3610e448b480b8bb6202c2ec4487821e044c24380e701c211a427cc01500151256087811301ce0384248c8b100151216087811301c22372241c5a10906166c26384cd08c911fe23f840908ca006c1f983f1098e181c20685e7001618ec04285448877) (ReplayFast.packedGroup 6 0x97c16581830c860652137c3af12de1d343af83d901d21f741488a3f05de18241138005001200f401980690392042c088853f08fa27840e080210c76130413782cb0306065616d819484df0b1c0b9833b0be908161d7837f101209bc1028291147e182426783d912de0bbc3a68227000a00f401981c9022211f44f085e3066e09da267c2bf04dd081613782bf040a17841bf83af049a09bc517880907b225bc3b284cf066e24740f180b8899f02d4085822180262472102c3af06fe093451788cd049e09bc40485e7099e024c101891d040a089c01e82bf0afa02e2102c37f075e0bbc1ec4203849e093410182050596088400544cf919a179c127824d04de20241bf83af099e0b2c354891d040a002c09f82bf021e25bc0e4874d0d1a11f2354c37f07b20bc403481c9057e14fc0c180b8899f179c1bf8203123a0dfc1ec896f00de1d940f182bf017106560ca870084df20241bf83af04de093444383d884df09bc1bf83af052228fc481821f043a002c25a85e70c7621bc26744b583fa09da137c37f03f609dc1d781fb101a003c1378903096a005c1bf824d119a0a2416585e70d521e42137c26f052120361bf891c90130dfc07a80ef0016202440644b5843e09142fe84b4901b07ec48e8277001e0a1c1374809857e03a23eec76512dd0f6e3d5875f07b51e46528888706711c9602889608a670df410d853302aa16ea37cc4cb0a5519de00c80c8818303bc060463d91a6067446145c58b8220bc44f45bb92c2067a2d1c8d307b1120e2eb84830bb513362eb85db13de13344d0459f9346175c2cec5191341164601b800a8a9f1694523454b81ee28aa0b5c54f0b2205aa299c1350435147637387248a23046c1bc81a6899f24fc1654491809e1242257c119120105ae36c816b0a65112636d86d90b750e661cc8830885312bc2b684290bb6283426184cf08ca1be40448641089113fe1ff84ff083d0fee1fd87910b461eda257c7510f6e168c28885d8885327a42eb85db0b4614b220ac6a10de10fee3c8859d0bb50ed629084c68717260c1658137038103f604180fc84e31b5c3328714836713f440641058d46140c36540b188021ad43f4409587fe1adc23c87170fba213a010c1c109ce072200fc6a30991005600f84af082a02c444c80210d02220c47585ef0be200540828870802b007c25780b10042187c00a82bb082a1fbc06280b1004200540e680f504e1008600f84af082a02c444c85fd07160ed44388567012a09fc439863f0c7a09e448c846900420b741fd81b2812b0ed420a801f095e02c444c86770ce217bc2f8846904f202544c043b5802a02c400f84af121e10540628015039a10540588015054a23c21c5c01f01620054152892a83d710a40d340b1802a007c3b681d90162007c00a81eb0ed906ce10388a68163007c3b0876d082a12bc2a5838b016203144c388090ba6016c08e816103660682058c01f0a96105400a80b10769136e3018226876b1db415d88f48163007c2a584150eda1d841c58925095e02c43f78135076a17242cf880900b6058409184db0ef6119422488cd1106298a1dac4150fde04d42a580f50186007c3b68761071612bc2e983b50386149428e854114b211921c5c56f0f6e15742e28139076a0e2c127824d0306070c145821a876b02c43f780f50392070c1da81828a97007c2a5876c871709e448c82dd07160d0c19f821a930f15bc429898702ea03bc07a800b015e28d24c3c56f0b92214c0ba81c302ae04d405781a0924b12bc07d86810ee623fc249843910a5247e4d2885291cf232c46989348e1b1b24365870d0d461a844734415802a0ad400a801f0eda12bc492829f0c3d0f2636b86f280bf13dc44c40538ba620242d2811d00a60f240b08601026a1052029c05300be02bc48f48099342174a22ec6d70e2910ee21d845d10111a562d089868c3314942ed44ab8f2216942cf87b71102176a214c3430309109e15d88a6803f007c25584290c3200540f881db03da079c53388a7082e183c34a842694cf271c0574a63852e00e41494427875e109c037831d04b628fc14980f5044d110e0e181c90692060a21fc3030d9110a600f8015054a229a213c427087e110c28a805f02ca059c09c8a36884f11a423584270852158c09c816494c30d5418183d892730e8438b48e78ef20a543d986b90e25196635086590de9007e49c8015003e239a528c77b126124e600f893914a21da44db4a51803e005415288a092730054158893892ab02bc5164939803e2282494c77b01de0a5a47ac9290ef607e447a8278803f007c0f88014877f25444aa800a87730ee41df82ca8603088c4a889551232247400588cd049a07f418085e6803f24e400f801503b607b45284a5387620ea40cd82e50595253e1be894e94a31a6c4e44939802a0ad400a81e7127129260b388af09da051a51dc9030125117e352845e92730054158801f12721a6c4d749c7875e04d451d4939853e005222fc3110d95007e00a81ed003d04162348279049e290200fc01f002a041449c8a4908be29440f389c694a30a9400a4a4f8d421b0a524c939002a079c0624271875e1a744b7893b04e20bbc1484a3d826a002a2d8c5ad0b62131a51dc0f500d205cc0c98a2f80de0f624fec763128b287c51c83ab143124e6082892585620052082c01f08be))) (q (ReplayFast.packedGroup 6 0x5b425380e183ae03820b6c6a10d461c1c35b88450cca206438688d902da1ec231bc6a50d950c46381820f071e00542c4819d109e1ccc04a87630aa213542e087f90e421fd442284e50e2e1c4c31b86db149e177c4938a290e06213c04a87630b1200540ce87330aa213542e087f5108a083c1c787130db6139438b86370ff21c8452785df124e0f543fb883b06220c4c4c388ab01c2196c253866f13491c0e04a80150b12067442787330ec6154426a85c10ff21c8427286b910c21a6c070420f83ae083a324c3e7003d18e636b86490c711b5632b85df0dae18e621986650fd90e9e089810f005e004c1d345e18222043c027886685871254433804f01ce0442107c015033a1624272884f0e6602543b1855109aa17043fb883b05d60f6418187f90e421f3c3fe80e10972129c107806f087e0cf435b86b9020a1b2c40c82950d4a249c16185df0cae1eec332845707be18e4132836885d70d54469837d05d6196c1ef420f913e298412040e18e6615442e087f5108a1fec3e489330fee1f3c2fb80d101c2083c08984670086019433786d50bc1083e06885510e66026443380b9004a039432d89bd074219bc22b8459125a11e421884330d6e083a2fbc10f014e1b82070c0e10d2202cc48a44d58a1617da1efc2410de622c437a4095812a25bc1f088d303ae0c7204ac015033a1c0c42787330b120e3c26a83550702234c1be82eb0752196c3f98095113217f444283df0c36141c2e087f70d5e20ec1e448858e6609fc31a86af03ae17dc2e046af8e661fdc3fa883b108a02dc37a88d90e2d025639984b9094e141c06d85c1012a221226ac38f109e06741f182ed09aa1abc16583a3127a1fce32e866f0fe524f61f1893d03ae0cba49ec3e3060600540ce8703109e16244fa893d0bef141c03284b9022617dc088493d8e6617042e287f50ff22114390806b0d461b2a357c3e303ae0c9a26ac2ed09aa0b1c19282db078e066c2f185e51106226431784b889ab0b2c1a586fb0dfe13542f686ae8e07151c2a888e50dfe2614381896f06960b6c176806f0676221a427c1d7109d23962a885530701178649987c913f222ea2c4c58b0b1217843ab87f289cb075c0ce84e50d6a213a272c1d709ca213e3ab8a05142e20ae0e888d289cb075c0ce84e50a0e019425c8111022607442fbc5070972019427d801510ce02cc01d80370c362842272c19d0e66005427287f5105607442fb866d8aa217022fbc763087e2612272c19d0e66075c42284e50ec6231c336893889cb067439980150aa21704422819d0e66075c3fd87f90f921c8427284a7109e1c5c33685f701da0444021841f00c9213e253838f074203b43408467052e021c37044e5908a248c399866b0e2e1c3c1cf839b0db21b0c44d840509ca06ac23c47f3894e22620cec1d103391b561f484208caf195c32485de833b00543f984190b121da431289ab132e036c47180750cde262439681d706660f8c1aa837d06f2234c32d893f05f2067442784fb0a42145c2e088e5098e1fdc3fd8043107624cc45786f308ee064436a8990909f257c08e884e91cb1cb42c480150b821fdc3fd883b12661f2405b847908ee24f41ff843511c906763b481d706660f8c1bc893f06fa26ac0ce88af053622aa472c8ad11c926264c281d706651fce2a385510aa61fca022c04512790b8619983e312be059c018893f05ee051c17089ac918b0ccc1f0479787361ed23c5c69d08eb0f8c22ac1d106f910662538a54831b149c4628988822f1d5c35340798f2e1ecc3c58777086a026c22a83e70832045c23a80790319291e25389cc81ab19bc1cc87b30eee035421a8476945f162c2c384a7145703ac08849ef93de24ea513c7c7075e02a440483d9101a06624f7c0b50152066409d800a934b0df405c83d902161f1c1d4887501ca26924abc2c505ee255a4f4c867026a216a4ecc34b0dfd269608c8a4883530ecc47c811b035214424c3c2d3059e1bd20ccc8af02ca134416f8017025a0662492c5db124a176249fc3e307c20cfc17b82ca925324ec1ec492589e6289a487c4fd07fe1adc27241818016060409a49098272131a3aec527002a12ec3b388710eba176429a85808ebb149c3ae898912121762461c397072a03a2438c4bb0ece176a427c6d30bda1ac2418c5af0772071a417c0a913b1203609a81af001602d4085480981d21f1c03480a9016a28f23cec0eb038d1e460cf8137117919f605c8389034917862c585890cf9136648881c2840b0ebc10285e106de28643c8874d05720acc267c0e91206024c148863f04be133c04381c709b2043a3c8c5e11432081415c83af01d226c417782f101260a44034863f099d1aa609c815d070e1752346c33b05b61c0a304c0ef001517d63b981c68bc3081415c81948afb0b24163800901de096449488bf0521136e26a86ae84df13d40a24239852222fc51f4195875e03a41ec896f0e9a0654443826f047201a2137c31b065e221c07483af04de08e61a68239052109be07481c70b721ab43ce803109b204420cac3af12de1d343af83d901d208141378195012618fc26781c700d20bc426d825f145e00242dc44db85e20ebc0748093058e096419d86e109b30a6423e419584de0ebc10283d901d20bbc0ca84da899f024426c419585de002401e803300d20724085834d0a7e) (q (ReplayFast.packedGroup 6 0x193c2d4451b89061efc2af851a8af3075c0e88579102b001c08c8057003e069c40a88d3098a130c29588ec908f141c284801e8c2b0a9c102449d908e127400a82a701da1852423c49d14ea299c2428847107929d624e80bb090929ce2f28912930326042f2c5e30bca098a533c49d017a121252ac0ed022127c62868a6892a7180c13148cf817a0432348c691022120ae15b8014843308643c085de8c2b043c30a80148def00bc01a891688b7116c29d83f507e6002c2f3863f012d1b4e37988cf0e1d185615980bc89e70a8405e445b87e2116c53344dd915e292417d824488ab22ac085418d89e6257a00fc9530c2a007c0e98685066606341ec84dd0da620ac22a86d111d91156199801f03a61a140c683d909ba1b4c41586f70542115237bc87512062952369c05711561886153887489bb007c0e98685066606341ec84dd0c411ac6159837c82770f64084813a8c430f644558620827704ec0cc4621821606640e8813b8b4604ec4334615803e1a14199818d07b2074c26ec2b308a90be615381d284130a9c315418d803e074c4bd82a7003e25ec368868507a60ccc455816502ce0bdc1658347031a0914310801d04120744324418d807a1854114401f866623141f1897b11f20cfc1e382f905ea007c0c6852105c21374150837c89bb24fc1f1838d054e22ac12281fb13e10b86150837e831b23144bd833307c60cfc47c83c705f224fc17086d30bda1374358898f1309007e199801f0976149c2ed818d0dee1b4a4a9c33312a623141f182df14c60b8400f852692a71a144a988ab0da2074435e4953858a1a24163833303a6298c1ec83c7056629cc46080a912a529ce1628689058e0f1c342833303a22692531c2c512760acc15088ab039915262a4843108ad19a6219866908ed05e60bc80a70349180e3018244945307e416282c706ee091430182630452178c004894a830328a451e8853098e059c0b28121026e06040be82ca945328f40ba8a2884db09b412246078eda0cbc4c183e08827181c2094a2990a628a42634a3d8272144c0b24a1794de068a4d6c16702ca047c51e493189b6298a0fec1f903fa25ec49849978e3a0ec44f28093011a190c12f493188de24c2431c5df0d72249a2e6c00500120322227c2b912750ed628b83b48673091401e826d8c0608a20edc93b06fe240c3b7824503fa09cc3438a1683b30cbc12281f903fa26b44bd826c83a7136c3b641cd858a0b7c22740ad83b607340ec8a61015a074c4d782d185721db20e9c2b1015b29840ec81cd03a6076c4da876d015a173415f837d065e26b41ec83a912f61af4168805c815b07640ed8a6103a626d40e6837d0a2202b44b0899707aa25ec08d8a7300ba0874431833894e7074c0ec8a6103b629b44da4997936a1db448dc99707b114461be81a50a2225ec1ec891b00dd280e3ac8a030bb517be19786bd12f629c42d1820914b50ff621685ef07f9298e3b68a6294e30df41ec4a6f8ac215ac2634a6d857e1db2533c44b098d298e43d87ae9497128c52548038946200a530c2ad053e0aa415284db0eda07341be81d314352966457895714ab00741224a4f86fe226431f863b029d28d600a8161085a046430d83fc8b2f1adc2cb8716945304740b345bd898216f20c2c34d012206122f9c5f30c5911b62f1846c942f058c466827903f208d41db8292887712a421d426d84da0a4c2fe826294230c1c18987b4940b2104410869293f31a144db43f78ab20fda4fac1fb04890fee25483fa938b093413a49ad865e07e44bd83d8932f0afc197499186b60d943da4989855a0052323c1f9070a2472180c37f06010f2632383c892bb1dbc4d943bf843a240c49d83be929f0b0400a428783f609141438278927b0afc00a490986e60b2a458c3b112dd221632f859908f121862d585d4885f10042174859838e07240ba8908909f154432d84588fe7019451544df90ce043a0a9c15309bd03c607888588f23054c3c844e38d6e138c38b448b8912122c0e182f7038d1fb60d7819e8f77007c51547b98f72174c2b084c68f7315ac2e947978ac205d40d0470d800a219c51a470786e62712381c119000e001446088671492069c0cf82c90ddf14ec0c2466583ba136a324c0b9123116462f188cd12ca09dc05a82068b13257446044e586ba1ed226dc1db003d0c464b783e305da0c4226ac757140d0c661cf879686230d1c1e342e587d61082168c93b0517093c13b425585c604b2107c25506a5053e0a78276833b233414b416d85ae0b6c13b891d0df6021c4b6401f83a2007a0a7c6fb0dfe0b942f984da81c313ec285850700ca12e40898111012b059c0b28083002e164200fc19d109e1ccc2c48015012a1d8c2a884d50b821fd43fc88450e42083c1c7816d0e2a1b6436b8a690e0602543b1884f002a16240ce87330aa213542e087f5108a083c1c7816d06221adc3fd87c90fee13940708715002a12e4145844903fe0f9c4ac814f003d0a2e41d82d1059e0904324806a83ff1b6c22481ff07ce1ee4210822d063105b6188820f071e00540ce858909ca213c39980950ec6154426a85c10fee20ec17587f5108a1c1c0b686ef0cb602e448e8919074e129c337895d129e0a2c18b88c1021505b6188884f041e0e3c00a819d0b12139439980950ec6154426a85c10ff21c843fa86370d96) (ReplayFast.packedGroup 6 0xc0c41d83670ca6029405b853286830e940a98253032a0f64253858307ca05f407586e0803713ec28380650cca12e4088890d1202038c00b801a832b06541d2815307b20cce153832e832b0e940a9825301d206541ec896f065e0ccc3b78341056609321a0c3a5059228fc1488719117e04d40e4415384a60e941648343127628641a085ad02a615fc09a860f01d228fc14881c7117e0d4a307c15305920a8449d457f80d2155615080e882a70d0c12983a502a601a42aa80e882a7094c1d2815307c20cbc1a082c9127604d42bf80e90471160e25387ba8aff160c1f0401b8036183c4904555874a054c1f082c90b0624ea1f2c05702b2149a0a9c2c9143200542bf893b014a094c2d6873f0aaa194c1a18355074a0f5c3ab80e108c217043fb87fb0fea1f3c41d8933108a116437a83e50d3e19dc33d80eb0f3a129c03485b10222056c0a9467b8cb2194c2ac8757002a0294337829b00d60a043ea88a68cef0d041a183a5059203a451f829100d219ec34c8135044e22ac08845ad84a60b1c2d685cd8ed2204a2d6c2c9068224ec1a18253074a16b40758069026a0a8407583a5059228fc14888b7117e203a2d6c2c912760d0c12983a505420acc07488ab100e04440348135107a12f431545338c961e42129c3a50592079c4698253129a0f621a9c32f074a26c41ec876f06821c6451f425392aa0e94163836b07b225bc1978871002a1d8c08b853306a616b42e6825286a70dac0038677054a0932129c2c70016094c041835304ee071c29e82070bc61b92299c3a506d625bc4388763002a0f6419789550a6614d44b082a5138d14d60d2819f0a6a15ec51b488b886210d44454871874a0dac48d465b8272158c43846538cb6194c00a4955874a0d0c1ec832f05620e941a183d9065e05cc0be834d057e19de00a89190cee09da4a6c2b1065d250e3b683e0921f0ae44944123898e214c09148bb859605f40bf805d030121c609b813511a62552436c3af07b121a615c80148287050c432c21b0392022c0c14375827204dc09a886d06ea219c516464b8c9610cc22b44f189e223222cac8bb0b2a163c3f24813803e260c46247f3854627723dfc4b907b91d46337892c819f240c16540cb8196001c06744cf899e0b2a22dc45b09250fde39483f685d70bac1c043df8e520f7a2e2c73f0b8913362668750885310a41fd437185920dc23dec72b14f51e463948a6888ff0e8c529402f805e1ef223dc47b08fd04f6002813c8ecf1d8c5274751941a1d423aec4e910d10f2639583c88eb7164c487470585da255a05bc72d016d1a9e1b589c4812b223404a42c389420b0a332c4a10fe518f625b86188c1b1d644a145af894a28520cbc1970c7915f63ac86a6895712a425544958932204a1fcc4a10929023e256808e864722e450e4287929a005212ac01d04a909b61a8896a84af0a1c19188c10152015c12b826c866b05c43c8806884af0fe412b833487f30e2c12bc2570c190f0e3bd838b8b5e2462191c323050e012c460826d07f2041c1e182a7057a093c00f89b10d120ebc2be8521147e29c41ec829108fa0ddc49d82fb0cca0e2a37dc65d0cc61b3e12782968ccb0084260898e8c9f04dc0b880688b5f0b7413c45ad92fe24721e1c26d07860af4342452183920a5c1488137117d0f0e19183c304da0af434e43f984da0af400f89ea86470a1c460804b00ae09b41fc833306460a8c2904527920201a2290c253015221d41b888b912310dc613e82e3917e0a5a143c28707f20ccc171852103d20dc2257c37304ee08ac37d437186e202e40b9810b095e067a290c2e3050e0774199432d8d9e1bea171c2e30a420a1c196852709761d9c43882e70e9e27ac2ec80b9016a20bc29a85bd027a131a290c4a70a4227ac332876685c70a1c17183328a53119c28bc705022104f6260813d025a0582143c26d050e007c15e85170cca0a1a290c4a71489145e290852702ca059c28b887109ae1d7228bc2870787007c171c2bd04d90a1e143852702ca04d441782e305cf12ec08942e3850e149c0b28135105e193a143c5210f7e240414387bf1202299c2d782c5058e16b43df890105c60b7c1738a3114ee145c29481570382042c05e83c3097a27aa1e1c9fd0eb60f0c432819a946316b42d785870f7e240429085550e5a28c44d684fb0216170405e87fb104229ec0f488ec94f7197c53cc6510d2516be3df89010b5e29de51889ac8b5f1efc480826d0b5e299e53388ae8b5f0ed42d7815703920ecc15183c08247048c0b345ad8a421efc48085ad050f0a1c533c1351462002a2d6c5210f7e2404533800b135a04d41da85ad039207a4136841914eb0a9c1d74a678f7e2404518c0a902150ee62da83b91462289e1dc82cb0686071a0dfc71d037e22223dfc0b50f8e09b43df82a311db1da44e447ed823e22ba3dfc0b50c9f1f1c153826c8a4302e4136810b0a42240443a82a3003d148605c810b04da04640b388af0a4e148445e813706fa0af4332452182321c0c3f6433592fe09e2136c26d11410a1e45781650a4204b2136c26d066a22ac327810b050e21d2327c3350f7e193c0e780b88f7f22ac3e380a9017202d4005821d026a0914457816509a20952327c3351156007c513426d866a22ac155801f0d3a09b4368816484db04d409b893b07b2260c0fc826c8b53))))) (q (q (q (ReplayFast.packedGroup 6 0x46c1bc802710b6230405388e8804f04d40d88867033d000e048811d004e0554001801b00de1dbc1f04091823a056403280571202000c4558091004e006c03783d9056627ac1bb84bd07710566013801b00de0f640ac800302b61554088415b803601bc0aa8159004e008c1c682df02ce22bc16e8091000604741f0876f05420acc09c8603085621f429584bd0bca130c2da868b0a390566048811d0006006c03789eb127627bc09b810b02ca0b24075411d804e006c037811d07c20f640ac89eb1276174409b816482b305540138023003601bc1f083d9023a0e3416f81670ba204441a980e8823b047409b800300ae2404455804b1182009c0cb411d80ae2404013801b00de072408e85cb07c1047602b80271182149c042890c81230f9424e8027003601bc048865b02b222bc0b2811d023206ec48084c710b200842d9415980ae06e44604091804e0554001801b00de056c0ac80571182012c4558901012204dc0cbc2a704720acc127409180d2072404882a7136228fc3b7871882b702ac41e813501c60f120acc003011e042c3e380dd12020a8415380b183f62602013c159003601bc4c18027059a0ebc00183b30cc20e3c0aa873d0162042c04c89e909e619442ad815b096e129451e81230a5e1a4c40e881b103e1f3c422845708b216a421983e712e201ac21787110b260a5422482130bf5056e0aa800307660ebc3b782a11391056600d806f1306009c058811081c3247c2ed40b1800629d4455402781ba23040ac4003803601bc01383b313060ebc00184bb121a02c444681588163260c00d806f0eda0f8c16f84bb121a04443708085016213644af40b1837a056c2ec4027803601bc1f0876d0eae000c0588027097102c60748023003601bc1ec8155022224344f586e1009622ac1c68087058a08e2013c01b00de0f843ab876d000603a4070801507b223941aa87270046055425386990b0e28fc04985c104161fdc3fa883b0482009c09781370eb624ec32983f70cd602c2013c0690042024446081648007055400d806f0006194c4f5869b0d39000e00d806f01c200540aa800304a6008c1c78983059a009c07584a70bed009e2a8872d0b0e19bc2e087f70fea1f3c41d8845073224b438a80270d6e1ad435c86d708b21ecc22483ef0ef1008e00d806f07b2168c0cb8023026e1c3429340278cde1544396892d0d6e1ae413388b28007055400a8551003601bc070872d0f7e291c2c3866f0b821fdc3fd87f50ff21f3c41d89330f9221143908003004e24b438a86b70d721b6436b88b306aa0f644c182cd03fe1e42013c845071e0e741ec835506fa1bd445983df01421a943ad87e1004e0352001c9330cde161c2a8845708b215243c4843307ce0fac217806b12e21f5406c82830dba000a129c155002a0d9c0528155002a154400d806f01c21cb414d88ab0b0628bc33785c10fee1fec3e7883b1266192c3578281073a11e4459840507bd05564a28763040a0a840aa41bb823205d429341b982e2149a0aac1bb037225143b182050ebe055400d806f06fe0f644c1834106ea094c42d434193d6094c0ac810b105e02a409a89ad115e134416484a10b6214ac168c4c508850b2625e842a84a70a9c45541bb837225143b18205003601bc0dd837f017a0f6448e8983054e07e20ddc9450ec60a8410241b9928a1d8c0d7c2ad0409068e1fa8464832b150c29e821a8303046c42d8167027206c41da85150df2068a0bfc5e3033505660dc87ed120105563b2815514320eac50f41558eca28e2061c55b0ca2115c21a87770efa1ecc4c889d48037030c1d2801b139225341f0401b8186006c1d282c90eda0554197890e82ab006c3b682bf0185048612683708187048400d80c302aa1db42e5811113d6055e15988aa82ab04841d28155037601a20aac17f0036030c48887730b5626840908157074a25bc46289c907c20d54394865302b20554088810b0b8612ec25880990f7a156c40e87cf1076115c226845882ff006c3b2836f1471030e1d28121038e006c0bf82c702fa23040c0885301860cbc0e48135069a0a9c290412182ae006c0ca817d02fe0d341a181af10a60b440748901118204844c6816104aa0cbc00b829b04e9030e25d8126803b030c00e827483770d0c51c419580360e940dd8911043605741f0825303760654164893b068203a21f2c4b109a50d061d2801b1222086c0ae835283770b240ca893b00360e9416880e903760d041a9c3e105421db20ddc9a1037604821a0c01b065e0f5c2ec833d854e12ea168c2c9032a24ec00d82c705a20ac430342d18592113c0ca425380360b240ca82d11275048606e8901118204840b0419580360e940ca83d912de29b4197419580360e9407483d912de0cbc0c4c2a70ed9055e00d83a50592234c0b981890cf2071c09c8a6f142e06940aa8157012906264d085a5023a285a00dc3a50592094c00d88d302e6054c4808527038e04d41ba88670a6a196a0a9c0b31385006e12983a5067a0b1c0a98195002a17342a989fd07b225bc39f8303065e1d5c00d83410b0e17043fb87f50ff220ec2e287cf0e420d4c3df8105087e06cc365845f0d6a1ae440c8295124e226c3d88657016e06242a44353832a094c4fe82c70b9a1cfc1d2815307b2006c00a855312de1d5c1a085870b821fe439087f70f9e) (ReplayFast.packedGroup 6 0x1e1440d816502ce04cc44881ad0f961a4c03f8651086d05e601386d90006008c00f86d70106197c2cc873d1272236435a83a10b2e0a9c455832f0f82177c25f85e90c9a059c40e8165080e0fb42f581f312a500b63c087a301020a1401682168103020412541678e7a193434941658046000c00f8027010604b415388ab065e0094201882f022612dc0adc76f0f1504b61508003004604b423382b3065e22ac08880e510ea006400b84dc82a7008c23385f701ca219a096c2b30046009c001832f115604b44d785b7106a0f840e68906825b008c455832f004e194c041865f0006007c39e876f0ba212dc258801b02ca02942ad8367025e1a4c40e881b0f9e20ec3ad82e9128e22cc20086b5042a1fa208dc32f0046009c0a980028107009c0018023003e046c19788ab010604b452a84a50ede054e4d785b707c2298c19f838c825b0a84041c11b004e008c24e86510006007c39e89cd094a020c3b787fb1366208433086928237009c0018023003e0acc4e684a50ede0602041c023093a009c00184a1094a211c2c5866c80eb008c02bc0bd0225009e03a802700ae000c04182f907c5020e03a802705360dfa03ac02700ae000c08d84db00ea0b841ec40758236020c01188ab004e015c5108003003e04b41c082c30e0601d40a9885d115e059428a815b078e0bd41228879085617fc4e8415b8aca05e41a4834b034a151405d846d0889054e096838100ae008c00187031156009c51082f7078e0ce416383470bfe1922096c0271442000c08d84db0106008c00f88ab00ae054c0bd82f7078e0d2c19c812d02ce292401b815a82f722ac45781650a3e10ac12a8111022609141508039105d054e01188ab00ae0f4c1bd8a19127e0bd452c411b804622ac013805700061d940bd83e307c226141bd8a190e0a24fc52b81990215020e0118a210006009c02b801f09b61d142c588470cc2020c1b783d906920d1c08d8693104a1ff42e081d10a8e0a8433e411b83a2046a096c5f304aa135c380411b8c92195442a80bb0349020e0018023003e136c01388ab00ae0a841bf8a2907b20b2c17b82f5115e059412284d103f6179409680b90216098448c402780ae28840018023003e231c39381d30eca162c04181531156064442381b103721a4c41287fd0b8207442a3838100360f64013897b0236224c4ba41b98046231c3b280030322054c0e981b9037621d406f8569122a12f42bc411f804622ac001801f115e059408f87e312f60b2c27589048377008c4558003003e115408884bd017a02ac41e88a5043a098c2f285fd122506e601188ab0006007c24e80ed0caa06e422a41b18322000c01188c703a6054c5108765003e197432f80ed08aa065c0d841b9905e08740ec41b18172029c433821d14e5065e0e880028323000c463876503a2008c0a988ab00ae000c1c08703003621d40adc42b0221054e0a98003118e1d940ad81d100ae008c2c489a482b7056c46341538006231c0e982b306fd020e1b783a307b1015e011806f065e0c7404180571182012c0a983a310ea0964171829082a70cbc1538023010601941978a210006007c0e984db0976017c0bd408380de0dbc1978a210046000c041815303a6136c17388c7143e0c4405a834b095d054e041832f02a61d940c0c2a71369054e00181d102a504f61d1824d04ee24642c8801910ea2782080c4ad13c5020e1978083056628840018023003e074c26d88c7097618f402f85ae8107054c19380230006065c0e984db118e12ec1c3817b0222044c289813d010604020bdc023094a267a0a9c32f000605ec2b884db05660cbc001802302f615c426d856500de0dbc05c810b0302054c310418186de000c0c2891882f701bc1b78023000605ec0c081850c92000c0c881d3032f0acc197419180de06041a8836f0dfd0606037836f03020f544ec4181804619f450f832f02b7056c001417b80de0dbc197800300461b8c0bd867d0dfe056e15981d282b3223421641578c8212320aac497091d01761d88a70804702b4001401b865e059c35e811912f617bc2d1890310f1000e0018023057e000c01182ad0046000c15c83af02aa006c0378929026e240c02e816482ab008c001801b00de0ab415c82bf023a0ebc481805d0046000c15f82ad003601bc08e89031196024415c815503b2076c292405d80ba03bc127829082ab000c0118155055a0eba0aac0230006006c0378155026e0ab415c82bf0d3a1b3448241558046000c00d806f023b0ae449d8091855a21b2011c003003601bc011811d06fa0f644c183af02360a9404888af0e4a088a08ec01b00de008c34e876d03ce000a048c135036216ea011c0030562006c037815513621db400181e702aa0ebc00d806f0046024402e80ef0239008e0aa801b00de0ebc1ec88d3120622a409b89b10eae1db401080ef00ba008a0aac29f0005008e00d806f0046216c457898302320f640058191005e01a2011c023003601bc09b82cb11a6168c0c08027114d047600d806f0c9e168a048c16702ca046c09b82ca804f13143ba4023800623b4011829f075d008e3b480908007006c0378003004e008c3b483e080470474013800304ae0554011801b00de0f641c682df02ae059a08ec0030da2009c048c01b00de0f82013c00304ae0ebc1508a648047006c03780231306)) (q (ReplayFast.packedGroup 6 0x1be1d4829105de0f8202ec3f90942275c05a84910d21012e0e988fa807710340a2402f800208ec3a185510b82161c0f188e2804702ec25681128007000c00fc1d70001000e06d80010006010c00f801503a612ec44c865d00460134512805911ba019c4508243126e219c2cc83e3130a043c1bc86530e52022c01785470bae06842de812a805f000428687db0802100c17588410d5624cc3e484511379008e00f84bb0006008c24885e1014e023414d802e8047007c001800100e6269c14d8176803f198c00180db00020a9c0268a2500b2237403388670b320e84150837d003e006c39387650a1a00ec4e584b10b9e19440d2869302d2209c40d881f0f32248c39081ad004619a40a587908077022c04681a5033e09d42b5803983f204aa017c37d123100b634285230bb5009e3ac83fa804710c42c784768007000c25d82a1000612ec33184b70962036c000837d0172042c52b833d144a16641d0801b0e62007c3b285cf0ca206943498169104e206c40f879912461c840d6866908ee052c21889f0803f0df400089b912de221c1928323069215ac095819e80370cc434283e28007000c05c8112802f29bc2b5856f0a1e176427783fc801b02cc52b810c80070a6c088811314ae02e44338039001a0cc43428002801b044c05c800d0542229a006c1130172044452b8a250cde036c15081d300021434088811310ce00e401280bb017202645128599030e18d400183030636221c19288d312de0d2400685d70b7a264a006c5470ae229bc32984e1128e1f343e889230e4211dc218879080070f8c12283790bfd00060018023003e00040e984db09762264006801713da200c02e85f70036044c43380370076009c27b832f005d009e30c85250ad628d200dc06509ee22aa00bc027001a194c001800103a6008c26d84bb1132007c00b8729003500360008023022e003452340178002000c0e9802309b612ec44c80171256291c14d8680802f0004011800303a6136c25d8899002e045c00dca430ea5005e0008015004e156c00181d30046136c25d88990cba007c2cc800d06ce029400d893108ce277c00b80431182012c4468077010e01bc1f183e1106a0e3c4bd82df005a13ec509818d11a900b62ad878307ce01ac424884b109a21143e7815f12661bf4016406f8002000c26d80230976074c30f88990bfa01bc18e83a3044e0a4200bc0030046007c0008015004e24c44ef84db0976119c2cc81d31132197408880d101ca21d4147801707c20c0c03e816109f6214c44e852f0d461f5438487d90bba1c843c8407d863a000c00084db004612ec0e9815d028e1304492401b8006000426d80230976074c14d832f1156286c4a1811303320bdc4fd400d800600040e9802309b612ec44c85fd136a21cc13f863f001a0cbc4558a1b13de044a006c023000600040e989b509b612ec44c85fd003e18bc03285250222044c04a8a5700de0cdc1b5827680030034150800d0036000400182b3023607443ac401b80fa054c00083b10046003400d80ed05660cbc09d84548037000c000802300fa27b43ac83b1001a01fc08080bb05660cbc455801b08aa0f6443a836d102a047c276856280ff000403e89ed0eb2054c00684bd0566008c03281530856006a03ec2a1001901d644d86cb08be08b4493842107ce12fa02eca031446144c537400d8046017400680b912e617da02ec0010afa000c0e8802300ea12b402e80010006007c1be807d065e22ac1ec8a2911f101f6153805c80eb0174000800d0666008c05c837d0afa009c1ec83ad0351017600180010afa0744011805d06fa2704324400d8002065c2be4001804e000c011801f025a00044da876f005612c40018023003e009c0968001136a1dbc01584b70b9e020c32f85990e7a1944349881d1036207c3e78923108a057c03a800d013220bc05c80250ab626f44a384010b2e1d6c0d58884801b20ec3e78023004e000c00f85110216156c068887508f211dc006840307fe10d4218888b115a251c35185030ab2062c26440758f9e000c2cc80270046007c02188c1021201dc288855b005a035c03a8473083e107421884fd115901d606b855b0f9e11c41ff816b115a114a016c47908ee100c1ff8431115a251c21080a10a06222a015c4670a5202a44604001825a020c32f80030b32009c011801f0e7a0e8415388ab00021c544268821005629e401184b100e900ae01380030046007c09682a7065e1dbc23a40018046000c00f8027010604b415388ab065e036c32f8599000221344998477005610d403a815b096100ae0018023003e009c041865f0002213441081670b32036c499847708f221443c386d90dae1b6c1d0812d0e7a00b404082850bf200ac448402d8f4200ae3e58a79086d000601386d70db6000c011801f010604b415380db0742197c2cc873d1272165c35a86b9005a1f7c49187990f0e206c0b387790bbe1e343c087a3000204cc10b81ad050a01f41254001804e1b5c0018023003e020c32f85990e7a24e435a802d1246206c0b385df0f461de43c987df0f0e1e6436c86db025a0a9c45580db07420094000882f0496044c142802b035a1a4c0b7865103a212c2016c0030046007c041865f0b32009c39e89390d721ad41d085970db21b5c36d812d054e036c23c847702f21e3c01687a90f4e) (q (ReplayFast.packedGroup 6 0x5d40b98881110e174c0db83d8800b040405884a913ba03140578083004615bc01680150292174c44081750f2e01840d28383071228043b58005000e03fc4184061816204042b784a9010603140a485d3110205d407b806111e603041278441012d05260588101095200b400a85ab13421dac2b940f7818a0404011856f016212a401685d3110205d43cb81a5070622f40a48a01120627d2057c1010ade02c425481670ee6220421c81dd015e103407b891683bb02c4080856f02ce06e64778880804702c412881b90045014e05881010a4a15bc0298166820304040ebc1d703ba0002080c08f10d204020f3c0b1092e076624981d9122d054e058815283b3122423d41018202052c05e410183da00040eb81011312023a080c1ed000204040eb8015057e023a080c1d90296079a077c0f501de23cc08041ed802a0af44a781d9002a0aac0f3c0b1095a019c467828d0c8a21d20edc6230d0d07660ed801f016207642568015057a0aac52641db811e076600a82bf005a00544a782ad060225741df80b1102227920e8c811071506e609e8014836b0c8445e40f981f2298407b415b8162125c24e815308d20fc41fa83f308de29842d8854b122e102c206845a81bf02c438f402d805a02c41048014805b056c0da80b10372148c254802d0f6e103c0a180de837306d400f81b8839b02c425685e10e36008a0dec5b707c20ea450c41bb86c60d643da4053816212a42b7805282b7005415f815a83730054058808f057e18aa047c0b1011d06d600a82bd02b718ac058c0b1002a0a840ad81b5037212c4526883d009a06b607281108343197c34940b18342000405881b5093a06b40e5800280c71d6403141ad835a06e60d0801f016106b60d681b5815a02c20d8c303071e29c20d0c015056e0054155894f034206b60ad819483570c0c18a88ab01e200140fd811909b906860ee80b0830302ec0c04195817a06062588a4c826b0edc14b809304b2033a058c15b002a04d40d081ab0302081415080bd06fe088c058891d130608f41ec4181802a056c09a81a1032a00040d682a1030106b60ad8135034206540d5800103c603a41d78195002a02ec4d780090f8e1dbc46988dd120605c44bb8719038d06ae0ad8135034200540d582a1032a00040c0c1e3030106ae0ad81350342065400a800103c606a20c0c37d030106a619889b10d1221b407483af02ca0db41bc84ce834304d40ad819503de04d40ad801511560aac15b80bd0f8d065e352830d0e8d02c6085890101ba02c20cac4b10c2e23f4026883c826b253c00081df026904ce1d78331026506463268414826b0054156894f002a04d415c837c820309140808298831f260c48083d9047a042a0c6c3310965062e0d2817102e62374443810b036a0f62004c001075e21b43e38887063623740b98008830302ec0c0810b00b223740b881a5033e15d448e81f9025622aa0c0c951120105ee43683bf110e283c07a80ef0fde002c0fd86a6826b000400a815b10da221c19281730572031412681a5033e00742ba812a80a30ebc10280fb0bea071c3b785b4808303d410e817b043a04d407a8051008228f4300841082c3063c0b0417b865605e43bd827c82f30c8419582ca82b7005415e815a82df03a43e38335118105ae089810f002221d20b3c49911fd056e000815b02ce05ac49e849d02de15b43b284b10bb613342eb84e70a5a16f4214827a82df007c0b5c15b002a0814153801482cf0054153815b002a24f4159816682d30f841b787aa82cf1d7c1bf80bd12ca2474383847f07b5056e00a82a702b6005449e82b30962000405e8113021e050c03984f901be09ea09dc13b1191056e00081d7002a0a9c0a5800103c602ec00a80e9021601cc0b3806f0ede0acc1d7800114e205a419d82d702b505a61d782f105de072438c897680df03a41d789bf12de26c446982ef00de024c31f89e682cf0acc0b2c3af000229c43d5831f02bb05cc356827c8287043c089801310e9037e2b3855d0ade1edc00a815d1342037c0b282b9075e1a9c0a1815a82cb12c424d40df802a0b0406f415d815a037e258849d002a043c526811301be13e4159846904f22334520415b927624720a9c49708d5052e0f681f10001051e0198226827b0b04000413b843606541a8886481c31d842a7838701c1047e39d83950ea103c643a8454805f00bc186830b01e20b0415b825681e300bc184830d114100be16982cf059a0c0c0008313061e047c4c1813b1142000405085510ca21d0c37a88430ffa17042c281ed03c6238c01783d908c203ac078819311ba042a09dc98302671a141f0411f80020c4c1668303003e1a1408f897b07c1047e000830f0626228418180010626007c342830f07c20b3447c811f0ca21cac3308a05130d04b615688a0823f151c2a8855b0d0a26bc5308685135e000c252848282370fa42f5411790fe238450c4047808e0b92084c4b90bc104060fd860881b70d5c27240d78f5a258a05ac2c5044e21ba050c50b0a12023431582bd0c49002600480dd0b71025615382b3027902360f188df12820afc46f85090a16184c4a0808d05660df405c8964811b237c1538940810f0ebc53840839346167c2878a6e8097017403e82b30942012a040c0a3013a1df203fc2fd0c1608a203ec05d114e019c25082a114a9) (ReplayFast.packedGroup 6 0x28fc019803d13b6072404a847c823b048c1aa83af07b204b4181896f06b60d9400081e3004e0ebc07480010eda031c08e865f0d26206c40f87210272143444f86c9004618d400e824713c104e601384b707b904b601380e9110e283c10e8237105e1f1a091c1cb0001047601385bf00b903d6013833101da07f441b40cb83a625ba05dc02700ce12dc28b8112815b009c07684a5139502ae27a841280ab040407c84be804f009c15d80ab0582009e01382b101560ae4013c14b004e0a9402a402780aa009c09640ab804e228202ac0270d0a009c4db402d8ef601540c34027829600b4158802d057600b41528027015a1db400083af03be26fa016c0ad005a009c05d402d815a02ac013876d005a02ba062c7130dda1b1a048c3b10cfe0f844b788d306f20df417982ef11ee1c74321834e80db1a04251889880c7074c4d7406183a6187a013c2c1004d01463a585ab0392031409c86a90c0a1b7c0914027804e02b40d7402f8eca24d2013c2c1004e0afc15c814b00c5009e01381f10ed60afc056802f055a0184043402f83e21dac00082bf01ea02b40558027019600bc1568091023a09cc09e402d819623c2013c0ad004e07c43b582bf110e05cc05582b9055a25840168050804f02b416081f1057e0ae415683d707aa01b401341f1815a0b0415f82b911e107b60e381f10435002e3bd8a51001609f20aec77b03d904f618d8a5a81e703cc36740fb8a76220207ac0ad04120ab415c80fb027a082c0ef837d010e057407a823f12c224720aec3af010e221c18d815c81f70b0410440c181f6163436c80c10fcd04f609e820884170afc104c209114d00ee29b853b0926070c48b848b00750826213861b02961db443d8899054a23aa0ffc4c5028907c601b82fe83db2944005829883cf1d2c43041e58702136c3b183af12dd032626d8128816b1d9c20b400b9206087410f8289020603242f382770c7602d40fd82cb001605f4107410392060a2425a80c9870a2422036c887049a09dc0fd823112b60322017c06d0205001601780048103020400241dd909e001208dc11b000901d603a8004808f011c00241db8f7a00120ecc88b000907462ca80048187030c00240cb819600120e6c75d000906e631c8004836f1b5400241ad8f1200120d1c2eb000906561ef800481ab0354002407980f20012066c0cd000906064a3800482f71f540024167937a00120adc783000905664ef8004813f027c00240c981920012081c1030009055625e800482a7160400241518af600120a4c447000904de12080048203155c00240fd87ce001207dc431000903e62a68004813b0274002409b81360012051c0a3000903de1f58004814b029400240ef8aa2001206fc55b0009033e4568004818f194400240c5838e07243548137117503062c685310e2902ee0f280ba817f2114271875a81770aa415a80ba817b0014459890b128d02ee05580bf12c203044bc40ab829602aa058c8db06d102ae01382ad0156009c3b6829f11e102be3b688e681570aa401340978ae2175a02bc0051166155c22487110d7e1bc2013c02700ae018615c814b00021db40ef89ae80af0ad40134055852e024c12d80ce80a71dcc07d81c68073173c0d34027804e000401c824d110e077c043403984f207ec11a80c107860a42013c2c111e9007600284330dae1faa00ac0050a1a0fa444f896712b1001600a8005054e009c00e89890009009e00a82a1000900760588067020212a402b4005820202c40028027002a0af4415801d0202065200ec01505720054002894f01620afc0ed801c800b02c408084a9000a00e4055883d092206b2002c869000a02f401cc0b1020212a44054005815a0012011c6b510c5001600a894f057e0ebc08080b10956001400a83bf02f60f5c0778298803b02c41df8163119a0a4c1d4897b127621ba002c49d127a018424e800500aa040405880391102166c2ae801d00a6031c01140558072040405888810aba10e402a8039020202c4440859b0aba00744798423111a0552030c0b1020212a401c88810aba166c00e843903ce068c2a540398162040425480df00721edc2d08409089620a40ad80b1020212a4231815880731274434803880ab0404058897d08de10ea01cc03900c1014e080849d01621fbc20680f90929008e07e80228073037c24e80b1020212a43f78055081a03dc07c89168047040405888810aba007421c84a903b1001600a800500460afc05d4023820215bc05884a90046014c01c8287039a000c3f889a08073008c080856f016212a43f8869480470054002802300a600e407f82bf0399023e33a815080a7005415e8004807304042b780b10952014c2e988810a3205d43cb81a505be1ffc0954023800a24f424e401d816204040dc4005802a001405d82b90189001600a80af0202001404b80ff03020ae405781010162009c04b800501fe023c2de80230ade0df40d281a70a7e061413a801d007103fe5308002811f02c4080856f0952174c00a818105720404058850f0a3202bc011837d011e26544bd888714e103de05881010952166c34a840d11020fc421640af802a0aac08080150582060204bc0df020215bc0a9408f81620742030c101016210f2002c015000a0ae4047402d875e087407a8298800b04042b780b109520314002837d034a)))) (q (q (ReplayFast.packedGroup 6 0x129a083c027020d042601383bc820b009c47e40ed804e201a074c0271155037601388dc81b7009c08740cf804e21d2062c02701d9030e01380e88183009c3e340a9804e21aa053c02701b9026e01380a8811f009c0534059804e016203cc027021501de013811080eb009c0864065804e044a02bc0270006001c0f082568057009c46e824f052208cc3b84029804e001c0848256800f009c0018007005203bc03a87bf0a0e015c1ca81ef148e161c33785c10fee1fd43fc883b108a1c8408f802b0732019409b806b00460c3408240658b0e141c1ae83d100c901d600182ab00af009c0038057017200a400180e9021607bc0b788c10ef6093c1c1801680af000c0f48029804e001c001802900ea000c1558029804e00a405c8007000603a405d80c302ee042c32f80c70d26207440d881f107621143908079017e0f3c02b80270cbe031c349881b017e207c390815f108a010c08282bd100e23742868045002a01dc210806b0b1a033a03cc027018e02e40038003071e0f2c1c98391079a05bc0d9850d1166065c493805480af0c1418680568053009c0018029000e0aac03ac4bb0fe500a6013800306c201d406f8007005207844f584bb094a031c32f8693103a206c41087cf1076211405f80c10ab204dc1e488b307ee25c421787e9042208544038099030100a600180070052009c07484bb13b6043c02d882f134200c445a4029804e000c1c8839306c201d406f8007018e023c4f584a50cbe1a4c40e881b103e1e543e7883b1246057c3908a6b0ab204dc1e486f50de6065445981b312e210bc35286c10e161f8420d87e9005203dc03c408f80060d8403a812d057a02b203ac139000f075c0034065913e008c062402b8cce1172003c0270006001c25d808f01720b9c0848a5d0055005e0138648801b009c05c8275033e069c2b08184800f000c155802700061dac0478109001a02e406383970186166432f8693103a206c40f883b108a02fc0af87210e2a1c5c36b86d90db61ae446c801700d61f94224811b01b6065c0fa813709f603c42a385d5000e0464386853f03d5005e01380b90a06041403a81aa801b009c25b849f0136019431e800d002d04260ea80028187009c05c80f4811f073c001c08f06fa000c06180f90ed2051c01380e902c9000e013808f01720df40008003011a03bc06180f90ede052c3df864910460c5c024824703e60e9c00a84a70b0e170440087fb0fea1fe43cf89330f9206e44228721045e011c02287e108be02c406a821881f30df40a140c383ae000a047c00103c6000a002c0050c6d021e3ad84ff029a1402001c0c306fa021c04781430312000a043c02701860df4043876d0c920c4408e4087804e030c05c837d0002031c08489f9013603d428685990cbe1a4c40d881f108a1c84043810101f2062c05f871500d61f9436d8a11113d062e01380c306fa042405c80f50b32021c07c865f13f2026c0638693103e1c84000850d071e0e6c1cf8a71060614045194087804e030c05c80f50cbe27e404d80c70d26207c390881b108a207441d8087000204dc37a83c90de61a8c36c806b036227c2061c0270002062c25d876d024604e406189db00b6268409385d70a5a063626281528317009c0438001024604e4061812d01d612943b9811113ae043c41780310dee110c09ec541038504b628680c701be197c349881d1036207c41d815f0e4204dc37a86f3079229ac2ac86db13e2236421783070a0a107c0a6875a8137009c25b86330175021e013800106aa021c04d80ef011a04b405c813d09b6192441187bf0286091c0f983a70ed2129c2c3866f0b8220043fd87f50ff21e7c0dc88450e420e640a58317009208bc22f85c50419052e01380b910461eb4111818e827b04b404d808706aa04f40a1876f028f0a9c01380b90319050e01380b90d3a25bc4c182d7123904f60eb809a825b026c08ac1e30001026e0138355013602e408a84bb0c920e9c411411586aa021c04d8109854e000e01380b9012a000c47889dd0b9e062a04dc027010e0d5400081230272030c04d84bb0eda276c4ee896f113217f43178073074a178c2f8894a8137021c153809a81871a144dd409b824604e406380870cc20d54000801b012a1434349881d103e1f3c41d815f0e420114023809b01630c1c4f9409b86b62644061809b0ef9025601384a51396273c2424087804e0d540008095017202c407483af010e00240878165021626fc047876f02121a6403989191046024c126820105de051a047c027017203a40858043021e021c18183af137e0594000813901ea05dc2e585cf0a1a076c0e481a7104e04bc08a808e8163075c05841218ff6208406381a081630254058899a823b009c05c83e312de25ec1d1832305b20b5c0cf825d0ddd02c60138095017202c425d8143104502c60138095017203d42cc8001016202ec024850d062e005432f81db1036207c4228721023a041403540f5804e03b4252810e8177009c25b880a8163009c04a80b906aa26cc52681d3016218ac00d815501e902c604a89b303a6031c000876f015a02ec2cc865f0a1a1a4c40d881f108a1c8408e87150e2e1b5c36c86db0d7227c418980b0823b02541c7839b073e29c405883030c6d02560138355024603a41d783d912de04b408e83290f561da41268a0f0242) (q (ReplayFast.packedGroup 6 0x1bcc37a865904e21ba4351819511220a543ad81310102059a011c005071e063c1cb83930012228400f80190b0e03bc00a8003000a0d7c32985070b821fdc3fa883b116613843ad812f038100760618297052201a417d88be8033001400182af000a00240878019003a03a403b81cf018500760028009021e078400cc177011e047c06e80e500ed00560028003055e229c004c003056e001600480050536000a004c01500320004004801d0ed2078c4d5401d803e00542c380ef000202342e087f90e421fec3e487f710761f3c3fa80050006194c04380b108be011405588b28013005400084db021a078c00440158006001414d80190eda043c0028001003e000c0118a5f002a151c06f85d70bb6139c29685bd09a202a403740158002001400180190046012400f801d021e194c18b850d002a227435180250de6210441c883f0f921c840228029010e02c405e80c30132036a014c003000a006401180010a1a007c329801d00920c5c00a889d0d46009437988410f92011c02289330d4a1db408785991132197436988d10d721ad41cd8319124e1ecc0db81d100f61dda012c6d70db21e44217896880471db40008931006618941d78a0a803b00643b6810f000a000400f80030ca60d541b3896f07c6266c019838f075e25ec1d183030a1a01242cc82d9002a226432e828f01b60264047811f004a00742a389f6803b056c07e806b1092212c3e7815f0fc2059a00cc029000900260d880a7026e06bc0598064800b000400f800501de161c04685c10fee1fec3fa87cf107624cc4228019114e002400e88a10006194c07786f30dae1bd405b801f0cde161c32c86a500aa1a8c051842f00d6010c23c401d8012007c002858701de000404685c10ff624cc00c84db114e1fd442287f70f9e000c329835506c624d43b4805504d20074350811a803b007c33780030ca6161c07785c10fea1fdc3e787fb126621141b1805504ca00741cc87f90e42008c38786ed0d85015600f866f0b0e03bc001865303ba06b407b80fd00d605ec021c39d01b20352004c01f000a161c0778001011a17043fd801909b6229c3e487f710761f3c3fc87f50006030c0f189af0ed2015404c809f0012010c3f081a280ab1c8400f80030ca6011404381808033007c002858701de000404681210b810016000801f0006194c03180550cde015c08780af0eda0414052836701be232c45388a10c22061c28681590c6a00143e7883b14d6156404e807701a204dc07180190452091418189f1106624cc3e4817b008a164c0c0409d8006018c02b80af06ce194c0008055014a037c00f88a71142001441d8a6b02b2061c31a8559085e143433780430486107c4a187c30f920e3c41980bf016222ca002c50d003e000c32987c50fae20b44248045008e02c400280d50b2602f202bc05700ab018c00080c302660ebc05d8055021e1db44a180771196221c02680dd02fa16e202ac50d003e000c329865f0d26207440d881f0f4a1f3c41d815f0e42011404380470162001405588b302020154224879b0efe249c0c8809d049207dc13540ab8ca60d6405540bb8222019c03b40638002007c00186530b3202ec09180ff00c6266c019865f0a1a1a4c40e881b103e20ec491815f0e4201140438047016222cc080805503b21dfc069847680c3043c03040bb8002007c001865306aa0d9c1ac8363003603fc031865f00661434349881d1036207c3e7815f0e42011404380b1015706ec493808100aa0602019c111017606c405980ce803f007c00182af0065022608581650356023c09640338112042c05581c3003e000c26d80eb01ce06cc019829b1151032e3b680010196274c1f141c3803e000c157811501570224001801f055e000c00f876d053601b2044c01f00530acc001401f8052007c001829d056e042c0fa8176805300a40f4801e8053007c00181fd005203ac3b981130006041403b80cd009a019c04280891316070c055891681cf019403b80e7023d00a6001801f005207f614e811301ea07d60f981a9809a047a014c1cf003f000c0d480070226042c01481a9000e007c08941b99476168a0d4c00103c6000400181130372048c3b980eb00ee03340268085011217d40e18917075609ba02bc2a1000500a6473876f054206a2003c1b9011e047c06e80e700ed000e001800703d607bc014402b8172036a013c027018100a60148003054600ac00388a08057000c1558029800e00a408784868053000c01480c300ae02e403c82bd004f030c06e802b0ef607e41c1828a8013009c00441a9804e06a2025c02700950176013805c80fb009c03e416b804e05aa037c02700dd03c601380f083e7009c52a41f1804e20ba0f5c02704ad077e013837483b7009c17341d3804e11520dcc027090906ce01384de8363009c2f041af804e12420d5c02714550686013867c832f009c406418f804e230a0c5c027101106260138a46830b009c20c4177804e29320b7c02713ad05960138466829b009c4ed414b804e27aa0a3c0271395050e01389dc809f009c02740e7804e039a072c02701c903ae01380ea81c7009c0714137804e2402059c027016504b601388c08173009c05c404d804e0132033c02700cd047e0138866823b009c46b4113804e1292088c027096d043e01384ba821b009c25c410b804e) (ReplayFast.packedGroup 6 0xadc0024023818e00a4002874102721a4c40f87210556000c0a181130b561d041e080c30046071c18a850d0d921acc39188c90d060d442a186e680530014014802d005f0a8c001810f112d00b600282bd005300a40878003114500a600282ab003e043c30f401f800a0adc002801503aa003605c80e903a600a407880e503f600340da84dc802b073c002c003003e043c0028759005a0acc00a401f800600143ac8015003e0a6c016c003044a26a4313401f80060054002875913f20acc52f4015800600143ac8817066222841f082a1076100160018759000a16ac0098015002e006c153810e8037000c1d985ab0eb2183404b85d9070e13b4275813a8033000c45840178006282200ac0030eb200142d58007021e004c1538003076616ac3ac800107c2221c18d893506860d14278811c8027000c1d989b1018625bc0e482d505e2289a003c003076616ac3ac80010c1a1764265800702a6131c27684eb0cf21baa003c0030a7614e40f688c8800b000c0028759000e043c44c867f024603fa003c003000a1d6409180ff135e0ec4358896e800b000c08987590b4e175c2ec800509960004003852d09d20424153888e800f000c3ac81130b4e17642eb80010096220428780eb0075001600184cb000201f4003852d031a2822001c00500061c9c39d87330e5a1cdc26d8116800b000c00a800500261ce4397804c8027005400b80050536000c39380150002004c00b801f1375005e001872700321cac0878a5e800b005400180050e722282002c0150006006c00288a10e560b82002c003000a04cc3958060802b005400b801300061cc4087829b00061cd439887290e4e017c05a4017802a000c39a87310e521c9c0298017008e0ebc1c087dc802f000c39887350e52043c00087271132220c47585ed005e072c2b8401580061cd4000872900261c9c002801f0d89004e0018013002e005400980030e4e1cc4036829b00061c9c00987310e6a1ca4036801502260dfc4b783e3019622644c183a50ce60b6c0cd40158026000c00a8017802e1ce43978a4a802f004c00181850e56005a00ac0030e4e1cc4016401380061cec00187330e6e0612001c003006a004c00a82af03de07aa001c003002600d400a8041009b043c151892e8083013401ac01300061d7c08b8015006a136c153803509b60054159800300261d7c4db40358006004c00c80150536000c009875f044a0dfc1f187ab06960cb200cc75f003225ec1bd899880331d7c0b487dc802f1d7c089851a8027005400c82a3002600640f480408027015401a80c30032005400182af024a215c1c4802b123a1c1c00b89650ef601e4009822b040e080c0cd86990775015e05c80c080ab075c0204053821a1eba026c2bd0029012644085c902ea071a020c01500320a8c00a8019055e005400c8003008215c405c8389034e05ac15e810e8083005400c8003006a010402482a3008f043c07080c300ee036c023805b00e607c44d0803105a218a2024c1cf0031010600180350ec200643e98014806b005415e80188043030c3b9811302de03d40a681f1006a00c437b813d0291006600a800300320104010804905360792024c1150083000400a80030eca01041c08571130a1f74176868c808300840878019002a000400181230082011c14d80c2808f036c03b80730199010608787650082143c2d281268083043c1c386290b3a176a017c4810bad008600c82b300290066001837f00321d8c01084db0d3a25bc1d7816d1305008600180190ec60dfc0008015021e1f741f180b511320bb42fe833b0c5e0714163817e803300540018615000600640eb80b906fe1d943ee85710646261200cc0150006048c30a4015802a000c0108019025200bc14e8040808b041403b80e3023d0106094812501720e243d6813703a601e406e817113fe0682017c0030042006409481e900420064001810f002a04a414e8142804300541508015006e005415580210032000c1bf8143005e05540338041008702e403c87ad026d010600c800306fe078c0174021802a008401bc2ab0001008600a82a1002a0aac00c80eb00060dfc01080b900f2037402c81710342067c2bb8647025500860f180948033006400a829d004100b6085880480430084001802d03ae07ac074810f0ec222640a381db030e07c431f863b006e053c1b98179033100b60ea8018804300641558014803f072c07f4019802a048c07f800703ae044a00ac003002a006401680c9024a007c061877b008203a4060804303be01a4010816080870064001801503d20322020c003003200540f780c880671dec0618903059605cc356402d8032000c0628681003e04a4092802c8033000c00c801f056e0812013c14702ee03940f84019803202e4013801f83ae005200cc01903d2005200cc0150006075c10240158006005400c8003056e001200cc003002a000c0028125000600641c4801e803302b40018019039e0012014c11901e100960e781e1004701040f880ec803f02e43d680d7019e013403c401981860572002c765000a06f445c85b6802b043c3b0861e801303d4089805303e6021406e40058eca0f843ee831b1431000e0018005053a000c00282af0046005400488a0802b007c00c858701de0054001800506be194c28385c10fee1fd43e7883b108a))) (q (ReplayFast.packedGroup 5 0xecc0e3817102e60374443807903260f62003c003000a02840058019002e007c003873f01de002441287fd0b8216141d980b906fa0f64443831b02e6004a004c003000a006400b801f09aa031c00686630012001a006c0030032002c1d980c3003e00345038719012606e41928032803f078c002401b8782030c0118162803307bc0024013834a054408e400d8006030c1e081c702e205cc014400b83ae0012004c73f0d25001e00188e2800b000c003810f0eaa001432e8898800f00240038036801300b400180090b56001c1e080c30392071c00280210df604b40cb4009800e0004155800700020adc003800100120af40064009800e073c00040078006001400485ab00161d6400986630226001c00d400b8556002400c82b7000616ac06183c1038e05cc0b8800b0392001432e80b9005601e40498029006201c417d82ff002222f401c872280330adc00180090b560f0406181c9038e001432e80210df60a5c049824d05f600f40ff81828013000c002865d039607543ac80090cc6169c089899d0bae29bc27584e9039a055c444400980060ec400c83e106fa234c1b682ef05e6265a002c009000a043c001874e800b00d400488a1005a0024002801f0556000c1e080c3101e008e00186830339007e00488a1000a0adc002800903aa07aa005c0030b560f04061800b038e05c40d7400b8006044404185ab00ea0724024811f02821ee2004c003000a002c3aa82bd0006002c3aa80050556002200ac09b032d0026001800b0eaa007c00a85ab000a0f04061802d038e002405c817101ba0302004c00307820094004401f800600540058755000a0adc09c40158006002c3aa80050556000c0058755000a0af4001800b003e1d52005c003000a008c01d80050556000c00280150b560f0406181c7001605c40b982bd0053000c06183c101ba030408f80b9043a1a3c148868304bd002e0018023002a0f042d580c3038e00a400282bd0006030c1e0800b01d20142005c0030b560f0406181c9038e00bc15b800b058e07e41c2828b030500be00184c50986157c29681e68017050c061802f00160304165813f03e100560018023000a005401dc10f1129005600282bd0006008c00a810f0e91005600282ab000a0adc0118125004e00bc00a8571071202e40d0887700f2069c045862d04da171a017c003076e03740838135049e1a1c081829080470014011802f006b0af40024029800616ac08885d901f6175a011c003005216ac011810f0bb2175c08284cb114e00d40a981a9008900d600184cb0c22131429c852d01d201dc0c3861d0ce218c435d81be8047001415b8022805b) (q (ReplayFast.packedGroup 4 0x540018017001a006c0084001801e000400c4005800e0014044401b800a03ca00cc007000a0622001c003000a1a2a00bc003000a16d200ac00307810046003812c80030a74000400f85560002004c2b700010016000800f055e0004007829d0006001400980090cfe075c0018007078203b4347811e801f0004004800b001e004c1518007017203a400881b50085004e00081e900090046003800301d2003c0a581d3014e038c09b86970d3607ec13c824512da01fc0df400f800e000c33f83c101860a5c127824d025a015c006885f0315002600082b700160022006c003000e0f0406180c1031600540e440098002002415e82ab0006006a004c0010556000400282b702aa0af401340018002001e001800b000e00641d980090b6a03ac0e4800d0216252406d8077007e10940078070801b001c1598003000a002c00485b500320ecc07581c9000e017400f80b901f20df403c874d07b200c403882f1002205140a881a68013000c00f801900160ecc0048757137e001c14d80908013001c1598005000e007c0068155054e0022006c01906fa02e4005802b029a088409b40098006002c1e080b90016001c0618079035e013c12781710039001e00280030016006400385b501d6078c004400780060064006801f09aa0a8400340098006) (ReplayFast.packedGroup 0 0x580010006004c00480048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700048 : (runProg 6 (evenMask 217) (s700048,get4 s700048 0) p700048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  intro h16 h24 h40 h80 h116 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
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
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700048 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,Z926,Z1771,(R u116 (R u113 Z2604 113) 116)⟩,⟨(R u1 Z213 1),(R u24 Z1156 24),Z2016,Z2823⟩,⟨Z352,Z1392,Z2233,(R Z3209 u118 118)⟩,⟨(R Z666 u73 73),Z1542,Z2380,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,(R (R Z1844 u40 40) u52 52),(R u116 Z2669 116)⟩,⟨Z265,(R u24 Z1205 24),Z2063,Z2957⟩,⟨Z500,Z1428,Z2265,Z3261⟩,⟨(R Z719 u80 80),Z1573,Z2413,Z3524⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,(R u116 Z1031 116),Z1906,(R u113 Z2724 113)⟩,⟨Z291,(R u24 Z1221 24),(R u105 Z2101 105),Z3068⟩,⟨Z556,(R u89 Z1478 89),(R u105 Z2320 105),Z3277⟩,⟨(R Z771 u80 80),Z1599,(R Z2456 u40 40),Z3651⟩⟩,⟨⟨⟨Z183,Z3904,Z183,Z183⟩,(R Z1094 u81 81),Z1965,Z2796⟩,⟨Z330,(R u89 Z1321 89),Z2170,Z3139⟩,⟨(R Z613 u80 80),Z1516,Z2359,Z3304⟩,⟨(R u16 Z789 16),(R (R Z1657 u80 80) u88 88),(R u113 Z2506 113),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z934 u81 81),Z1796,(R u113 Z2614 113)⟩,⟨(R u65 Z227 65),Z1187,Z2020,Z2832⟩,⟨Z392,Z1405,Z2241,Z3224⟩,⟨Z679,Z1546,Z2391,Z3341⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z988 u81 81),(R u116 Z1860 116),(R u116 Z2673 116)⟩,⟨Z276,(R u24 Z1209 24),Z2067,Z2990⟩,⟨Z504,Z1433,Z2269,Z3265⟩,⟨Z724,Z1584,Z2417,Z3542⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,Z1050,(R Z1923 u97 97),Z2742⟩,⟨Z295,(R u89 Z1277 89),Z2143,(R Z3077 u52 52)⟩,⟨Z565,(R u89 Z1485 89),Z2331,Z3292⟩,⟨(R Z775 u80 80),Z1606,Z2467,Z3656⟩⟩,⟨⟨⟨Z187,Z3910,Z187,Z187⟩,Z1112,(R Z1973 u118 118),Z2803⟩,⟨Z334,Z1340,(R u105 Z2198 105),(R Z3157 u121 121)⟩,⟨Z618,Z1521,Z2367,Z3308⟩,⟨(R u16 Z793 16),Z1724,Z2522,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R Z1812 u97 97),(R u116 Z2661 116)⟩,⟨(R u65 Z237 65),(R Z1195 u88 88),Z2026,Z2840⟩,⟨(R (R Z404 u80 80) u88 88),Z1409,Z2255,Z3233⟩,⟨Z703,Z1557,Z2398,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1017,Z1873,(R u116 Z2679 116)⟩,⟨Z283,(R u24 Z1213 24),Z2071,(R Z2997 u121 121)⟩,⟨Z532,Z1438,(R u41 Z2295 41),Z3269⟩,⟨Z762,Z1588,Z2426,Z3557⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,Z1072,Z1931,Z2748⟩,⟨Z300,(R u25 Z1291 25),(R u105 Z2147 105),(R u116 Z3095 116)⟩,⟨Z589,(R u89 Z1492 89),Z2343,Z3296⟩,⟨(R u16 Z781 16),(R u24 (R u16 Z1623 16) 24),Z2478,Z3674⟩⟩,⟨⟨⟨Z191,Z3916,Z191,Z191⟩,Z1129,Z1990,Z2815⟩,⟨Z341,(R u89 Z1370 89),(R u105 Z2208 105),Z3180⟩,⟨Z646,Z1534,Z2371,Z3312⟩,⟨(R u16 Z797 16),Z1749,(R u116 (R u113 Z2552 113) 116),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z962 u17 17),Z1822,(R u116 Z2665 116)⟩,⟨Z247,(R Z1199 u88 88),Z2058,Z2874⟩,⟨Z496,Z1415,Z2260,Z3245⟩,⟨Z714,Z1568,Z2402,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u116 Z1024 116),Z1899,Z2705⟩,⟨Z287,(R u24 Z1217 24),Z2075,Z3006⟩,⟨Z545,Z1443,(R u105 Z2308 105),Z3273⟩,⟨Z767,Z1595,Z2432,Z3582⟩⟩,⟨⟨⟨Z179,Z3898,Z179,Z179⟩,Z1082,(R Z1950 u40 40),Z2752⟩,⟨Z319,(R u89 Z1317 89),(R u105 Z2151 105),Z3108⟩,⟨Z599,Z1509,Z2348,Z3300⟩,⟨(R u16 Z785 16),(R (R Z1653 u80 80) u88 88),(R Z2486 u80 80),Z3683⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1144 u88 88) u118 118),(R Z2002 u40 40),Z2819⟩,⟨Z345,(R u89 Z1380 89),Z2221,(R Z3205 u118 118)⟩,⟨Z653,Z1538,Z2375,Z3324⟩,⟨Z920,(R Z1761 u97 97),(R u49 Z2591 49),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3767,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,Z927,Z1772,(R u116 (R u113 Z2605 113) 116)⟩,⟨(R u65 Z221 65),Z1165,Z2017,Z2828⟩,⟨Z353,Z1394,Z2237,(R Z3210 u118 118)⟩,⟨(R Z669 u73 73),Z1543,Z2381,Z3335⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,Z980,Z1853,(R u116 Z2670 116)⟩,⟨Z266,(R u24 Z1206 24),Z2064,Z2958⟩,⟨Z501,Z1430,Z2266,Z3262⟩,⟨(R Z720 u80 80),Z1581,Z2414,Z3525⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u116 Z1035 116),Z1907,(R u113 Z2725 113)⟩,⟨Z292,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u105 Z2102 105),(R Z3073 u52 52)⟩,⟨Z557,(R u89 Z1479 89),(R u105 Z2321 105),Z3278⟩,⟨(R Z772 u80 80),Z1601,Z2463,Z3652⟩⟩,⟨⟨⟨Z184,Z3907,Z184,Z184⟩,Z1095,Z1968,Z2797⟩,⟨Z331,(R u89 Z1322 89),(R u41 Z2183 41),Z3141⟩,⟨(R Z614 u80 80),Z1518,Z2364,Z3305⟩,⟨(R u16 Z790 16),(R (R Z1658 u80 80) u88 88),(R u113 Z2507 113),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3776,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z936,Z1797,(R u113 Z2616 113)⟩,⟨(R u65 Z231 65),Z1188,Z2022,Z2833⟩,⟨(R (R Z400 u80 80) u88 88),Z1406,Z2242,Z3227⟩,⟨Z688,Z1549,Z2392,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u116 Z1861 116),(R u116 Z2674 116)⟩,⟨Z277,(R u24 Z1210 24),Z2068,Z2991⟩,⟨(R Z509 u73 73),Z1434,Z2270,Z3266⟩,⟨Z741,Z1585,Z2418,Z3543⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,(R Z1067 u17 17),Z1924,Z2744⟩,⟨Z297,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u105 Z2144 105),(R Z3078 u52 52)⟩,⟨(R u16 Z571 16),(R u89 Z1486 89),Z2332,Z3293⟩,⟨(R u16 Z778 16),(R u16 Z1609 16),Z2469,Z3668⟩⟩,⟨⟨⟨Z188,Z3911,Z188,Z188⟩,Z1120,(R Z1974 u118 118),Z2804⟩,⟨Z335,Z1341,(R u105 Z2199 105),Z3158⟩,⟨Z622,Z1528,Z2368,Z3309⟩,⟨(R u16 Z794 16),Z1725,(R Z2548 u52 52),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R Z1815 u97 97),(R u116 Z2662 116)⟩,⟨(R u65 Z238 65),(R Z1196 u88 88),Z2027,(R (R Z2861 u40 40) u52 52)⟩,⟨(R (R Z405 u80 80) u88 88),Z1410,Z2256,Z3234⟩,⟨Z705,Z1560,Z2399,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,Z1874,(R u116 Z2680 116)⟩,⟨Z284,(R u24 Z1214 24),Z2072,Z2999⟩,⟨(R Z536 u9 9),Z1439,Z2300,Z3270⟩,⟨Z763,Z1589,Z2427,Z3559⟩⟩,⟨⟨⟨Z176,Z3893,Z176,Z176⟩,Z1076,(R Z1945 u40 40),Z2749⟩,⟨Z315,(R u25 Z1292 25),(R u105 Z2148 105),Z3101⟩,⟨Z593,Z1497,Z2344,Z3297⟩,⟨(R u16 Z782 16),Z1636,(R Z2483 u80 80),Z3675⟩⟩,⟨⟨Z192,Z1138,(R Z1998 u40 40),Z2816⟩,⟨Z342,(R u89 Z1371 89),(R u105 Z2209 105),Z3182⟩,⟨Z647,Z1535,Z2372,Z3313⟩,⟨Z883,Z1750,(R u113 Z2557 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,(R (R Z1839 u40 40) u52 52),(R u116 Z2666 116)⟩,⟨Z256,(R u24 Z1202 24),Z2059,(R u116 Z2883 116)⟩,⟨Z497,Z1425,Z2261,Z3258⟩,⟨Z715,Z1569,Z2410,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u116 Z1025 116),Z1900,(R u113 Z2718 113)⟩,⟨Z288,(R u24 Z1218 24),Z2076,(R Z3049 u121 121)⟩,⟨Z546,Z1444,(R u105 Z2309 105),Z3274⟩,⟨Z768,Z1596,Z2433,Z3601⟩⟩,⟨⟨⟨Z180,Z3901,Z180,Z180⟩,Z1083,Z1955,Z2754⟩,⟨Z320,(R u89 Z1318 89),(R u105 Z2152 105),Z3109⟩,⟨Z600,Z1510,Z2349,Z3301⟩,⟨(R u16 Z786 16),(R Z1654 u88 88),(R Z2487 u80 80),Z3684⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1145 u88 88) u118 118),Z2009,Z2820⟩,⟨Z346,(R u89 Z1381 89),Z2223,(R Z3206 u118 118)⟩,⟨Z654,Z1539,Z2376,Z3325⟩,⟨Z921,(R Z1762 u97 97),(R Z2600 u52 52),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,Z1782,(R u113 Z2612 113)⟩,⟨(R u65 Z225 65),Z1174,Z2018,Z2829⟩,⟨Z380,Z1401,Z2239,Z3211⟩,⟨(R Z670 u73 73),Z1544,Z2382,Z3337⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,Z981,(R u116 Z1854 116),(R u116 Z2671 116)⟩,⟨Z267,(R u24 Z1207 24),Z2065,Z2959⟩,⟨Z502,Z1431,Z2267,Z3263⟩,⟨(R Z721 u80 80),Z1582,Z2415,Z3528⟩⟩,⟨⟨⟨Z150,Z3880,Z150,Z150⟩,(R Z1036 u88 88),(R Z1920 u97 97),(R u113 Z2726 113)⟩,⟨Z293,(R u89 Z1272 89),(R u105 Z2106 105),(R Z3074 u52 52)⟩,⟨(R Z562 u73 73),(R u89 Z1480 89),Z2326,Z3281⟩,⟨(R Z773 u80 80),Z1602,Z2464,Z3653⟩⟩,⟨⟨⟨Z185,Z3908,Z185,Z185⟩,Z1103,(R Z1971 u118 118),Z2801⟩,⟨Z332,(R u89 Z1323 89),Z2195,(R Z3152 u121 121)⟩,⟨(R Z616 u80 80),Z1519,Z2365,Z3306⟩,⟨(R u16 Z791 16),Z1712,(R u113 Z2511 113),Z3704⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z941,Z1798,(R u116 Z2659 116)⟩,⟨(R u65 Z232 65),Z1190,Z2024,Z2834⟩,⟨(R Z402 u88 88),Z1407,Z2243,Z3228⟩,⟨Z696,Z1551,Z2396,Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u24 Z1006 24),Z1866,(R u116 Z2675 116)⟩,⟨Z281,(R u24 Z1211 24),Z2069,(R Z2994 u121 121)⟩,⟨(R Z510 u73 73),Z1436,Z2273,Z3267⟩,⟨Z750,Z1586,Z2423,Z3553⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,Z1070,Z1929,Z2745⟩,⟨Z298,Z1288,(R u105 Z2145 105),Z3084⟩,⟨Z573,(R u89 Z1490 89),Z2337,Z3294⟩,⟨(R u16 Z779 16),(R u16 Z1612 16),Z2473,Z3671⟩⟩,⟨⟨⟨Z189,Z3914,Z189,Z189⟩,Z1126,(R Z1976 u118 118),Z2805⟩,⟨Z336,(R u89 Z1368 89),(R u105 Z2200 105),Z3165⟩,⟨Z634,Z1529,Z2369,Z3310⟩,⟨(R u16 Z795 16),Z1726,(R u116 (R u113 Z2550 113) 116),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,(R Z1817 u97 97),(R u116 Z2663 116)⟩,⟨(R u65 Z239 65),(R Z1197 u88 88),Z2028,(R u116 Z2871 116)⟩,⟨Z459,Z1413,Z2258,Z3235⟩,⟨Z706,Z1562,Z2400,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u116 Z1019 116),Z1875,Z2681⟩,⟨Z285,(R u24 Z1215 24),Z2073,Z3004⟩,⟨Z543,Z1440,(R u105 Z2303 105),Z3271⟩,⟨Z764,Z1593,Z2428,Z3560⟩⟩,⟨⟨⟨Z177,Z3896,Z177,Z177⟩,Z1077,(R Z1946 u40 40),Z2750⟩,⟨Z316,(R u89 Z1315 89),(R u105 Z2149 105),Z3105⟩,⟨Z594,Z1500,Z2345,Z3298⟩,⟨(R u16 Z783 16),Z1639,(R Z2484 u80 80),Z3680⟩⟩,⟨⟨Z193,(R Z1142 u88 88),(R Z1999 u40 40),Z2817⟩,⟨Z343,(R u89 Z1378 89),(R u105 Z2211 105),Z3184⟩,⟨Z648,Z1536,Z2373,Z3320⟩,⟨Z898,Z1751,(R u113 Z2558 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,(R (R Z1841 u40 40) u52 52),(R u116 Z2667 116)⟩,⟨Z257,(R u24 Z1203 24),Z2060,(R (R Z2890 u88 88) u118 118)⟩,⟨Z498,Z1426,Z2262,Z3259⟩,⟨Z716,Z1571,Z2411,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1029,Z1901,(R u113 Z2719 113)⟩,⟨Z289,(R u24 Z1219 24),Z2077,Z3052⟩,⟨Z547,Z1447,(R u105 Z2314 105),Z3275⟩,⟨Z769,Z1597,Z2434,Z3613⟩⟩,⟨⟨⟨Z181,Z3902,Z181,Z181⟩,Z1084,Z1957,Z2787⟩,⟨Z328,(R u89 Z1319 89),(R u105 Z2153 105),Z3133⟩,⟨Z601,Z1513,Z2357,Z3302⟩,⟨(R u16 Z787 16),(R Z1655 u80 80),(R u49 Z2495 49),Z3686⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1147 u88 88) u118 118),Z2011,Z2821⟩,⟨Z347,(R u89 Z1382 89),Z2231,Z3207⟩,⟨Z658,Z1540,Z2377,Z3326⟩,⟨Z922,(R Z1763 u97 97),(R u116 (R u113 Z2602 113) 116),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z933 u81 81),(R Z1789 u33 33),(R u113 Z2613 113)⟩,⟨(R u65 Z226 65),Z1186,Z2019,Z2831⟩,⟨Z386,Z1404,Z2240,Z3222⟩,⟨Z671,Z1545,Z2390,Z3339⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z986 u81 81),(R u116 Z1858 116),(R u116 Z2672 116)⟩,⟨Z275,(R u24 Z1208 24),Z2066,Z2986⟩,⟨Z503,Z1432,Z2268,Z3264⟩,⟨(R Z723 u80 80),Z1583,Z2416,Z3536⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,Z1042,(R Z1922 u97 97),Z2736⟩,⟨Z294,(R u89 Z1273 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z3075⟩,⟨(R Z564 u73 73),(R u89 Z1484 89),Z2329,Z3282⟩,⟨(R Z774 u80 80),Z1605,Z2466,Z3654⟩⟩,⟨⟨⟨Z186,Z3909,Z186,Z186⟩,(R u24 Z1109 24),Z1972,Z2802⟩,⟨Z333,(R u89 Z1324 89),(R u105 Z2197 105),(R Z3156 u121 121)⟩,⟨(R Z617 u80 80),Z1520,Z2366,Z3307⟩,⟨(R u16 Z792 16),Z1723,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1800,(R u116 Z2660 116)⟩,⟨(R u65 Z233 65),Z1194,Z2025,Z2839⟩,⟨(R (R Z403 u80 80) u88 88),Z1408,Z2254,Z3232⟩,⟨Z702,Z1553,Z2397,Z3430⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1013 u52 52),Z1871,(R u116 Z2678 116)⟩,⟨Z282,(R u24 Z1212 24),Z2070,(R Z2996 u121 121)⟩,⟨Z512,Z1437,Z2276,Z3268⟩,⟨Z761,Z1587,Z2424,Z3555⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,Z1071,Z1930,Z2746⟩,⟨Z299,(R u25 Z1289 25),(R u105 Z2146 105),(R u116 Z3093 116)⟩,⟨Z579,(R u89 Z1491 89),Z2339,Z3295⟩,⟨(R u16 Z780 16),(R u24 (R u16 Z1620 16) 24),Z2475,Z3672⟩⟩,⟨⟨⟨Z190,Z3915,Z190,Z190⟩,Z1127,Z1977,Z2807⟩,⟨Z340,(R u89 Z1369 89),(R u105 Z2207 105),Z3179⟩,⟨(R Z643 u9 9),Z1530,Z2370,Z3311⟩,⟨(R u16 Z796 16),Z1729,(R u116 (R u113 Z2551 113) 116),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z960 u17 17),Z1818,(R u116 Z2664 116)⟩,⟨Z244,(R Z1198 u88 88),Z2057,(R u116 Z2872 116)⟩,⟨(R Z483 u9 9),Z1414,Z2259,Z3236⟩,⟨Z707,Z1563,Z2401,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R Z1896 u33 33),(R u49 Z2692 49)⟩,⟨Z286,(R u24 Z1216 24),Z2074,Z3005⟩,⟨Z544,Z1442,(R u105 Z2307 105),Z3272⟩,⟨Z766,Z1594,Z2429,Z3561⟩⟩,⟨⟨⟨Z178,Z3897,Z178,Z178⟩,Z1078,(R Z1948 u40 40),Z2751⟩,⟨Z318,(R u89 Z1316 89),(R u105 Z2150 105),Z3107⟩,⟨Z595,Z1504,Z2346,Z3299⟩,⟨(R u16 Z784 16),Z1645,(R Z2485 u80 80),Z3682⟩⟩,⟨⟨Z194,(R (R Z1143 u88 88) u118 118),(R Z2001 u40 40),Z2818⟩,⟨Z344,(R u89 Z1379 89),(R u105 Z2212 105),Z3203⟩,⟨Z652,Z1537,Z2374,Z3323⟩,⟨(R Z907 u17 17),Z1752,(R u49 Z2587 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R (R Z1843 u40 40) u52 52),(R u116 Z2668 116)⟩,⟨Z263,(R u24 Z1204 24),Z2061,Z2946⟩,⟨Z499,Z1427,Z2264,Z3260⟩,⟨(R Z718 u80 80),Z1572,Z2412,Z3515⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u116 Z1030 116),Z1905,(R u113 Z2720 113)⟩,⟨Z290,(R u24 Z1220 24),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3056⟩,⟨Z555,(R u89 Z1474 89),(R u105 Z2315 105),Z3276⟩,⟨Z770,Z1598,Z2435,Z3644⟩⟩,⟨⟨⟨Z182,Z3903,Z182,Z182⟩,(R Z1093 u81 81),Z1959,Z2795⟩,⟨Z329,(R u89 Z1320 89),Z2169,Z3134⟩,⟨(R Z612 u80 80),Z1515,Z2358,Z3303⟩,⟨(R u16 Z788 16),(R (R Z1656 u80 80) u88 88),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3688⟩⟩,⟨⟨(R u1 Z212 1),Z1148,Z2015,Z2822⟩,⟨Z349,(R u89 Z1383 89),Z2232,(R Z3208 u118 118)⟩,⟨Z660,Z1541,Z2379,Z3327⟩,⟨Z923,Z1770,(R u116 (R u113 Z2603 113) 116),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700048 ok700048)
