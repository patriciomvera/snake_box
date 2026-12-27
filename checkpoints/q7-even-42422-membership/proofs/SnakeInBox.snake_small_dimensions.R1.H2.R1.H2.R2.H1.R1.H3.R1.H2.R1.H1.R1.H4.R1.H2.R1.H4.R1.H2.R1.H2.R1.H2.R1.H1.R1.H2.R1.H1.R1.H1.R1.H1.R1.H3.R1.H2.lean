import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s697822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66527500509225) (lf 57349) (lf 57349)) (node (lf 50029725442059) (lf 3350935) (lf 50029725442059) (lf 50029725442059)) (node (lf 132503030800529) (lf 1179664) (lf 132503030800529) (lf 132503030800529)) (lf 50032947060747)) (node (node (lf 40134926016521) (lf 140203773485231) (lf 40134926016521) (lf 40134926016521)) (node (lf 8191210140627843072142) (lf 3260709) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35737953542169) (lf 16443449557)) (node (node (lf 25839664226315) (lf 1117028512710705334) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218610196615) (lf 3227975) (lf 96218610196615) (lf 96218610196615)) (lf 16980025501) (lf 136904298930329)) (node (node (lf 954862087519273109) (lf 69827243532351) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 164929764409380) (lf 3359079) (lf 164929764409380) (lf 164929764409380)) (lf 1613893) (lf 17248821469))) (node (node (node (lf 9463472261) (lf 16846282987) (lf 9463472261) (lf 9463472261)) (node (lf 156132597514260) (lf 3293449) (lf 156132597514260) (lf 156132597514260)) (lf 3825639461) (lf 13758931085)) (node (node (lf 110512261177481) (lf 2007157) (lf 110512261177481) (lf 110512261177481)) (node (lf 123705863938193) (lf 3260715) (lf 123705863938193) (lf 123705863938193)) (lf 101717107875993) (lf 7986667591)) (node (node (lf 87420906365067) (lf 13872496543862660726840) (lf 87420906365067) (lf 87420906365067)) (node (lf 57728185999397) (lf 3391821) (lf 57728185999397) (lf 57728185999397)) (lf 34638576082975) (lf 139103322218701)) (node (node (lf 10256777044238889312262) (lf 140204578824415) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 25841409253391) (lf 3408241) (lf 25841409253391) (lf 25841409253391)) (lf 125907571875973) (lf 7852597349))) (node (node (node (lf 2617368583) (lf 68727060930637) (lf 2617368583) (lf 2617368583)) (node (lf 14832345237) (lf 3326229) (lf 14832345237) (lf 14832345237)) (lf 16443154581) (lf 1504262754990112782)) (node (node (lf 11476770955) (lf 139104933028021) (lf 11476770955) (lf 11476770955)) (node (lf 55528894308389) (lf 3227955) (lf 55528894308389) (lf 55528894308389)) (lf 9150418326558640242840) (lf 66526963769431)) (node (node (lf 18253750280) (lf 68727731871803) (lf 18253750280) (lf 18253750280)) (node (lf 6789194545579406164104) (lf 3342675) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 69825498701911)) (node (node (lf 31337759301653) (lf 141304358969585) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015105904807) (lf 3277175) (lf 105015105904807) (lf 105015105904807)) (lf 127008023060679) (lf 7986815079))) (node (node (node (lf 7305658333200028598407) (lf 8523751535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 86441664369572064459407374) (lf 3293467) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16577405111) (lf 712789)) (node (node (lf 112709673787525) (lf 69826975031351) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026919682631049348) (lf 3326271) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 16845856939) (lf 103972048137830297584173080)) (node (node (lf 46731190542357) (lf 208915598884980) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736874783114616842) (lf 3318163) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 21475369022) (lf 140202699579551)) (node (node (lf 119307280507017) (lf 9482770506747171700960) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526737) (lf 3309947) (lf 97318524526737) (lf 97318524526737)) (lf 12101460469257547055112) (lf 1108016365720617126)))) (node (node (node (node (lf 1106053) (lf 1925227) (lf 1106053) (lf 1106053)) (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 1376296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12175328519691929477130)) (node (node (lf 84122371432583) (lf 1144045712696983726) (lf 84122371432583) (lf 84122371432583)) (node (lf 106113677910173) (lf 3211559) (lf 106113677910173) (lf 106113677910173)) (lf 66524279119897) (lf 14832803989)) (node (node (lf 1140973575) (lf 66528440393785) (lf 1140973575) (lf 1140973575)) (node (lf 127004935774343) (lf 3375433) (lf 127004935774343) (lf 127004935774343)) (lf 1135012671697354908) (lf 9150593986187843240088)) (node (node (lf 17044108140551) (lf 69826438225983) (lf 17044108140551) (lf 17044108140551)) (node (lf 1351139264859291684) (lf 3539303) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 55531042054213) (lf 17248821409))) (node (node (node (lf 10000375941) (lf 16846250155) (lf 10000375941) (lf 10000375941)) (node (lf 156132597514260) (lf 3244303) (lf 156132597514260) (lf 156132597514260)) (lf 7852171301) (lf 7449698375)) (node (node (lf 7379454317793767399558) (lf 66528306045013) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 123708011454617) (lf 3391789) (lf 123708011454617) (lf 123708011454617)) (lf 106115288703129) (lf 14967054551)) (node (node (lf 96217938927759) (lf 1153058410315284696) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920940896786378440740) (lf 3539277) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823216672815) (lf 121510330736797)) (node (node (lf 118208171548823) (lf 140204310257855) (lf 118208171548823) (lf 118208171548823)) (node (lf 61026049810447) (lf 3506545) (lf 61026049810447) (lf 61026049810447)) (lf 1026937276696404100) (lf 7315693637))) (node (node (node (lf 4765048839) (lf 68726792429613) (lf 4765048839) (lf 4765048839)) (node (lf 34636696870935) (lf 3293463) (lf 34636696870935) (lf 34636696870935)) (lf 3825655831) (lf 13758963857)) (node (node (lf 11476885643) (lf 139104664461525) (lf 11476885643) (lf 11476885643)) (node (lf 10773348927599370633253) (lf 3473717) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 8254906427) (lf 66526426882073)) (node (node (lf 9731956873) (lf 13946306041455445884986) (lf 9731956873) (lf 9731956873)) (node (lf 828759099802173576) (lf 3359063) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866527) (lf 69825498701855)) (node (node (lf 31337759285257) (lf 141304358904001) (lf 31337759285257) (lf 31337759285257)) (node (lf 131403384971407) (lf 3408249) (lf 131403384971407) (lf 131403384971407)) (lf 1646665) (lf 7449927751))) (node (node (node (lf 40133315338247) (lf 69826438324271) (lf 40133315338247) (lf 40133315338247)) (node (lf 87421577519247) (lf 3440925) (lf 87421577519247) (lf 87421577519247)) (lf 12282290327) (lf 1761493)) (node (node (lf 95118293049477) (lf 13798732086115580952630) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003282983) (lf 3440961) (lf 56628003282983) (lf 56628003282983)) (lf 16980123835) (lf 123709622509721)) (node (node (lf 29139004465157) (lf 141304224768221) (lf 29139004465157) (lf 29139004465157)) (node (lf 96218878664843) (lf 3473761) (lf 96218878664843) (lf 96218878664843)) (lf 12953575585) (lf 1843297)) (node (node (lf 101715631349897) (lf 9482761497348356702400) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 3416479) (lf 132503030849705) (lf 132503030849705)) (lf 13490512069) (lf 66527500755017)))) (node (node (node (node (lf 1089541) (lf 7315742763) (lf 1089541) (lf 1089541)) (node (lf 87421711769739) (lf 3522821) (lf 87421711769739) (lf 87421711769739)) (node (lf 483381) (lf 1638472) (lf 483381) (lf 483381)) (lf 59928551710789)) (node (node (lf 110512261111943) (lf 1657386792662171752) (lf 110512261111943) (lf 110512261111943)) (node (lf 123705863954585) (lf 3326247) (lf 123705863954585) (lf 123705863954585)) (lf 66524279021593) (lf 9003002018649834291348)) (node (node (lf 25840603750411) (lf 66528306077785) (lf 25840603750411) (lf 25840603750411)) (node (lf 1035927981531652230) (lf 3490121) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356244511) (lf 6376087579)) (node (node (lf 47830433718279) (lf 14093884496544365527102) (lf 47830433718279) (lf 47830433718279)) (node (lf 11611234469) (lf 3359083) (lf 11611234469) (lf 11611234469)) (lf 55531042021381) (lf 876647))) (node (node (node (lf 13221798021) (lf 62129722712141) (lf 13221798021) (lf 13221798021)) (node (lf 10537361557) (lf 3457297) (lf 10537361557) (lf 10537361557)) (lf 12416622757) (lf 7449698319)) (node (node (lf 2885804043) (lf 68727329300533) (lf 2885804043) (lf 2885804043)) (node (lf 8265006124671624773784) (lf 3522861) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 136901614280857) (lf 16577716439)) (node (node (lf 783705509597364358) (lf 1153058410315055288) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 10920940896786378424328) (lf 3457359) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 96114251522628260181950494) (lf 1135030266232471708)) (node (node (lf 100615985488007) (lf 9445881521099733975230) (lf 100615985488007) (lf 100615985488007)) (node (lf 61027123585039) (lf 3228021) (lf 61027123585039) (lf 61027123585039)) (lf 6912811079) (lf 6778560549))) (node (node (node (lf 11208302727) (lf 110016824868412175078228012) (lf 11208302727) (lf 11208302727)) (node (lf 34636696838159) (lf 3424537) (lf 34636696838159) (lf 34636696838159)) (lf 7986470967) (lf 16175079625)) (node (node (lf 86321394720907) (lf 2023543) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119098552453) (lf 3211577) (lf 95119098552453) (lf 95119098552453)) (lf 11585104751532957843482) (lf 66526426865737)) (node (node (lf 9731940489) (lf 140204713140411) (lf 9731940489) (lf 9731940489)) (node (lf 25841543503883) (lf 3211609) (lf 25841543503883) (lf 25841543503883)) (lf 140200551768223) (lf 8523604055)) (node (node (lf 10330573011789929414664) (lf 141304224751809) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010555477762724118670) (lf 3506553) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57730333745223) (lf 6912794663))) (node (node (node (lf 13745036271621) (lf 7449927727) (lf 13745036271621) (lf 13745036271621)) (node (lf 105014031999119) (lf 3359007) (lf 105014031999119) (lf 105014031999119)) (lf 1515577) (lf 7852466261)) (node (node (lf 6346382602072256233604) (lf 136905775440087) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724199943) (lf 3547567) (lf 30239724199943) (lf 30239724199943)) (lf 12953493677) (lf 123709622493385)) (node (node (lf 10182981059645284720644) (lf 17249050845) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 102816082649227) (lf 3162467) (lf 102816082649227) (lf 102816082649227)) (lf 141300197744801) (lf 23623114846)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 3539325) (lf 106114751766697) (lf 106114751766697)) (lf 13490495625) (lf 62129454227529)))) (node (node (node (node (lf 2483200005) (lf 8255266891) (lf 2483200005) (lf 2483200005)) (node (lf 86871888846986) (lf 3424519) (lf 86871888846986) (lf 86871888846986)) (node (lf 1532085) (lf 2031736) (lf 1532085) (lf 1532085)) (lf 182526178598986)) (node (node (lf 110511187370117) (lf 17248952559) (lf 110511187370117) (lf 110511187370117)) (node (lf 88521223381137) (lf 3457321) (lf 88521223381137) (lf 88521223381137)) (lf 94300641405253634983526424) (lf 7986683991)) (node (node (lf 2080497671) (lf 13872496543863466164312) (lf 2080497671) (lf 2080497671)) (node (lf 57727112241189) (lf 3260747) (lf 57727112241189) (lf 57727112241189)) (lf 69823350956087) (lf 12765696389844702937114)) (node (node (lf 47832447049751) (lf 141304358887647) (lf 47832447049751) (lf 47832447049751)) (node (lf 11611185293) (lf 3211631) (lf 11611185293) (lf 11611185293)) (lf 125907840344261) (lf 1925351))) (node (node (node (lf 1543577607) (lf 59930564993069) (lf 1543577607) (lf 1543577607)) (node (lf 10805813389) (lf 3195157) (lf 10805813389) (lf 10805813389)) (lf 1482901) (lf 7449862159)) (node (node (lf 5033517067) (lf 13724918087123332661300) (lf 5033517067) (lf 5033517067)) (node (lf 29140078370853) (lf 3506479) (lf 29140078370853) (lf 29140078370853)) (lf 136901614182553) (lf 16577650839)) (node (node (lf 149534722342920) (lf 69827377979483) (lf 149534722342920) (lf 149534722342920)) (node (lf 97318121824393) (lf 3195219) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 6510338139)) (node (node (lf 963870386017198214) (lf 141304359002361) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11142328850567594852366) (lf 3162487) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 56629748359175) (lf 15369543845))) (node (node (node (lf 13355835527) (lf 62129856929839) (lf 13355835527) (lf 13355835527)) (node (lf 10551960965571011592206) (lf 3162395) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 93696104730989123407757334) (lf 131956429390024)) (node (node (lf 112710479093899) (lf 66528440279127) (lf 112710479093899) (lf 112710479093899)) (node (lf 125905424130181) (lf 3473723) (lf 125905424130181) (lf 125905424130181)) (lf 2056379) (lf 53332287234073)) (node (node (lf 6493974569610265067656) (lf 139654822969530) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 32438747488267) (lf 3391835) (lf 32438747488267) (lf 32438747488267)) (lf 1581121) (lf 105785658228184424664186910)) (node (node (lf 10330573028832560971784) (lf 141303956250849) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8781505959783715618958) (lf 3195259) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933166948361) (lf 16040911015))) (node (node (node (lf 40133852209157) (lf 132507192090799) (lf 40133852209157) (lf 40133852209157)) (node (lf 7010483411371519295630) (lf 3522847) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 31339772715033) (lf 7852433429)) (node (node (lf 7527046286980775231620) (lf 140204310323383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144912193109426215) (lf 3260741) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 16980123821) (lf 119311307448473)) (node (node (lf 117108525703317) (lf 69827243728991) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053944578930204810) (lf 3309923) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12953460897) (lf 15101321433)) (node (node (lf 17044376608779) (lf 3285391) (lf 17044376608779) (lf 17044376608779)) (node (lf 132504104607917) (lf 3441023) (lf 132504104607917) (lf 132504104607917)) (lf 6107537483) (lf 57731139051561))))) (node (node (node (node (node (lf 90117) (lf 108807751488355205487820840) (lf 90117) (lf 90117)) (node (lf 50031738724379) (lf 3391749) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607889) (lf 1245208) (lf 132504104607889) (lf 132504104607889)) (lf 58829040082955)) (node (node (lf 40134926082057) (lf 140203773452463) (lf 40134926082057) (lf 40134926082057)) (node (lf 8191210140077751713934) (lf 3309861) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524816023605) (lf 14564368533)) (node (node (lf 1140973579) (lf 1144050110474928310) (lf 1140973579) (lf 1140973579)) (node (lf 127005338443943) (lf 3260743) (lf 127005338443943) (lf 127005338443943)) (lf 16979959965) (lf 136903761928345)) (node (node (lf 954862087250813060) (lf 69826975227999) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1351139264859291684) (lf 3424615) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 46734412161093) (lf 15101304993))) (node (node (node (lf 10000343173) (lf 16040943819) (lf 10000343173) (lf 10000343173)) (node (lf 156132597514260) (lf 3358987) (lf 156132597514260) (lf 156132597514260)) (lf 3825639445) (lf 121509793800333)) (node (node (lf 110512261243017) (lf 68727597867109) (lf 110512261243017) (lf 110512261243017)) (node (lf 123708011454621) (lf 3309867) (lf 123708011454621) (lf 123708011454621)) (lf 136901614297257) (lf 5839052823)) (node (node (lf 96216999387275) (lf 13872496542763149099064) (lf 96216999387275) (lf 96216999387275)) (node (lf 57727112224777) (lf 3440973) (lf 57727112224777) (lf 57727112224777)) (lf 69823216705583) (lf 123709890863261)) (node (node (lf 10256777044239291965446) (lf 140204578693311) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 61026049810471) (lf 3441009) (lf 61026049810471) (lf 61026049810471)) (lf 125907840311429) (lf 7047258181))) (node (node (node (lf 4764852231) (lf 68727060930605) (lf 4764852231) (lf 4764852231)) (node (lf 8117288054694580748428) (lf 3211543) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1499191) (lf 1504262754990080014)) (node (node (lf 10403045515) (lf 136905641205973) (lf 10403045515) (lf 10403045515)) (node (lf 55528894341157) (lf 3277107) (lf 55528894341157) (lf 55528894341157)) (lf 1531963) (lf 53332287348761)) (node (node (lf 79724190736521) (lf 69827243630683) (lf 79724190736521) (lf 79724190736521)) (node (lf 828759099802173604) (lf 3391829) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117023) (lf 53332690001951)) (node (node (lf 48929945346069) (lf 141304358969569) (lf 48929945346069) (lf 48929945346069)) (node (lf 96218744414351) (lf 3309943) (lf 96218744414351) (lf 96218744414351)) (lf 117661167575174) (lf 7047274567))) (node (node (node (lf 1122313) (lf 69826572574767) (lf 1122313) (lf 1122313)) (node (lf 88521357582479) (lf 3326235) (lf 88521357582479) (lf 88521357582479)) (lf 12819292327) (lf 745557)) (node (node (lf 95118293082253) (lf 13798732086666477748278) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 3350935) (lf 1368103) (lf 1368103)) (lf 16845856923) (lf 103972048106303450790821912)) (node (node (lf 29138736029701) (lf 208915598884972) (lf 29138736029701) (lf 29138736029701)) (node (lf 10994736881380184383498) (lf 3375457) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028280) (lf 139653010940118)) (node (node (lf 119309428007063) (lf 9482770506747171700928) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 3342715) (lf 132503030849709) (lf 132503030849709)) (lf 12101532526851584983048) (lf 66528037642343)))) (node (node (node (node (lf 1138821) (lf 7449976939) (lf 1138821) (lf 1138821)) (node (lf 50031738707979) (lf 3457285) (lf 50031738707979) (lf 50031738707979)) (node (lf 8855301943827497320592) (lf 1409068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15705145547)) (node (node (lf 92918464454791) (lf 1974385) (lf 92918464454791) (lf 92918464454791)) (node (lf 123705863954589) (lf 3227943) (lf 123705863954589) (lf 123705863954589)) (lf 35737953443865) (lf 16443416773)) (node (node (lf 25840603766799) (lf 66528440295513) (lf 25840603766799) (lf 25840603766799)) (node (lf 127005875364007) (lf 3408201) (lf 127005875364007) (lf 127005875364007)) (lf 1135009372759752860) (lf 9150593986187843141784)) (node (node (lf 30238650343447) (lf 14093884496544902529118) (lf 30238650343447) (lf 30238650343447)) (node (lf 164933992292388) (lf 3178857) (lf 164933992292388) (lf 164933992292388)) (lf 46734143692805) (lf 9445746397716005191840))) (node (node (node (lf 11074117765) (lf 15772246187) (lf 11074117765) (lf 11074117765)) (node (lf 19059154964) (lf 3375377) (lf 19059154964) (lf 19059154964)) (lf 7852171285) (lf 5033746447)) (node (node (lf 7379454317793767399556) (lf 66528306044981) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 123708011454609) (lf 3440941) (lf 123708011454609) (lf 123708011454609)) (lf 136902151184565) (lf 16577667287)) (node (node (lf 96217938911371) (lf 1153058410315284664) (lf 96217938911371) (lf 96217938911371)) (node (lf 10920940888539839889416) (lf 3359055) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 69823216672799) (lf 139103053717661)) (node (node (lf 100615582834823) (lf 140203773386943) (lf 100615582834823) (lf 100615582834823)) (node (lf 34637770711055) (lf 3539313) (lf 34637770711055) (lf 34637770711055)) (lf 1026937276964839556) (lf 7315693605))) (node (node (node (lf 79187223900077411688054791) (lf 59930162339885) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 34636696870927) (lf 3326231) (lf 34636696870927) (lf 34636696870927)) (lf 7986421815) (lf 16175079629)) (node (node (lf 13624369291) (lf 1135043461982748852) (lf 13624369291) (lf 13624369291)) (node (lf 10773348927599102173188) (lf 3424567) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 3959775259) (lf 53332287332425)) (node (node (lf 10805715087) (lf 13946297033705294348346) (lf 10805715087) (lf 10805715087)) (node (lf 828759099802157192) (lf 3424599) (lf 828759099802157192) (lf 828759099802157192)) (lf 105015642808479) (lf 8523604059)) (node (node (lf 48929945329673) (lf 141304358772929) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015105872015) (lf 3424633) (lf 105015105872015) (lf 105015105872015)) (lf 48933166964805) (lf 7449927719))) (node (node (node (lf 22541666164743) (lf 7449960495) (lf 22541666164743) (lf 22541666164743)) (node (lf 105014032031895) (lf 3473693) (lf 105014032031895) (lf 105014032031895)) (lf 16577388711) (lf 1753300)) (node (node (lf 112710479093893) (lf 140204444672231) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239321546759) (lf 3473729) (lf 30239321546759) (lf 30239321546759)) (lf 12550774941) (lf 136903762043081)) (node (node (lf 46731190509573) (lf 139105067245789) (lf 46731190509573) (lf 46731190509573)) (node (lf 129204361732267) (lf 3490145) (lf 129204361732267) (lf 129204361732267)) (lf 17248559295) (lf 193520556818520)) (node (node (lf 6789122479188201341064) (lf 3162371) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783057) (lf 3441021) (lf 106114751783057) (lf 106114751783057)) (lf 14564270279) (lf 66527500754985)))) (node (node (node (node (lf 1409359877) (lf 8255299691) (lf 1409359877) (lf 1409359877)) (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 483383) (lf 1671244) (lf 483383) (lf 483383)) (lf 1495254455082893380)) (node (node (lf 84122371432581) (lf 202317723713644) (lf 84122371432581) (lf 84122371432581)) (node (lf 106113677910161) (lf 3375401) (lf 106113677910161) (lf 106113677910161)) (lf 94298575369917379513745432) (lf 1761367)) (node (node (lf 2080497675) (lf 66528306077753) (lf 2080497675) (lf 2080497675)) (node (lf 1384489) (lf 3539273) (lf 1384489) (lf 1384489)) (lf 69823350956091) (lf 8255135819)) (node (node (lf 47832447000599) (lf 14093884494345342271550) (lf 47832447000599) (lf 47832447000599)) (node (lf 95119232770189) (lf 3391851) (lf 95119232770189) (lf 95119232770189)) (lf 11953940565910847266820) (lf 194620672491620))) (node (node (node (lf 7231862348606289805445) (lf 62129722712109) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10537361549) (lf 3490065) (lf 10537361549) (lf 10537361549)) (lf 12416622741) (lf 7449862215)) (node (node (lf 5033287691) (lf 68727329169461) (lf 5033287691) (lf 5033287691)) (node (lf 8265006124671624773776) (lf 3359023) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115288604825) (lf 14967038103)) (node (node (lf 783713206178758790) (lf 1153058410180837560) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716168335525) (lf 3490127) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 1135030266232406172)) (node (node (lf 118208171532423) (lf 9445881521099197104318) (lf 118208171532423) (lf 118208171532423)) (node (lf 11142112669538808283150) (lf 3277173) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 4899528711) (lf 107598678076773038304034852))) (node (node (node (lf 13355786375) (lf 1957999) (lf 13355786375) (lf 13355786375)) (node (lf 52231030431767) (lf 3473689) (lf 52231030431767) (lf 52231030431767)) (lf 3691307031) (lf 15101141137)) (node (node (lf 95117487743115) (lf 69827109511271) (lf 95117487743115) (lf 95117487743115)) (node (lf 125905692598437) (lf 3309881) (lf 125905692598437) (lf 125905692598437)) (lf 1564859) (lf 48933972287513)) (node (node (lf 10805715085) (lf 139105067163835) (lf 10805715085) (lf 10805715085)) (node (lf 58827026571307) (lf 3293529) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751548590) (lf 6376054815)) (node (node (lf 10330573028832560988180) (lf 141304224686305) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8781505959783715651750) (lf 3539321) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933166964745) (lf 108203214782563847118569510))) (node (node (node (lf 22541129293829) (lf 8523735087) (lf 22541129293829) (lf 22541129293829)) (node (lf 122606218043535) (lf 3408159) (lf 122606218043535) (lf 122606218043535)) (lf 35737953558569) (lf 5973385237)) (node (node (lf 7526974222789667537028) (lf 136905775440055) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628003266567) (lf 3178821) (lf 56628003266567) (lf 56628003266567)) (lf 12953493661) (lf 136904298930389)) (node (node (lf 10182981059645553156100) (lf 1153060609606975708) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 129205167055019) (lf 3195235) (lf 129205167055019) (lf 129205167055019)) (lf 12953526449) (lf 193520556818520)) (node (node (lf 7969822190145161576584) (lf 3227907) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318390276241) (lf 3359103) (lf 97318390276241) (lf 97318390276241)) (lf 14564270217) (lf 62129454227497)))) (node (node (node (node (lf 4630683653) (lf 8255266859) (lf 4630683653) (lf 4630683653)) (node (lf 102265051635850) (lf 3522823) (lf 102265051635850) (lf 102265051635850)) (node (lf 1532087) (lf 2064508) (lf 1532087) (lf 1532087)) (lf 182526178598980)) (node (node (lf 110512261111941) (lf 16175194289) (lf 110512261111941) (lf 110512261111941)) (node (lf 106113677893785) (lf 3506473) (lf 106113677893785) (lf 106113677893785)) (lf 106115288719529) (lf 5973401623)) (node (node (lf 3154239495) (lf 13872496543863466164280) (lf 3154239495) (lf 3154239495)) (node (lf 31338833174537) (lf 3293515) (lf 31338833174537) (lf 31338833174537)) (lf 35738356146207) (lf 123709890928845)) (node (node (lf 47832446984199) (lf 140204578889967) (lf 47832446984199) (lf 47832446984199)) (node (lf 792728653582860428) (lf 3260783) (lf 792728653582860428) (lf 792728653582860428)) (lf 112713432342661) (lf 15705358564))) (node (node (node (lf 2617319431) (lf 68727060930661) (lf 2617319431) (lf 2617319431)) (node (lf 14832378013) (lf 3227925) (lf 14832378013) (lf 14832378013)) (lf 2007221) (lf 1504262754990112838)) (node (node (lf 9814001136677396004875) (lf 13724936101521842143284) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 24741763391493) (lf 3522863) (lf 24741763391493) (lf 24741763391493)) (lf 7084382990303170461848) (lf 9076798002144061472918)) (node (node (lf 149534722342920) (lf 69827377979451) (lf 149534722342920) (lf 149534722342920)) (node (lf 101716168335497) (lf 3227987) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 69825498701915)) (node (node (lf 963870386419851398) (lf 141304359002353) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11142328850567594819598) (lf 3211639) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 6912925767) (lf 134155788124324))) (node (node (node (lf 11208417415) (lf 69826572574823) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777399830) (lf 3195163) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12819308727) (lf 123158994157712)) (node (node (lf 112711552835723) (lf 66528440279095) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905692565637) (lf 3211583) (lf 125905692565637) (lf 125905692565637)) (lf 12819325083) (lf 66526963769369)) (node (node (lf 1220629) (lf 2072701) (lf 1220629) (lf 1220629)) (node (lf 58827831894059) (lf 3473755) (lf 58827831894059) (lf 58827831894059)) (lf 175926223028280) (lf 140202833862871)) (node (node (lf 84122774184073) (lf 141303956250817) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959233624260750) (lf 3219847) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 57729259970569) (lf 16577781959))) (node (node (node (lf 40134925950981) (lf 140203907735783) (lf 40134925950981) (lf 40134925950981)) (node (lf 8191075032088930599054) (lf 3178789) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 66524279136297) (lf 12544308436063486509076)) (node (node (lf 7527046286980976582788) (lf 140204310192311) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10847144912192706764806) (lf 3293509) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16980123805) (lf 136903762026649)) (node (node (lf 99516071190661) (lf 69827243728959) (lf 99516071190661) (lf 99516071190661)) (node (lf 1053944579064422538) (lf 3342691) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 17248559281) (lf 141302345490649)) (node (node (lf 32437673631771) (lf 3293443) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030833297) (lf 3473791) (lf 132503030833297) (lf 132503030833297)) (lf 7181279307) (lf 66528037642313))))) (node (node (node (node (node (lf 90119) (lf 108807456308923179341512744) (lf 90119) (lf 90119)) (node (lf 32437673615371) (lf 3416479) (lf 32437673615371) (lf 32437673615371)) (node (lf 7084346957107568115856) (lf 1277980) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6107521035)) (node (node (lf 79790579942186610048679940) (lf 1144046262788374758) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88521357631641) (lf 3326245) (lf 88521357631641) (lf 88521357631641)) (lf 31339638497305) (lf 14832804037)) (node (node (lf 17043571204103) (lf 2039929) (lf 17043571204103) (lf 17043571204103)) (node (lf 100616656707719) (lf 3293511) (lf 100616656707719) (lf 100616656707719)) (lf 864793395117523100) (lf 9150593986187843240136)) (node (node (lf 954862087519248516) (lf 69826975227967) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1351139264859291684) (lf 3457383) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 55530505183301) (lf 17248821465))) (node (node (node (lf 11074084997) (lf 16040943787) (lf 11074084997) (lf 11074084997)) (node (lf 156132597514260) (lf 3391755) (lf 156132597514260) (lf 156132597514260)) (lf 7852204085) (lf 990904631520952460)) (node (node (lf 7379382255801213173892) (lf 68727597867093) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106113677861009) (lf 3326251) (lf 106113677861009) (lf 106113677861009)) (lf 136901614297241) (lf 7986667543)) (node (node (lf 87420906365063) (lf 136905775554745) (lf 87420906365063) (lf 87420906365063)) (node (lf 57728185999369) (lf 3457357) (lf 57728185999369) (lf 57728185999369)) (lf 69823216705567) (lf 139103322218653)) (node (node (lf 87421443301511) (lf 140204310388959) (lf 87421443301511) (lf 87421443301511)) (node (lf 34637770743823) (lf 3457393) (lf 34637770743823) (lf 34637770743823)) (lf 954875284611965060) (lf 7047258149))) (node (node (node (lf 2617434119) (lf 62129722466349) (lf 2617434119) (lf 2617434119)) (node (lf 1302559) (lf 3227927) (lf 1302559) (lf 1302559)) (lf 4228325431) (lf 15101173961)) (node (node (lf 11476787339) (lf 136905641205941) (lf 11476787339) (lf 11476787339)) (node (lf 55528357404677) (lf 3309875) (lf 55528357404677) (lf 55528357404677)) (lf 4228341803) (lf 66526426882121)) (node (node (lf 9731956877) (lf 69827243630651) (lf 9731956877) (lf 9731956877)) (node (lf 792726454291169416) (lf 3424597) (lf 792726454291169416) (lf 792726454291169416)) (lf 105015911243935) (lf 8523620447)) (node (node (lf 31337759301641) (lf 141304358969537) (lf 31337759301641) (lf 31337759301641)) (node (lf 131403384971431) (lf 3342711) (lf 131403384971431) (lf 131403384971431)) (lf 126457260597382) (lf 7047274535))) (node (node (node (lf 13745036271623) (lf 7584210991) (lf 13745036271623) (lf 13745036271623)) (node (lf 105014166282391) (lf 3375389) (lf 105014166282391) (lf 105014166282391)) (lf 12819292311) (lf 745559)) (node (node (lf 112710479126669) (lf 13798732086666477617206) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239724216359) (lf 3375425) (lf 30239724216359) (lf 30239724216359)) (lf 12953542829) (lf 123709622509769)) (node (node (lf 46730922074117) (lf 1711436586065756268) (lf 46730922074117) (lf 46730922074117)) (node (lf 10994736881380318601226) (lf 3408225) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 21475369016) (lf 123160269340830)) (node (node (lf 101715631349909) (lf 9482770506747171569856) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 3375485) (lf 106114751783081) (lf 106114751783081)) (lf 12101532535098123534344) (lf 62129454243913)))) (node (node (node (node (lf 1138823) (lf 8255283307) (lf 1138823) (lf 1138823)) (node (lf 10404369013426366930954) (lf 3482023) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8855301943827363070096) (lf 1425454) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15705137290)) (node (node (lf 92919001325703) (lf 1657386792662171752) (lf 92919001325703) (lf 92919001325703)) (node (lf 88521357598865) (lf 3260711) (lf 88521357598865) (lf 88521357598865)) (lf 66524816023593) (lf 14295802005)) (node (node (lf 2080514063) (lf 66528440295481) (lf 2080514063) (lf 2080514063)) (node (lf 1035923583082487942) (lf 3424585) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1564735) (lf 6376087627)) (node (node (lf 47830836387863) (lf 14093884496544902529086) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686315) (lf 3211625) (lf 11879686315) (lf 11879686315)) (lf 55530236715013) (lf 843877))) (node (node (node (lf 13221601413) (lf 1126030764498567338) (lf 13221601413) (lf 13221601413)) (node (lf 88521223397517) (lf 3408145) (lf 88521223397517) (lf 88521223397517)) (lf 11363716797751741415444) (lf 7449862219)) (node (node (lf 1138699) (lf 66528305913909) (lf 1138699) (lf 1138699)) (node (lf 7084274890716363292816) (lf 3457325) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 101716973658265) (lf 14564384919)) (node (node (lf 96217938911367) (lf 9445854497302812229816) (lf 96217938911367) (lf 96217938911367)) (node (lf 89464347826474012186542088) (lf 3408207) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216607263) (lf 139103053652125)) (node (node (lf 118207768879239) (lf 9445881521099734106334) (lf 118207768879239) (lf 118207768879239)) (node (lf 61027123585063) (lf 3178869) (lf 61027123585063) (lf 61027123585063)) (lf 1630279) (lf 7852564549))) (node (node (node (lf 9597689991) (lf 68726792233005) (lf 9597689991) (lf 9597689991)) (node (lf 52228882915343) (lf 3375385) (lf 52228882915343) (lf 52228882915343)) (lf 4228309031) (lf 15101173905)) (node (node (lf 13624500363) (lf 1135043461982617780) (lf 13624500363) (lf 13624500363)) (node (lf 10773348927599370608644) (lf 3473719) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8254873643) (lf 66526963769429)) (node (node (lf 11879456911) (lf 13946306040904549089338) (lf 11879456911) (lf 11879456911)) (node (lf 1400875) (lf 3539287) (lf 1400875) (lf 1400875)) (lf 140200551833775) (lf 6376087583)) (node (node (lf 48932092846089) (lf 141304224751857) (lf 48932092846089) (lf 48932092846089)) (node (lf 131404458746023) (lf 3449251) (lf 131404458746023) (lf 131404458746023)) (lf 57729259987013) (lf 7986798663))) (node (node (node (lf 40133852209159) (lf 8523735143) (lf 40133852209159) (lf 40133852209159)) (node (lf 122606218076311) (lf 3490077) (lf 122606218076311) (lf 122606218076311)) (lf 16577388695) (lf 1744981)) (node (node (lf 112711552835717) (lf 140204444672215) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540153895) (lf 3506497) (lf 56628540153895) (lf 56628540153895)) (lf 16980074669) (lf 119311441666201)) (node (node (lf 46732801187861) (lf 16980599029) (lf 46732801187861) (lf 46732801187861)) (node (lf 102815948431499) (lf 3514795) (lf 102815948431499) (lf 102815948431499)) (lf 106115691389105) (lf 193520556818520)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607919) (lf 3473789) (lf 132504104607919) (lf 132504104607919)) (lf 13490512009) (lf 57731273269289)))) (node (node (node (node (lf 2483101701) (lf 7449960523) (lf 2483101701) (lf 2483101701)) (node (lf 102814874558603) (lf 3358983) (lf 102814874558603) (lf 102814874558603)) (node (lf 168229171806260) (lf 1835104) (lf 168229171806260) (lf 168229171806260)) (lf 182524098199620)) (node (node (lf 92918464454789) (lf 202317723713640) (lf 92918464454789) (lf 92918464454789)) (node (lf 123705863954577) (lf 3408169) (lf 123705863954577) (lf 123705863954577)) (lf 94300641436780481776877608) (lf 6376071255)) (node (node (lf 3154239499) (lf 66528305946681) (lf 3154239499) (lf 3154239499)) (node (lf 31338833174565) (lf 3195211) (lf 31338833174565) (lf 31338833174565)) (lf 35738356211759) (lf 6107521051)) (node (node (lf 30238650327047) (lf 141304358953199) (lf 30238650327047) (lf 30238650327047)) (node (lf 11611234445) (lf 3457387) (lf 11611234445) (lf 11611234445)) (lf 11953940565911115702276) (lf 1892581))) (node (node (node (lf 1105927) (lf 68726792478797) (lf 1105927) (lf 1105927)) (node (lf 14832345243) (lf 3522833) (lf 14832345243) (lf 14832345243)) (lf 16443187381) (lf 6375923727)) (node (node (lf 2885902347) (lf 64328208916533) (lf 2885902347) (lf 2885902347)) (node (lf 8265006124671490523280) (lf 3408175) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 136902151184553) (lf 16577650887)) (node (node (lf 1187857) (lf 2056315) (lf 1187857) (lf 1187857)) (node (lf 92919941079177) (lf 3539279) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 1135028616360984732)) (node (node (lf 118209782210711) (lf 9445881518900173848766) (lf 118209782210711) (lf 118209782210711)) (node (lf 11142328850567594852390) (lf 3309941) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 56630687899719) (lf 16443547845))) (node (node (node (lf 10134610055) (lf 69826572574827) (lf 10134610055) (lf 10134610055)) (node (lf 52231030431759) (lf 3490073) (lf 52231030431759) (lf 52231030431759)) (lf 7986405415) (lf 16174882961)) (node (node (lf 112709673787531) (lf 69827109511255) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517145063557) (lf 3326265) (lf 99517145063557) (lf 99517145063557)) (lf 1532075) (lf 66526426865689)) (node (node (lf 10805715081) (lf 140204578791611) (lf 10805715081) (lf 10805715081)) (node (lf 32438613270539) (lf 3342681) (lf 32438613270539) (lf 32438613270539)) (lf 9371810785588751548574) (lf 69825364418591)) (node (node (lf 84628054252196339615170568) (lf 141304224686273) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781442908838841073806) (lf 3162491) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 57729259986953) (lf 16577847527))) (node (node (node (lf 40133315338245) (lf 110621361578709332567834670) (lf 40133315338245) (lf 40133315338245)) (node (lf 122608365592727) (lf 3473695) (lf 122608365592727) (lf 122608365592727)) (lf 35737953558553) (lf 7852433477)) (node (node (lf 7527046280383705464964) (lf 136905775308983) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540137479) (lf 3195205) (lf 56628540137479) (lf 56628540137479)) (lf 16980123829) (lf 123709622493337)) (node (node (lf 86321931657349) (lf 2089087) (lf 86321931657349) (lf 86321931657349)) (node (lf 129204361715851) (lf 3228003) (lf 129204361715851) (lf 129204361715851)) (lf 12953526433) (lf 23623114840)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 3383707) (lf 132503030833321) (lf 132503030833321)) (lf 972888033719779464) (lf 66527500738633)))) (node (node (node (node (lf 4630814725) (lf 7181262891) (lf 4630814725) (lf 4630814725)) (node (lf 102265185853578) (lf 3178761) (lf 102265185853578) (lf 102265185853578)) (node (lf 12483739828) (lf 2080894) (lf 12483739828) (lf 12483739828)) (lf 13758980293)) (node (node (lf 92919001391241) (lf 17248952497) (lf 92919001391241) (lf 92919001391241)) (node (lf 123705863938201) (lf 3522857) (lf 123705863938201) (lf 123705863938201)) (lf 106115288719513) (lf 7986733143)) (node (node (lf 3154370575) (lf 13872496543863466033208) (lf 3154370575) (lf 3154370575)) (node (lf 57728185999399) (lf 3342667) (lf 57728185999399) (lf 57728185999399)) (lf 69823350956079) (lf 139103322218709)) (node (node (lf 10256632915856673923078) (lf 140204578889951) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1433647) (lf 3285391) (lf 1433647) (lf 1433647)) (lf 125908377215173) (lf 1876069))) (node (node (node (lf 4764803079) (lf 62129722662989) (lf 4764803079) (lf 4764803079)) (node (lf 10537312397) (lf 3277077) (lf 10537312397) (lf 10537312397)) (lf 12148056213) (lf 1504253957554880526)) (node (node (lf 9597722763) (lf 139104933028069) (lf 9597722763) (lf 9597722763)) (node (lf 55528357437477) (lf 3162419) (lf 55528357437477) (lf 55528357437477)) (lf 9150449853405433594024) (lf 1777753)) (node (node (lf 18253750286) (lf 68727732002907) (lf 18253750286) (lf 18253750286)) (node (lf 101716705222821) (lf 3277139) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117047) (lf 53332690034719)) (node (node (lf 1253401) (lf 141304359002337) (lf 1253401) (lf 1253401)) (node (lf 91277957943849737030778894) (lf 3228023) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6912794631) (lf 1892455))) (node (node (node (lf 13355901063) (lf 7584211047) (lf 13355901063) (lf 13355901063)) (node (lf 10551960982613777399822) (lf 3244315) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12416639143) (lf 131955087179920)) (node (node (lf 86321394720901) (lf 66528440148023) (lf 86321394720901) (lf 86321394720901)) (node (lf 1026919682631073957) (lf 3277119) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16845889723) (lf 66526426767385)) (node (node (lf 15944596496389) (lf 1711436586065756268) (lf 15944596496389) (lf 15944596496389)) (node (lf 58827026554891) (lf 3539291) (lf 58827026554891) (lf 58827026554891)) (lf 175926223028280) (lf 123710025162911)) (node (node (lf 101715094462613) (lf 141303956119745) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 3244411) (lf 97318524526761) (lf 97318524526761)) (lf 57730333745161) (lf 16577781927))) (node (node (node (lf 22541666230281) (lf 132507192058031) (lf 22541666230281) (lf 22541666230281)) (node (lf 8191210140627843104918) (lf 3195173) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136281) (lf 14832836821)) (node (node (lf 1171471) (lf 135805189939383) (lf 1171471) (lf 1171471)) (node (lf 10847144912193109417990) (lf 3342661) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12148121757) (lf 136904298930377)) (node (node (lf 117108257235077) (lf 69827243663455) (lf 117108257235077) (lf 117108257235077)) (node (lf 1417261) (lf 3391845) (lf 1417261) (lf 1417261)) (lf 17248559265) (lf 17248821471)) (node (node (lf 50029859676187) (lf 3318163) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751733905) (lf 3506559) (lf 106114751733905) (lf 106114751733905)) (lf 5167996939) (lf 66528037642281))))) (node (node (node (node (node (lf 141837671120900) (lf 108807751456828358694338600) (lf 141837671120900) (lf 141837671120900)) (node (lf 50029859659787) (lf 3424517) (lf 50029859659787) (lf 50029859659787)) (node (lf 8855301943827497320616) (lf 1294366) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 58829979607051)) (node (node (lf 79791760605869319544422404) (lf 1080995317913796782) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88521357631633) (lf 3162407) (lf 88521357631633) (lf 88521357631633)) (lf 66524279119913) (lf 16443482325)) (node (node (lf 25839664226311) (lf 66528440393833) (lf 25839664226311) (lf 25839664226311)) (node (lf 127005875314855) (lf 3342663) (lf 127005875314855) (lf 127005875314855)) (lf 1135012671697354924) (lf 8265118743802991411352)) (node (node (lf 1237015) (lf 69826975096895) (lf 1237015) (lf 1237015)) (node (lf 164933992292394) (lf 3506535) (lf 164933992292394) (lf 164933992292394)) (lf 42336097181701) (lf 15101272225))) (node (node (node (lf 13221568645) (lf 16846250187) (lf 13221568645) (lf 13221568645)) (node (lf 19059154970) (lf 3522827) (lf 19059154970) (lf 19059154970)) (lf 3557072917) (lf 6375956551)) (node (node (lf 7379454313395251101828) (lf 68727597867061) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 123705863905425) (lf 3375405) (lf 123705863905425) (lf 123705863905425)) (lf 106115288703145) (lf 103367511432038939215052822)) (node (node (lf 96216999387271) (lf 136905641107641) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920724715757726105608) (lf 3490125) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638307647519) (lf 139103053717709)) (node (node (lf 100615985504407) (lf 140204310388927) (lf 100615985504407) (lf 100615985504407)) (node (lf 61027123585067) (lf 3482023) (lf 61027123585067) (lf 61027123585067)) (lf 1026932878649892996) (lf 7852630117))) (node (node (node (lf 4764917767) (lf 68726792429645) (lf 4764917767) (lf 4764917767)) (node (lf 17044242358287) (lf 3277079) (lf 17044242358287) (lf 17044242358287)) (lf 3825655847) (lf 16174915785)) (node (node (lf 13624270987) (lf 136905641074869) (lf 13624270987) (lf 13624270987)) (node (lf 55528894275589) (lf 3326259) (lf 55528894275589) (lf 55528894275589)) (lf 4228341787) (lf 48934106505241)) (node (node (lf 97316511015049) (lf 69827243499579) (lf 97316511015049) (lf 97316511015049)) (node (lf 828755251310133384) (lf 3473749) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866543) (lf 6510338079)) (node (node (lf 48932092846103) (lf 141304358904033) (lf 48932092846103) (lf 48932092846103)) (node (lf 131404458746027) (lf 3375481) (lf 131404458746027) (lf 131404458746027)) (lf 126458200121478) (lf 7986864231))) (node (node (node (lf 22541129293831) (lf 8523735147) (lf 22541129293831) (lf 22541129293831)) (node (lf 122606352326799) (lf 3391773) (lf 122606352326799) (lf 122606352326799)) (lf 16577454263) (lf 185823505596500)) (node (node (lf 112711552868493) (lf 13798705064517816729654) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841275035655) (lf 3408193) (lf 25841275035655) (lf 25841275035655)) (lf 12953542813) (lf 136904298930391)) (node (node (lf 46732801155093) (lf 208915598835820) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082665643) (lf 3440993) (lf 102816082665643) (lf 102816082665643)) (lf 12953575601) (lf 139652943757470)) (node (node (lf 119307280490633) (lf 9482770506746634698944) (lf 119307280490633) (lf 119307280490633)) (node (lf 97318524493969) (lf 3391869) (lf 97318524493969) (lf 97318524493969)) (lf 12101532535098123517960) (lf 62129454243881)))) (node (node (node (node (lf 9262121092) (lf 7315742795) (lf 9262121092) (lf 9262121092)) (node (lf 10404369013426501148682) (lf 3514795) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 450613) (lf 1572928) (lf 450613) (lf 450613)) (lf 1679437)) (node (node (lf 110511187370119) (lf 1657386792662171752) (lf 110511187370119) (lf 110511187370119)) (node (lf 106113677910169) (lf 3309863) (lf 106113677910169) (lf 106113677910169)) (lf 66524816023577) (lf 16443416725)) (node (node (lf 3154255887) (lf 66528440164409) (lf 3154255887) (lf 3154255887)) (node (lf 1035927981128999046) (lf 3457353) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356244527) (lf 8255168603)) (node (node (lf 30238247673863) (lf 14093884496544902398014) (lf 30238247673863) (lf 30238247673863)) (node (lf 97318390292621) (lf 3342697) (lf 97318390292621) (lf 97318390292621)) (lf 55530505150469) (lf 876645))) (node (node (node (lf 11074183301) (lf 68727060930667) (lf 11074183301) (lf 11074183301)) (node (lf 86322065875085) (lf 3440913) (lf 86322065875085) (lf 86322065875085)) (lf 1515701) (lf 6375956495)) (node (node (lf 1812062219) (lf 68727329300565) (lf 1812062219) (lf 1812062219)) (node (lf 8264866511433774596240) (lf 3506477) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136901614280873) (lf 14967038151)) (node (node (lf 711647915559436422) (lf 1121531563521802424) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 10920940896786378440712) (lf 3440975) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 96114251527134608856891438) (lf 1008927826794610844)) (node (node (lf 118209782161559) (lf 9445881521099734106302) (lf 118209782161559) (lf 118209782161559)) (node (lf 61026049777679) (lf 3195253) (lf 61026049777679) (lf 61026049777679)) (lf 5839069255) (lf 7852564517))) (node (node (node (lf 10134560903) (lf 110016824881924623630630956) (lf 10134560903) (lf 10134560903)) (node (lf 52231030431771) (lf 3408153) (lf 52231030431771) (lf 52231030431771)) (lf 4228309015) (lf 16174915729)) (node (node (lf 7453250302387237781643) (lf 1135041811574325428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517413531813) (lf 3178809) (lf 99517413531813) (lf 99517413531813)) (lf 8254873627) (lf 53332287332377)) (node (node (lf 97316510998665) (lf 140204713140459) (lf 97316510998665) (lf 97316510998665)) (node (lf 32438747504683) (lf 3178841) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833759) (lf 69825364451359)) (node (node (lf 10330428896601853558792) (lf 141304224751841) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131403384938639) (lf 3473785) (lf 131403384938639) (lf 131403384938639)) (lf 40136939708425) (lf 7986798631))) (node (node (node (lf 40134925950983) (lf 69826438291503) (lf 40134925950983) (lf 40134925950983)) (node (lf 122608365592731) (lf 3522845) (lf 122608365592731) (lf 122608365592731)) (lf 9076653869361651826838) (lf 5973385285)) (node (node (lf 112711552966797) (lf 140204444672183) (lf 112711552966797) (lf 112711552966797)) (node (lf 56627600613383) (lf 3522881) (lf 56627600613383) (lf 56627600613383)) (lf 16980074653) (lf 136903762043033)) (node (node (lf 46732801122309) (lf 16980599005) (lf 46732801122309) (lf 46732801122309)) (node (lf 129204227498123) (lf 3539297) (lf 129204227498123) (lf 129204227498123)) (lf 141300197744817) (lf 193520556818520)) (node (node (lf 7969822190145161576596) (lf 3195139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849681) (lf 3506557) (lf 132503030849681) (lf 132503030849681)) (lf 14564270277) (lf 66528037642341)))) (node (node (node (node (lf 4630585349) (lf 7449960491) (lf 4630585349) (lf 4630585349)) (node (lf 102815008776331) (lf 3383707) (lf 102815008776331) (lf 102815008776331)) (node (lf 1499317) (lf 1966192) (lf 1499317) (lf 1499317)) (lf 1495254455082893380)) (node (node (lf 92919001325701) (lf 202317723697256) (lf 92919001325701) (lf 92919001325701)) (node (lf 123708011454623) (lf 3424553) (lf 123708011454623) (lf 123708011454623)) (lf 94300641436780481776877592) (lf 5973401671)) (node (node (lf 25840603750407) (lf 66527500640313) (lf 25840603750407) (lf 25840603750407)) (node (lf 22542605918217) (lf 3244363) (lf 22542605918217) (lf 22542605918217)) (lf 35738356211743) (lf 8255135771)) (node (node (lf 47830836371463) (lf 141304358953151) (lf 47830836371463) (lf 47830836371463)) (node (lf 11879686285) (lf 3244397) (lf 11879686285) (lf 11879686285)) (lf 117111747322053) (lf 1925349))) (node (node (node (lf 1006706695) (lf 68726792478765) (lf 1006706695) (lf 1006706695)) (node (lf 10805813397) (lf 3178773) (lf 10805813397) (lf 10805813397)) (lf 1482917) (lf 7449665551)) (node (node (lf 5033385995) (lf 13724936103172250566708) (lf 5033385995) (lf 5033385995)) (node (lf 1351717) (lf 3457327) (lf 1351717) (lf 1351717)) (lf 136902151184537) (lf 14430036119)) (node (node (lf 149534722342920) (lf 69827377979499) (lf 149534722342920) (lf 149534722342920)) (node (lf 101716705222823) (lf 3162451) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 1826911)) (node (node (lf 963857191877664902) (lf 9408965512754617893054) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11142328842320922066958) (lf 3342709) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 47833655336967) (lf 16443547813))) (node (node (node (lf 11208351879) (lf 7584211051) (lf 11208351879) (lf 11208351879)) (node (lf 10551816850382935736334) (lf 3522841) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 7986405399) (lf 16175079569)) (node (node (lf 95118293049483) (lf 69827109511223) (lf 95118293049483) (lf 95118293049483)) (node (lf 125906229469349) (lf 3391803) (lf 125906229469349) (lf 125906229469349)) (lf 1532059) (lf 66526963769417)) (node (node (lf 11879456905) (lf 138555311341754) (lf 11879456905) (lf 11879456905)) (node (lf 58826892337163) (lf 3359067) (lf 58826892337163) (lf 58826892337163)) (lf 9371806279240076607646) (lf 8523603999)) (node (node (lf 10330573028832560988168) (lf 141304224555201) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8781505959783715651726) (lf 3187075) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57730333745221) (lf 16040911047))) (node (node (node (lf 22541666164741) (lf 140203907735787) (lf 22541666164741) (lf 22541666164741)) (node (lf 122608365592719) (lf 3490079) (lf 122608365592719) (lf 122608365592719)) (lf 66524816023607) (lf 5704818709)) (node (node (lf 7527046286980976582794) (lf 140204310323415) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10846928735012546469894) (lf 3227973) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12953428125) (lf 136903762026697)) (node (node (lf 99516339658901) (lf 69827243729007) (lf 99516339658901) (lf 99516339658901)) (node (lf 837765199746654346) (lf 3260771) (lf 837765199746654346) (lf 837765199746654346)) (lf 17248559289) (lf 15101321437)) (node (node (lf 1269787) (lf 3260675) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 3408255) (lf 106114751766673) (lf 106114751766673)) (lf 1663051) (lf 66527500738601)))) (node (node (node (node (lf 9592613182896179576837) (lf 109412288176133265261412394) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 1286173) (lf 3260681) (lf 1286173) (lf 1286173)) (lf 1482805) (lf 13758980237)) (node (node (lf 110511187435657) (lf 140753663541424) (lf 110511187435657) (lf 110511187435657)) (node (lf 106113677893777) (lf 3244331) (lf 106113677893777) (lf 106113677893777)) (lf 136902151184567) (lf 6376054807)) (node (node (lf 81604190059559036492267526) (lf 113643491687329514818043960) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31338833158153) (lf 3375437) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956063) (lf 123709890928797)) (node (node (lf 10256777044239291973655) (lf 140204578889919) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 34637770743847) (lf 3375473) (lf 34637770743847) (lf 34637770743847)) (lf 117111478853765) (lf 7315726437))) (node (node (node (lf 1543626759) (lf 62129722662957) (lf 1543626759) (lf 1543626759)) (node (lf 121506572181645) (lf 3293461) (lf 121506572181645) (lf 121506572181645)) (lf 16443154597) (lf 1504262753647902734)) (node (node (lf 10403029131) (lf 139104933028053) (lf 10403029131) (lf 10403029131)) (node (lf 29139809902597) (lf 3195187) (lf 29139809902597) (lf 29139809902597)) (lf 9150449853405433594008) (lf 53332287348809)) (node (node (lf 149534722342920) (lf 68727732002875) (lf 149534722342920) (lf 149534722342920)) (node (lf 101716168319113) (lf 3293523) (lf 101716168319113) (lf 101716168319113)) (lf 106115691307167) (lf 6510338135)) (node (node (lf 13745439023113) (lf 141304359002305) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524477583) (lf 3252619) (lf 97318524477583) (lf 97318524477583)) (lf 12027736550504451858438) (lf 7449944167))) (node (node (node (lf 13356032135) (lf 62129856897071) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613777367054) (lf 3277083) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12416639127) (lf 131956429357200)) (node (node (lf 95117487743109) (lf 69826975162455) (lf 95117487743109) (lf 95117487743109)) (node (lf 1026919682362613892) (lf 3309887) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12550758555) (lf 103971162662587912732344344)) (node (node (lf 29139004497941) (lf 1711436586065756268) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994520702001000833034) (lf 3211615) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 175926223028280) (lf 140202833862815)) (node (node (lf 101715094462601) (lf 141303419248833) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 3277179) (lf 106114751783085) (lf 106114751783085)) (lf 12101532535098123534404) (lf 15503777959))) (node (node (node (lf 40133852274697) (lf 140203907735727) (lf 40133852274697) (lf 40133852274697)) (node (lf 8191210140627843104910) (lf 3227941) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35737953542185) (lf 14564368581)) (node (node (lf 17043571204107) (lf 1144050661371723990) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617059377319) (lf 3211591) (lf 100617059377319) (lf 100617059377319)) (lf 16980025517) (lf 123709622395033)) (node (node (lf 117110136316053) (lf 69827243663423) (lf 117110136316053) (lf 117110136316053)) (node (lf 59926403964965) (lf 3424613) (lf 59926403964965) (lf 59926403964965)) (lf 9445602264933327044768) (lf 15101321377)) (node (node (lf 32437539397643) (lf 3326211) (lf 32437539397643) (lf 32437539397643)) (node (lf 132504104607913) (lf 3539327) (lf 132504104607913) (lf 132504104607913)) (lf 58829979623499) (lf 62129453998121))))))
set_option maxRecDepth 524288 in
private def p697822 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19840d04e1d8ce61b0470b4e1b8e8e1dc270cc4c30839385e6c181709c2b2d8c709cbf5165538465eb89ea9c1f29c450b8e0d96c61dc2705cbf515c938262b0851b181930ee3a4851f18761dc2703c1ef19fe381623689309c071dd4700ccd1112537fe66887749bfb14344d94ba5941a2e9444b4dfb90c222526fcc36b181937de5eb8b70935b26b460e4c3b9876096a662c089198937c66f88c029beb218c4494df3824a003a691c08b1a4530a64d889b30faa30a26f8c6ef035207ba6f7c3bb112637b65598bf5173d37ae2388de98cfa1a1c4994de787d6100c1fe8c0d182e30244318de58ffa223a6f1cc7b093e338a6e5cdb111f6372a6f0cd051815377e26c84d3135d377663d89329bb704fc1dc8dd99a4a28aa322c64518212f4603f8db494ab2f445b68a5494c32d845304dd78ca230426eacae70ac1374e269841c9ba3147c2b04dcf8dba194c6084cb7885e134c65b4dcd8cae30026e5c75b136213646734dc9940a2f9c4b14dc797ea29c26e2ca171455370e5dd88e69b8311bc6dfcc0905fe30326dec76d16c62d9c50b8a0914e229446d34dbb90a619026dcc92d12da26ba6dbc9f3000d36d609f8db399da156a6d8c5370a7a10726d7c80d129936b64f98035000d36ae6a887729b53139c279841c94c728045314da78316097c22281d69b4b2efc59d4da38322075a6d0c87f19060f4a6cfc391068536765958bf51611366e641887f07b1366636c86549b2f1abc3f04d958106075a4d6c8ed08e2322c498892b0d5225ac4d68d2b90f634aa6b9cd73041a2cec5df8a5c97ab2f5c5ea4d5b9ab61dc26c9c87f113d2af655e84148cab19546084d918eea363e62389669b1b043409f4d8b947a3626626800694ef283c53b4d8783ae09242af4d8585fe30d4497834308ce23cc16983910f3621e41e941958a2e065412f4d838cce28dc5eb8b369b030b4c3dd4d7f83da117c0fa4d7d97ae2af26bdc87d10f21e6a52ccbd714b135e60518c089aef093c3b84b5f97b62d7a6baccf90ac135ce36186cf0ccd35c667685609adf15946b6ccef112d35ae24786db1ad31dd46b3cb6b141e359657685649ac725d43b14d47941e351a6b0c5611abf33b409f4d5d8ee211c46adcb6f1ab334fc2af4d578d721ac413e4d5592561aac4994d538eea354609f8d4f96d235365d38a309a9704fc6a4c56519db33b45184d4796d6351639b87709a872dbc6a0c5611a7f284c5774d3d80d60b9c0eb8d3b865e34e65298a99974e2a6269bc931183134d63fe8d119a221dd2699c9ed166e199a62fcb6b18be258a698c8451a5f224c696ccd10ee134ae43b879a9a5324a460c4d279266306268bca0f1a2d34965fa8ab29a4702540074d2195de1dc45098b6e9a3f083420a8d1d94ba2efc5604d1b96ca1dc268cca0f0e92345e5b587709a2b130c21d841c9a271dc4688ccd1112d343e5d38ba49a1b33a45b34d0b92ce34265f38a051a0f2b9c2b24d0589fa13ac20e4d0384fa09fc09281b8999b333467f4d018856259a67fc1ef03ea013c0dd49c19382306267ec48f0db633ee2af8cf995da283c5b5877499ef157c3b78cf595da33ce5b68b6a99e31584677cba519db2e9c5754ceb83ae2ba4674cbcd14a1339e3ad89b1136a20844ab4ce597560cbc54eca131539338e47a893099c3258c4c88cdf97ca33765fa8bf299b71ba40f74cd99742335e5f48be699ab225c669c76b19a32e945d38b68999f26c460e4ccd8cfa19aa623cc4717cd332e5b2876a999314ec0d3849d04fa07bc33e8cc78d5219aa662c093001d330e238848d196a07aa660c98f13221f1c4734cbf891a157265ec45b03dd32ee247855c99732b9c2ae4cb788b6107265ac09d181132ce4b089630f4e22e2658ca5917ae28da657c7ff112d32b6286851f180e04a41404cab98f624c2654c46108b626c2653c419083612ea652c2a703e5325e4778c970839328e45f88c1117a19ac20e8c750eb623b42a689b49907151c6414ca18eb631f264fcc230c1a03341ed4c9d8e3a19aa64dc75b193323b44d84c91917a324463a88ed135d325e2178932992b2f5c53d4c93935a31d445e8928992322fc3354c8f8a0213bc20e4c8d83d6300a645c8bd12553226440894f135d321e61a84a51812020c6014c7b8dce31ea642c9ad136a2544641c54d083932060ae8161189d31fe2c38583189f001c627866698fb23b435d4c7b8de619aa63cc1270246003a63bc35902220ee263ac88111061e6a639c8a3124531c61c38c6f94d62ab65d38aac98db259c4918c6b97ce2fa45e445418a823032634c76d18cf186c632cb6518c72fa45904c6194da317e5b68bee98bb1d1c3b64c5b906631665bc879298af0d3c1dc4c558f4e1ebc1c54c53800e27f44fd4c51869e0e02627cb3d189b2e744fb4c4b935a3072253c49b094e1072624c225188331043ba4c4797d22d92622c5110abd310e43c8c0c98832d9461fcbe914cd30f63b98c3b94e22fd45b14c3990fe307261bc93312622304479841c986b12bc251841c98671fec49146e58dca1bc43354295852a3002618c5130abd30be3e384570d4a199c59c8b3d13e227e45dd8b7711d221543c94c2d81a60da41cd4c2b84ba00fc0d04c2988da06a44804c2798120c0c6064347868e3022612c7fb0dae177a611c0c70c1930864228896983f248c48c844b11d1) (ReplayFast.packedGroup 6 0x303c4ec80630ca2195c0558c0107ea30d449888ef11e630743cd889f10f23cce6068f2f821e14746b04e279c4e09725e3cbc707ea0fec785c65101553b4e28d810b1b6902ae055800901512f1e60c8c031dde1a3c450866d00c610ec682850309d63c842218c1b09ee1e5c3ce87b70736303c1a6848f1e5e0024005801106f6194432b864b182230040548c1306260bfc6cf8f0b08be2f1c44f8e35138e1e2407e8c1d048607dc7698a171e653cd60d1866714863cc65ed8b389da71b7477d8a2316562d5c7698f311dae3bdc7958b3d13f227dc05d80069def3b5c3208ef710ce3b5277dc5b11df53cc63a885af0c8618f477d88670bfa39363c98e4d000d3b4e5a48b2b0dba16cc77d8ed31dae1d4446a81910d4d3b4e31e863f1e56219c7694efb91a61fa477d891c978f195c60086511822192c609839d069a1a044298899079221fc60e8bc70b6604247998a171656190c39b87571e621e2a799ca2b02713cbe32b8f2e9e630a2c6034f2f980230646018eef00c619443258c11014a02ac609800d006a013c028804d062610ec682850309d613dc79084431836303c3cb879d0f6e0d0c1cd8f0b069a0dec71a839d1b36214c5e38c1c9e5b24e44b04f2b8e961d443334bc7891e1b743478681114219b47948c07051609e414081f70e6e3c5478f8bc7142e2cac5ab8b8117222a442d788d50c7624745e48bcf140a28345f38b0f0bc23b463088ed09e5304343ab8f149e4f277c4e38c0f183a123c784c51d1e193c1e36e87f50bcd232e3db843f13b2274c4654eef9e0e00840718eef1e113c9621f82de9ddf3bbc01080d7001e01441cc8f2387ea0d0a790c43b0a06232a777c0e300c63bba548ce6f0c5617e476b866711a61fa43e98b4105ee28065008a909cdf3bdc7818e650ccd2f1e36e8a4d178e2f940eb8923123a1fa446a897b12be068c41a8e6f14953c7e78c8f1d97e6285c572855e9e3710540d18abf17b6290a78cc991132624dc49c8f1791aa234c76a4f15827228ac50b8b2b1e27190c32085b11e2316bc76b4f0f86ce0f42786cdb302813c2e22d8d049e1319440554f0781ae038c347868100c60a747728eef89ee3bbc6074f058a360972781c63b0b621e4c49b8835103d3c062fc8ef70c2a2d5c5fa8b1e9dff17e463f4efd8b5e1b144918efb8bca39845e74ef98c82371609d8dc516553bde49c87189deb2efc54f4ef387c6305a778c2fd082a2a245ed8abe9ddf3004776c4711dd735240a04ee9941a3b9e57585649dcb07bc0fa804f1dc700840074ee188e212342478edf9812300c0fa8edd811a025c0074edb92ea301c32b8c010ece1d5c086878b13be27646078c190a3e04f45158a31142e28345388aeb04be158c0c38471091e3b660f78c029daf17e42fd8ed58cce3b4e3c98e659cca2cf2494c9d912513b462c086911142259a767c2970afd26ce3af89b29d9b21944484ecb93663072764cd8d0a3e36ca6f5c66b1bd636d2763c7d10f8a1792762c84d07153b0e172852907753b061a7852307713afe1a883b89d7b1394278841c9d7713d4274841d094e3aaa75ccb770f253ade29d849f0afd3ad65ba87929d6716bc3214eb189521072757c535042609f2756c5f90bfa31fa755c53b0afd3aa637a866a9d4f01340984ea583de008c0bc817f014e00340268ea38436107429d82789d43224c44b896712c61efc40987a11bed3a7e393866a9d3b1d2428f825c9d37023c04c800e9d3327f451f4e97810204fa6c9c10f181a0f8c6c94ac7958e199c5008b409cef39dc5184e9595861052748c59502e63a4457c4d7d87ea35f2749c3e91b2528ee5df8a3a9cb30fd41b4887910fa3962748c9f914793a3e3ba8b69141a28c4746c10f027d3a2e57585609d1304242d9813f0bc23a1e71b8a2e9d0b10ec34849b5936a3072741cc4d08293a062818c1a9cff0a147294e7d90a6218471a8551183938f61f38e3c9cf721947014df3824237ca73cc2ff1c6a151420e4e77941a39d65b4877494f3284c53c4e739c160eea4ffc007140227fa738c5e10bca1e8c2ca4e6f8f2628045bd4e6d8a3635d2735c9f115fd389619a82cf1c4939a62a5841c9ccf10543c98ac31ccb2e745bb4e6396c61db2719c401185a21e443e8e329c17382c5594e61941a2c3a5cdc9f91735397e3f887e51bef22e43c98df7175939761438e52989b001c6268ac29cb70f5c6064e598f360b4c1cd4e5788da06e272ac8b912cd394e10882429ca3219444a4e4f813a0f9c71f49af935e3072726c9fb16c22de2725c6fb117e1a426efcddf183939267098ae49c8f1bec45f89329873147c28d8c389c8b29d4721cba7166139065598a1715ca158271fc28d1c7b04a40ac464f8c9e304a71dc9611b5e259a71ccb671c6f2f3458641eb89ae0a641088cc503ea07ac0d281a9034e003c335841d0cfe10dc0194c998a1a146c28e8c99180d38d61ee83d907ae0bfc1b3841c9c23001c7088af29c670b4c3cd4731843e1cc2718c109027d38be2878513187330e460648ed91da3072716c745132538862f385e50cee16cc6c54d7d90fa21e43cd82d31c420d0a24cc499082a35f45674e2b827e38a66a787709b17362c0b84e279b8e28aa64ccc1d0ec23262712c41d0a960f42711c41514022b1a710c3c50735387e12d825d007e001c4f589ef13da27c451b8a4302e2)) (q (ReplayFast.packedGroup 6 0x14b43ab8f050c8607f40fd83b90b5e199c1b18ef516753d86031810f027228bc5048b0d1456285c5f98c1d10a619b43cd87d51ebe300c0f48291055224c46038c0f183214b479487570fea16147648993121e179a7afc10f027228bc5048b0d183a214c3368f5d181e0a5c6038f290b0a3c1c60c84b512613d767978c1c9eb7123c7864f59801a029213bc65104ee195c0554f5599ba3c627a9c667167a2e740c489f7000d3d363218d9d0bc93cfe2d885af1c163b5c5968f3d98c61862793c1fd03f231fa788c5851e0e186c751cc631615382e3208f110c85325664a8bb89c133c2c59bc57f09e236c213bce0b0dea195c60080a90c96304c3c58737037a304460487690cda018c7048c070ebe307413b8c0f028228ac5178a1714122cac5868ea307c6303408788730c86190478a85af0bf216143fc86670bce2cdc4f68b4f0dc212347844ea39802018c6078141146228345758ea31e7a3cfc0ed84d71e4d3cfe10e8ee503de0694053802509aa0e6a79ecc0100c605045188a0d15d6087410d8f27034e06940ed841d014e009c7424f27981207bc34780231266029c60c804d091a09e4752c50d0ac53a8e60784a988e2159213bc21d0dea0fe4793827704ea14d475184a91d493c9e7678f0b893a3af2704cc010cd21cdc608866d00c609140868767027228c45068aeb1dfa382460783f9113d3bf64298d2b0f3a3c5277bc4711b69382e03186571802382c32880ab05220aa46038c0f021a04fc5188a0d15d6382644f83e31c113ba628d85609db701340974e6f891a1592734c5af0d361792705c6571c16303c1548f0a9c17195c7058c0705223c2a410c97309da20844ac4e0b9802018c0868c391ac138162468db4978f230c4994b3187b230324f5c9eb000d1dee70583b8872f35c40a0421d8016003405340a9843a08cc1cb80a90cae300410e8bc70ef63814010800f009e018c598828b04f2143411e84f70d22303c37a8c031e9a3c32682cc0d197b15147344b31843a301c11e80a90cae30040868397043a2f1c3bd8e050042003c02880630d221bd479e8c0307ea3d3409c8a31141a2bac1ca84f7181e3b4c2af8c0d18720f521cbc65118221dec10e80ef1826008432b8c010cda018c33f85a70f3a0e5c44f88531662301c08682390f161cdc78a4b318ef6087407780210ca2169c054867f072e227c3cb87951c0a003c027828b0f161d7c444823304f2152c6824a91894a12c420e477b8ca202a432b8c01043a08f41198239138e30744ef8c0f1c0a0084007804f178e018c54886910dea1dec601827b1e823b246034a918152195c600821d072e0e641ca8d0513b230647028021001e01440318a9118123b741a18c0308b60f447938c0c95230874010867f047a08cc11c8d05138e3074702800f009e02a432b8669062602ac0f7845b04f23b6a43cc13b0a07284c51a426f8a96303210ec26f138e30744e98c1b13be303c44e877d11321e243c286510152195c6008e0500c6341410e8c0301563d0443c8f09181a0bfc6cf83d4843b05e410e81a7197a0a02137c64b1826194460880a91c0a2f1c33680630a06306c5488c030dea0a740bc8efd1dba1a443c5821d03ee09b46048581004e1cdc137875f1a0a13dc0f785a7183a11746078471094a1e7460c8f3f100230341f183d907a2214c1a68e6e95232a4427b8c0e95232f1c7a6850318363d4c43cc0631c0a02a432881bd0cae02ac19d833f1eaa0e741fa83130c96304c6088bc70cda341427e84430946116c22f8d9b183238d41e88c1d10a621e443e834d0f361e743dd85810d1a009c007803515221d5c28f8f1e95231b74603828b0502090c39b81f71522075c5988ee91dee16bc50b8f57961217827aac65718023d446064f53978e02a432b8651037a02ac6008f4d07ea018c6828f51181a0bfc6cf8d7d07a93d460878d4a9e9f36cc6c64f4d89ee303c7a1848f18f630627a5c09b0122003a2e1c0530b853d2620b841b08b638d41bd4f4787aa3032774c24505163cd412181f71e012cc67748b0f16622e542f085af0c56068c7818a4317b62dca548ca4d14a6285c5068b2b16ae2e045c88ef7161e2a442d785e09e8b35f46064f4388e2123c6934f4193be2764607848f18310f6e1ed8c0c9e7715946074e6f9e863d0450b8b2b16ae2e4479d8ae914122c342f385e30d8a18ac7374f4383ee19b477b8a171e832b9479d4ef796562d5c32185b10b5e3bda79fc51d10e63c7c3ce864b0b4d3cf637286f5015502a67028bc7009a003c01380230d221b9437a8657009a003c010802501520fd43c281311e6f0e6c1e4889e843b090c275821c9e43228c4b34efd853a05e41214e059a0a195c70286511ddf003400580a50942029a702c64b0cae1944006800b178e029405386f5053a05e40f783f50d2211a42d382d306852f1e340868f1dde2f1c14e82431a0a194432b864b18263bf425289d91c0a07ba77ecc1109ee303c2818c1b09d6341414e868f0d022284336806318323c843cb879d0f6e255c79b821d1dc2069c0f7846108b6128460488011dfa26c460e8f3b15ce2ba45028a0917ce2f2c796891b0cce234c59e89f916ee1e4c49b883512bd26c63af89c713613cee77085649e73219c43687929e6f002c00680c9014e0fd41cd4eb993f23ae25e3c681178e230c68284eb09ee) (ReplayFast.packedGroup 6 0x2f2c1ecc96112ee24721eac8730a3a157c5748a09161a3bd41ea8847106a152c78f43d58abe2b9c5028be712c6259c4518f1f0ea2028a1b5cdcd1af609dc4ec8c19013a300c3288c110dba19a42e18f410152301432583f513be303c03181351ec234740528051009a0f641ea8b1106ce0dac167841d0f36119c3f04d1d81521944325809d026a3d8413b8a71004a008c1fa89d313be0e6c26a85090f0a3a12588c3f50a1a157c5738ae915d628145048a0d14ce2944518822703ae04e41238c07197a0e6c1e0842f1b3d2ace0058f5894e309dc04e8c031e82192c18980a9180a274c60d89df181e271c60e89d918320df43368063004e19442c08c131822169c3ce8789161a28244f6cae90ac91e2636e8ef50bc216cc2d78ed701461e2441a879316e22ddc5bc89ed13f227f453d8b3d13f63cac3338a7112c2229c16486151e022c8c1008a09000e281c0ae801e94e32fb45068b250c291e26309896306072c945d38bec814724dc49c8ed4813b02a4602827713a6306c3258c1307ea277c60789c7183a276460c837d00c61bd40518edd013a025c60880ad18023cbc60683690f122264181813901fa042408683d507ae301c2868e79083e05fc21d86910b02169c3ce8a710c2a2c845928a05141a2b9c5858bed0abe11dc4f989611e5a24ec4658a6b044d29c633686310c5e3c647778bfd13ea20865078b1086070da46098c11015a1bd460289d318360fd44ef8c0f138e30744ec8c190cd228b45178a31140a28245068a6716422f9c5868aeb044e08ac0ad882107360c0c05e8417083e10bc21d83d719fe1a4428682450b02157c30a84770bf2232c49d896113e7244c48a85e69197105468e820e9043232c16985a70d210c0e1b4839b017a142426983d685f304743ab864084ef192c13b42ad93e23af213bcc13055a31ec60c867f0d021af413b865118220c0c6918c010f0e0be44108d811a550be603182f910430fd444f454b8f26399479542f987ea208460d82f9181a36046bd42f990a63074189866d021e3d7409c8c0f145e3af450489f1161a301c77a8f29108e0be2181c2ad0dea1944005800d0cae0292156c2770ca230441fa866d0cd2018c32b864b1802304c156878b0e6e0c0c6038767021a3bf444f4303815209dc32b82ad0f16192c328875f0a960c0a498c51d13210c0e53883f51d7a303c60e82450e6e304c6028c0118220df4336866900c62acc139804f03723b740ef81db015a3cbc606836907a20f5c18188531af6240c498879d18323c540848eab083a13fc21d8c1b0d22160477789f516122c2c50b8a0517e6299c4f94eef8cda2c7c5928a17141a2fcc53589f39e32144c4f94eab86fa19b426184ed183627cc5328a6714d629b450b8a05141a283c5958b0b164a2fbc4fa85811da21a4431d85af11423cb463f49f58c2a18ac2f185e10fd21b1476b49f38cda08ac1138eab142e2c24777820f14ba27d44f98b3b000e199c2c385af0d8a1782777cbe5163e17e47968615114216043484eab96562e445f98eef1e32146420a8169000e27cc4fd89f513fa297454f8b791d553bbe5608ac313ea27e452e8a9f16ee3aae107835f0bf23c0a559cebd181e307460080631e660fd4559841d06ce135c13c804d0256003c0128021073529c675e8c0f04ea29c46068cbd15670b3c1fa8439085e07bc7af889e94e315641ce84d30aa5152e156878b0ebe307413b865718021cdc3258c130ca23044189866d00c6110c538850d0a963034087887302723c5477c8a2b0f1a17e450b8ab316560eec32185b30b5e0bec6fec6671e622a22538c27707ea0ab44f88c0f08361e2c3af80a90cae3004325865100c629c419f84a108be3bbc7b0821b1eba09e479b8c0c94e309dc1fa82ad13e2303c20d84170f161d7c05486571802192c32880630a1229c47b0889f1eba3d12538c2ad0f161d7c13b83f5034e07bc3478821113d27c624d8eaa875b14ec75e42f9821a04e45158a2d142e281450a8a711642186430d85fd0bf616142c387931dae2dcc5bc87530b5e27c44fe8f15151227ec00381970096097c22683ad05f10ab613b83f5055a227a47fcdfd18390ab63bf864b182602a432b8c0104ee194460883f50cda018c42988ff0f3a0b4c1568c0d1d2630747948c0705223d7c7b08f37073639641e38367085e086c20e845f05053d860108f5901e53d7e1fa8d7d0686008402880a4855b09dc47f82d30f2e1e54429864b182602a432b8c010ca230441fa8063073a043c444813912ea28ac50b8ab3055a07a414882a90686301c60782e30a360eea156cc051802043c09c8a2f14122c345288a2d140a2c845338a2b142e2cac511866d0f3a3c543b48c031ebe303c15682451ec218fc38687590d8e1a7c0eb8f43091e230e4618c189ec316bc3ac8b5f8e22089a3acc6670eb22d7c59c4f5f8f3a19b414b8c070ea61d343338b3d13f22ddc5e38c190dba3bd476b87930c7e16cc7af8617106a13e460d4f5f9e4e31fc1ae80ba9deb16c43f485e4978f12d45e348ff90a6192c60980a9180a195c60082770ca230441be866d0cd2018c6958c1d1af630340878139145628b450b8a0514e22acc5958b211ec21e644048ef518063d747af8c0f11fe0a5c25a8933117e301c60d8f291ecb211c7b1c5850c353bd60878edd05220aa40568c07181e))) (q (q (ReplayFast.packedGroup 6 0x27921f6cc0d181e0fb460b43e587ca303a1f5cc0f18020fac6064297981e301c14b8c14938b306460e89c5181d27766078c1913ba30521ffcc0f182e0ffc6044403982e30042018c0e8557300460a82ab181d1d8e3b1828081c730040718c0a926726e446089329eb31b6c24787751eab24847a9cb671e8b2f345e5472d9086211460d872d18253cee3a487729e7313bc6478c3511de24b213ec27d03e60a040618e9a9e6f050409e807d021e0f9660483e518193cce37a86e90cd53cc6040807d18221bfe37f8c029d53254427a896f083a1e2c47d8ea89e5701fc0a04f23884e05c2790c6fd0e02304403f8c029b7313a427a841d11de36e2787c10d02793c2e0878ec09b8b37143214f038956127c20e42ff834e0bfc250846e9e0312b40bb81f49dfb22944518f16941f28cc1978a0f1535299e5338be9149d3bee17482e71c992aee4478be717563b0c509ca1315753bbe0b0822a9dc7147c758c10d0eae097a753c15b03db07b46014e79912a37a609e8ddd9752361e5b68a32999b2de448d891909121b545634be7911e2e84502ca0517ce32f64b18967127624e45bcc8a5114e2b1a59ec0bd1dc52c3638d866a84f3285c02d8278958f2b1c20a4a518db61dca50bc27904fe1acc0dc4a0d86ce14cc1e94a0985fe105c71a83d313fb0134062800e93f7018c1a449f986920d0c01282e093eb01f436d8daa8f070e1c1c5834f06a60ae415e8e668caf38a40a04651893a3ac21f1c50d0a3607be13c8c06828713ac2768732813b07bc3288657028602ac604809d0e3e301460087830f021ddc03183f907c6303c606810f028228b45188a05141a299c57582271cde07dc60c8de908e2077c6da850d0a3629c213dc02101e507be3288657028602ac604809d18021e0c3c0806304f607bc6078eeb091a0f5e6f48c1884f711c47758f0b181d07be33e868903de19a42bf83ad08ca33320a1c09d0f021a1c13d83d7028630621ebc4b91bb9050e13d809d0e3e30143c1865718021e041fa871b0eee19a464e86890cfa018c48283d7181a043c09c8a2d146228145068a6715d6089c0fb89fb03de27e420c84f1059e27d46078f2f0ac230742868c2904fe255c4148143073527e633e86890cd23274600871f021e04e45188a0d15d627ec0f7890513f2069c156841d181e134c26c8f2f185230724fdc47109663cea1ebc27b1dba027438f87830cae30043c083f50e361ddc3348c9d0d1219f4336806306d20f5c603810d027228c45068aeb13ea27e423884b30676303c6d08c1d0a3e157a4fcc6890cfa19a40f78ccd08ca106c2bf850893eb105c2568cfe87af3b741b480ad037a301432b8c0107ea19446088c131836018c156812b181e0f2c284841f095a27d413f83d7017e35f24faca51048a14342a88c1d0abe11dc5048a6514ce29ac5368a17140a28345078bf3145a2c2c5928bef027209dc08489f50b0e001c4fb89fb13f227f459e8b791e563ce478c4a098456089c65e8139145a28bc5028a0917ce2c346c3891313e637ae48a85871c4132f60848d8b0b0e32f45028b0b13e6361c5f68a0d164a186c42389f49b0f3cb44b0893b119532f65908be704ee27d430a8b090c5e18c47aa4a5195ce2ba45758a05141228345338b2117ce2c34518822b04ee04e408489f50b0e362a1e5c12b042e151413f427b813a1e0c32b8c010f020fd43bb86690cfa1a1c0318c0314a20ab46078f431ea2303413d841b0a8a135c13f827d009a06e213dccbd00c602743c083f50f0629441568c0f0cae300438f8669193a300c33e86871e863d44606865115661ddc10d8509082e0b3c7918051037209f41e5827a997b018c04e878107ea1e0c52882ad181e195c600871f180619f43438f430e3637ac7a88c0d0ca23d845598777067e361c10d842f097e32f422f827c9bd7027438f8c050cd21e041fa878314a20ab460786510cae1c6c7b08ab318021ddc34380631bba30d419f8d87181a043c09c8deb145a14345028a67044e07dc753827e9b0f0d9c1cd4a51813a1c7c32886571566300c6028c010f020fd460886690cfa1a1c0318c071db6043409c8a2d145e28c45028a09141a299c5288aeb1cf2303c7a182271b0e30646ee8c3506763bbc6f54d9b981a366c60e4eef8a1a146c755cf0f1819361e36e8d869cf302743c1865718021e041fa80630e36304c0868139145a28145f38a2b142e2fcc3348c9d18361a1c3368e85183a1d5c73c857f1bba3af428685391832303443982771e313a1659b8e7989ca129a1d6c3ad0afd295e5098a569ccb127c75e4d8193b224ca6bcc1fb03f23a0a68ec18d1ea52ee65eb8bb8978f2cf43334b778146258a588c27b180d29c613e8c06930f2f1c60c47898a36042c6b0454b9af2300a1eac18d0d92075a13bc8471e41027613b89df181e276460c809d181212340318eeb1b99050e01080bd028603ca1b5c503028102a60fe8226813b29c413b809d18063d040548c0513a6306c3258c130626277c60789c7183a276460c837d0cda018c3288c110dba0f54606836b0f3a0b4c3dd88a11df6152c4b38be517ce285c5028b2b15ce2c2c5e4855f0f12247449188d5130e26142e68ed70c75152e36e88350f262ddc4fc8ac3167a3cac2a585130a3210540af81d9149e170e5028a670455152e2af8f1f15ce2ba45028a0917ce) (ReplayFast.packedGroup 6 0x26ee60b8c1d1376306a4eacc171836275460749c9982e30744e48c0e938f305c60e89c71829274e60b8c1513a6306a4ebcc0f1836275c60a457d8afa303a4efcc0f182a277c60b49cb981e30544e58c1c911724144ad888b0ab21da44f442e186fa0b8207dc37d043e04d430780fa81e7087c307813501e5240e6068c79180110361be8313026a222c2ac840c81ef087c1be860f026a03da159c21f0ed2091409a855905650abe10f8769037a091409a82ae856b087c3b48135037a156415a4885911625d4442488792ea240a2e2c5c90b890e761ce888b110d31d660e8c751819233e4ad88ce85bb0c4c1be82dc8b4f183c2e485a687a70f4c6064c979832325c60e495792b6255a444c39d12ea22224acc97512b126de4db8c1c9937306460e8c9b1829086e10f821a8a13256c10f85590a110866122821f04310ac63b4821f037a156412282b0990b306c60e8c851819324e60c8c1d181a324c60d4c89981a306c6448c1c8487090c602437386e630321bcc37d06f137e66fc8c0a87930f2460643c7878e30321b7c36f18150da6605836918190dc61b88c0c86eb0dd4606436d86da302a1bbc39d06fa0dda1bdc39d06f525ce4b98c1a879f0f3c60643cd879a30321e1c3c318190f161e28c0c87830f0460643338666302219ac33518110cee19d8c08860330341808c08861f0c4c18743bf877e3032184c30918110c461ce831086170c2c6064307860e3022182c30518110c361ce831306190ce619c8c08866f0cdc6044557873a09144ba85569203241448041bb848a06ea0dcc1bd037106060de821f0301142e10f895b06fa142a641cc1d1906303225dc1bd0ab20c4c25d48cd92b6241446644bf920a06f42ac84be8983241418981bd098112f648283130ab212f2276cc1b09da302a272cc0b09ca303a1b3cc0d06ce302a274cc1b09d2303a29ecc0f0a7a30722b6c56d181d159e2b38c0e8a8f30742a38c0c8aab15644ba82450aa914de6078537183914ce6068533181d14e66078539181909d613a8c0684cb0994603427184e2301a2b8c571181d15be2b78c0e8ad315a46074553873a15644ba85528aa330746038551181909be1378c068a9330742a48c068a8b301c2a28c0c8a87303c6038543183915066078541183914fe6078c070a7e303229dcc0f0a76301a29acc0f0a6a301a650cc19183a328460a45a38b46304a2cccc130b3230422f4c5e91821165e6098597182118863108c128b3f167c608459b9826166c608459d8b3a30422d0c5a11821169630785c90b4917c62f88c1093c3256c482876912ea222c4f0434b86963022496c92d183107d60fa8c0283e307c460141f383e6300a652cc03182a3294600457f8afe303a497c92f183124ae4958c188beb17d46084c37983230dc60d465d9116172430781350cb919663b4860f1116172432c465f8ed204d444585c90cbd196e3b481350c1e172432d439b8736302a048cc1101223022050cc1118020284604415182a230020a4c14918010cfe19f8c088133304404c8c0283c30784601409f9822300404f8c02812730040498c028137304404d8c08812f302404b8c02829f053c600454b8a96304204acc09012a3002045cc01011630220abc157180102ae18981bd026a172405540a5826a06f42e480a488130e74445813506260df42044407862615641ce837d1116101a16fc31305bd187e30f8c12993f327c606460b8c1e182a30ec61d1825029e09a85c90626029a0dbc1bd048a06da07cc37d043e183c07c40f1843e0df409a80f081eb0df4307813501e904be09a8245025d04c61ce8135026105660ac8c0084ff09fc60342838506301a140c281180d16ae30785aa830b087c0c24183837a060a2d4c5c90b511bae60886eb18311b9e60a86e7183106ce0d98c06836b06d460341a9980e06a4601438f871e302a27bcc0f181613dc60244fd980a13f46054e81980a3a0460544f99836303c27c8c0a871b0e3460540e9981603a460240e381c63012073cc131802039c6054395872a302a1f9cc0b18120fcc60043dd981a302c1ee8c0887f3302c60783f9182d0fde6078c0107ee302a1efcc0b181e0f7c60640ed981603b460940df9802037c60543e1981630041f08c0c8ecf25d4122876682670e74122813288170e744458559026a0df42054405873a1564189813506fa1012075cc1301d6301206dcc1301b6302a06acc1301aa3002070cc1301c23002324cc1118021924609464d982630543268c008c8f305c60886471825192e6098c170c963052327cc170c9e300263dcc1918f63052311c62318251c7660a871d18351cae60d872b18091c966028c1b0e4a305264ecc1b193a3052394cc130e523012393cc130e4e306a38dcc130e3630523c0c78118291c866098c150e42306a397c21f0c1e1da439747318ed2256c398423b84763012391cc13180a1c8c60a473392b6087c3b4860f0e6525c64b88c1a8eb730743ad8c148ec330743b08c068eef1ddc60a47798ef230523bfc77f18291d963b482450ec9358e3b48d6284cf099c603427384e6301a3afcc15183a1d7c603475d980e1d7460a4c2d981a30046168c0a913f227c60b473592b6087c30787348a0f15644ad837d0a0d279e4ad87690ab2222c4ba89e693c7256c482855912ea222c4f149e592b625d42ac8769120a)) (q (ReplayFast.packedGroup 6 0x3032703cc19048a381c6014df1983237c46034df3981230346058e25180d379e6078de7180137866098e9f1835375e6008df3180d26b660b8c1b135a306267fcc03048a33fa664cc07180633246074d9f9816367c6044d85982e30646048c0b1b0a30326d8cc0f1b6230726d4cc051b52303a673cc1d12b6339c60a4d579aae301a6e7cc011b9e30526bfcd7f1805338e6718c189b33305c6cc8c00995730646558c149aab37846024d039aaa306266dcc0319b63052654cc01037a340c6034ca7995230722acc313037a15646534cad981a32b46004da1982e30346d08c1c9b37366c60b4cc39806330c6004883983a220c606487b982e21ec60e487d982e21f46064881981a220460e4c439886305a43bcc1d10ee305a4aac9551839254e4a98c1a9343268460e494f9836253c60e423184623012120c2411809266e4cd8c1c91e323c460c48f791ee30724cec99d183926964d28c1c934f269c60e499f933e307247cc8f9183923ce4798c1891d730744758c18842730141098c069193232460d4925924a3062462c8c5183122f660c88bd183525b64b68c1a92d725ac60d426984d2301a136c26d180d09ae1358c0687a30f4460648fb91f6307247ac8f5183123be60c88ef183906c60d88c068a0330142808c1a918330644608c1a918f231c60c44f3981e13cc6024c87990e30620bec17d180505d66018175180905e66018179180905de6028177180505fe0bf8c0282f705ec60141af835e300a0d2cc03034a301a0edc1db1805069e60181a7180d128660484a1180517062e08c1091db23b460c4c91983a306c60c8c911819328e60c8c1d181a30546518c1a935726ac60e49a3934630724d4c9a91839254660e89511835153e60e854f180d153660e854d1819249e4938c18893b303c24e8c028967300c60784b31811128e60c84a31811129660c84a5180512be60c84af181112b660184ad181112c660c84b1180512e660c8c090972300a0efc1df180512ae60c84ab181d127e60c849f181d07760ee8c0283c7078c60144b79832300c25b8c0e89ff306c27f8c0a89e3302c2788c0e89eb306c27a8c0e991f30146478c1a89f7306c60284fb181d25be4b78c1a846b08d460245738ae6303a275cc0509d6302a277cc1b09de3012273cc0509ce303a2bac575181d1c0e6088c190e06300a16dc2db18150b4e60582d318110b6616c8c0885af0b5c60443918722302a19ec33d1811322e60d8c8b18310d0e1a18c08868b0d14604434186823022167cc09059e302a168cc0b05a230221a4c34918110b5616a8c088937303c24d8c08894f30242538c0e986b306461a8c08996b300c65a8c00896b306460484b5181d18963128c12835706ac60141ad835a300a047cc11011e300a046cc03011a3022044cc030112300210ac2151809085e10b8c06842330141088c06824730340918c00824f30340938c00824330040908c06825730340958c06825b30340968c06824b30040928c0684c7098c6034129980e30340948c008e3f305438f8c04917f306445f8c1a8df3304437c8c028df7306437d8c028deb300c37a8c148a0b087c2ac837d0a0921fe60e8c0d10fe305a0a6c14d1801051e0a38c0087cf303460483e718010fee6058c0107f6305a1f8cc0b181e0fc46044dcd98163bcc60643e9981a305c1f48c088803305c604840118010fbe6068c1707de30021fecc0f18020ff460443f59816305c1fa8c088af715ec60745798af2303a63ecc1918fa30723c5c78b1829079e0f38c028dff304437f8c148bd717ac60845ef8bde3042376cc030dda3042377cc030dde3062374cc150dd2300a372cc110dca30522f9c5f318211c0660c8c150e02300a37bcc190dee3042379cc150de63062378cc150de2304237ecc11182a1bf460c47078ed206f42e487068e171da42e48905037a1c2a384c1bd0ed2241438447058ed21724482870481df301460980ef181503966028c1301ca30020a2c14518010e4e1c98c0a847b08f460243998732302a119c2331809035e60580d71809034e60580d3180108fe11f8c04845f08bc60240dd980a037460040d1980a034460040d998260364602489b9136305a2f6c5ed1821191660986451829194e60a8c110ca6300263ccc151bae305a4f4cc171b9a305232acc170caa300244ec89d182d0a266078c0705123012149cc0718020a4c607428f981e301c1478c028523301c601829118290a366038c01051a300a145cc07180a0a2c60a4287980a301c1438c00850b3014603828518050a8e6028c0f0546305214dcc0518060a6c607429f980a300414f8c0e854b300460182a5181d0aa66018c0f0552305214acc15052a301a3c3c787182907960f28c02845b08b460241e983d2300a11cc239180908de11b8c04853b3014601829d18290a666028c0305323002153cc1518060a9c60042a1982a30141508c008297052c600415382a630020aac1551801265e4cb8c1c8ad715ac607477d8efa30523c2c7851829226644c8c1692d325a460d45778aee303a4ccc999183926564ca8c1c9383305c4e08c1c9387306460a89c31839273e60c8c1b139e30524decc1d182a26f460d49db9832305c4ed8c0e93b3305c60c89d91829273660b8c19139a306a4dccc1d183226e460d49d19832306c4e88c0e937f303c60e89bf1835) (ReplayFast.packedGroup 6 0x5046ee88949f6312ac46089d11a4d3ebe5b08a829f571f9c7d54fad891635a27d5c2ed065d3ea642387ad12cd3e9e36d87751f4b2dbc577caf115de39ba4bcc91d12f225827d1c47106953e8661a834a9f3f24e44b14dad977e36b27cec6bd0ee93e6e04187ff0662225454b8bcd17453e665b28f9797d22aa27cac3511df53e4e0d48a709f131c046934c11835209f2132cc11113209927b7c2d71ecd39d6075800e95871d144fbc77307af0dac5b7426587ae30444e689d313763e247c9806304ca107c73a8ba7146204f401b8437069611c425680710e8a040c3b9800716de27dc5788b9d15de2b0c7b7856284cb3cc420b86bd0db612b41a5843d05ae0b540f881f50f36016c7bc8311001e099413183751cb53e4e60883d713a626ec7c8c1411f1f28c45d3874516d21dc27c6c0c1001d3e267c48f7c9f17018c7ad854a9f1330444dd83d713a63e1e7c38a35821e2bc451a813c9f0f2dbc7c2c7450ee13e0e28e85609eff0b3c1a14f5f94262ffa608c417083230444608c351a0624ac7af88870faa227a519ca3307162db45574f778dae1b6c2a54c1198223d7e7af8437085e105c7bb8e7c9ebf3d7c4ba45a5804e1692608cc110a3a3dfa7c0c10f02793dfe1eb8437085e0d2c03183969823304420c842f086e10ec63c864b113e0d2c6bd8c430f76009c2d2871d18313df661389749ef304347bc8f7b9a9a04f27bccaeb1ba13dde4ba8f7586963dce02883108e571cac3354f6f8a26146420a4c118e8a3dbc6088a31174e2da4528854b1ee312b47b04c1187ae227c09e8141021e018c2178c109edf1d1436b877316de2bc41eb8aef146a107c2b085130a32313609e8141082a04240818075189925d621789749edb10d421f83429ed7359c3b94f698a1a147428f812916613d9e217834a9b33034406e800e926321cc49843d787ae36642388f61886e0d2a7afc7d9113d36664f4865507ae36647aec6d71ad13d2e5788aef0ac93d262568f4182ee3232799ca130775366620b84191182273461a892b1e620d2c68187dd05ae221c2aacd2b113d0f5e4f48cb51b3215541eb8f25891e35a21ebc9e9196a10646cc814902aa022c32a84171182273461a8d271256340c38388d11cae0f5c792874718ba2d8c5fa8bf31e661f7447587d51662147479bc87313253cce443889f133625ca792c9cd05021d8c4d2889e8aab27a465a84191b3205240aa808b0caa105c2868f331e6e230461a8d271256340c3838e5707ae3ce42a988870aaa309c43e8f249e73267c4b94555882e10642aa8d6316213cde2478cfa9e6727344e9848f0dae33ea798c34508620d22792cd23029203247a34433886610f41a14f218c5a184a781c73713693c062e4834a96eb1e4c5cb8bbf16e93bce4698992970b2e9c5c287d29813186c2c18c089dcb20c444688150c312fe65358b25974e2c925e5cbcb179a2fe276ecc2706021e6c007802d0f753b6e06f8d23001e3b3e18083449d7b234c4c54ebb8252396a75bc0ad001d3abe28985190a3e3c6a55fcbdb157e1052755c301001d307667987729837089c0fb81ee983325644b94c119af60b5c1a54c098c3618642c28ed6980f123c5288f53124530164dd8e7c92eb10dc1a147698faa221a375c6eb0dee19aa0c1c4410d1e060a3b1c9750ed21d8c60349339832306c4998c1c8e5b1cb46024c039832306c6028c1d1e72302213ecc11180609f46034c0f9e6e303a60acc031e663052754cf3118293a7e6078c15183a306c7548c029ccb30647908c149b73306c60e8c191b72303a606cc191e06303a17fcc031812303417f8c06982f30146018f0118110c4e1898f249817303c6058e651831027660b8c0b013a30526c0cc171e8230526bdcc171af63032548cc03152230624c3cc09130e303a559cc171832360460a460f9832301c75b8c0e8b9330447a58c0884f7303c6048c1b1d76301a10fcc05181e3abc6034135843e04d4307827a837b06f409a85c9156534ae60e8d2b182d24a660a8c171252306274dcee5180526c660e8c15182e26c46034a17837a285c6034279837a09e46034d059a0a301a506cc0d181e28346054e939d56302a504cc09181a28246054e85981e3af460549fb93f6302273fcc0f183a30247428c0a855b302c6078c07055a302259bcc0b181e2cdc60e4e0998163d2460449b3980e30544d98c1c879730341e58c06875b302c60783ad180d27c66078c0713e230224fccc111d36300a1bec37d13f230226f1cc0f182a3b3c6034651980619446074c1398063b746044c019816303c60e8e0918052c366098b0d1829050e3b4860f0286302a10ec3130b9204d410e4245826a091476d41eb9806301c60081eb1809372e60c8c151bc6303a4adcc1d12b6303c6e58c149cb3302c6068c171cb23022719cc011812305c6058e33181935f66058c0d182e35f46044e4b9832300c7258c1a9c6b302c6068e351811364e60b8c1d1b26302a61ccc39182d348e6008d23181133166008cc51805394e6038e53180939766028c031cfe301a717cc07180a39746004c999c5e305a614cc991831241660e8905180630a46034e479832306c7238c029caf06f472b4e4f980630346048c011c9e301a73ecc17181a30747498c089c7b30246068c011c7a301a71fcc031802303471f8c069c4b302c6048c071cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x2b2421644159582105205dca270175286651280ba942b288c05d404b9436012a508ca190095282e50a804a803f284400f4a039406007a503ca0b003d27be503801e800f27bc0034e9f937a3a7a867c847219d361620d8d84a1671e548595069a0d213e26dcc9b91b7126b624789ac9faf0fa47eb495b882e256a744c0691d1137ce1ee8df29f9304348794ca39372328a649c9b919253ce61838fc8932f265c79c4f0b90e63c2a1c6c38d1b3d3f0e7e184f6992326e4648510f98ba27a276dc3e71db528261ee8a0883d708c40f54e2590ca3892886d00521c5429e1f290a69eff0f747bf5029851240a2885c9d120153f9e0408fe69fab3db47ea4cad8a3a32b2782c10b1e09387636d8e1c99930a3c6644dcf8db6373a661c48f198531de2908c76a1d726fc87550e5937e43927e7c3e51f9d42c614d90b0a0f30f7c83c506387be418a830c3df20c1410e1f59042a08b27748225039938a40e27dcc1cb1f7139fe1f88e7e85ff09bc17f42ad87e20ab2506c3df141932863738ca0843f0a2410f4f7d87d23df2717c0d11c5d326e4e18c9a985b0f846164c878836321a791c0191e45395e35c8e56a21314fc72d510585124412883c2131f271d847c951059b52127429d857ea0331cdc3a29018a207311c65e50ff8aee15ac87f8da8a20304b40074e7581b239d287fc1a708dd43f6394866a8e6319f439850fb922a0cc287cc2e5065d2c5e58b8608a1ef427c80b50f585ca0eca879c7471b5543c659880c506f143be15c8330a1db06343a1825ea1d7438c874c4f51b61439e0cb825ea1cb13d42748db1094e15fa871c57f21c313a432850df85c20d1286ec18704bd436e36d8f3aa1b30d24847c06302713f3e7e7908ea1af17dc30c50c1893a430286ac1f7044d434e115825f037e42f2868c22704ba371c53250cf8b0a09dc181861a97e72fd45f950cd8afe10bc285841b0981432e0ae822aa19316cc2f250c78c363a8c2f350c58e8e2942861cda90936430629e857ea17f1d6c33550bd83ae07640c5818902be05747414ead8c323ab430d50bb8b06179a85cc8d712412fce5f98992a16f1b5c85ace77028113862a0908d135e2cc406284e106f142ce613834306920df416a89fca163423c2738650a00b14e42999004a15f04343a3909ca15b04343a39096a15718240d08b17148b2efc52250a99c523c3a853c4b30a9642966138348a14713541bc50a18dae1dd284fcd4f1e75427636b8daaa137023484cc3010691425e3b890959a9e04f27afc353126e21a44c88f5f077139ae3c985bf1cd62dca849c5bf05f62c145b08a8e900b1f0c3c9880516e22f5c5c5509185d20b94733508f9f9615fa846c54107a52be65ce8af8a1173b0c3c1508980fa0502843c93512c5421606f800e967f2cfc3335083914e259a840c6190bfa17ec726507f88fa41f60c581d6a0ef0a3c83b83aca0f71bb43355079a0c241de2728650a0eb12cc1a45073827203f459850718fee31ca7d7c07f18f128fe7d78a3ea0df186430d85fb0bfa16142c38e4ca0db302c1d64ffd8f623ff2835c2cf1f4141a674284f111e6419e69b892b0d02233a832c3671cb5418e60590618afe14e47424f7f984e3dfa82fc92b1a06221a82ec1f90856362a82dc53f051e15fa82cc41b082e142a82bcc3f1459415656d852ea0870a7c8215053851214fc81b50519db233fc827c6b91259413603e8136a0972ca4558caf1156141261c390479f2e28b2822c2a320873f2c81b5041895636c281fc2bd0ff22aa281ec2e9065d2aa6554838aa02b40541dc503b8eba19aa81cd0370a7a36a281bc57f206b127c6d450338cee006c0b94d73816e35ca818c7150e1a0962817c34f070d40b615c8ec4958b2b1420a502b8a062fc2814c60f1b513efe0318fbea04f23bc6d45025821e408e3a28daaa04305dc76c44dd989626d426e8956a03f057c0b088b89e7f3cfc3214b21999e23b46544b0f96ca2da45f48ba716422c3c2f2901d8b6216bc6044aa986622aa45f48a94a03711e41974abd97ae2af24f5cbd713d540662a189b49b4b199c6d28b16a02f042c09e501587760d4c7ca50139db240460c2900f83e6008c76c500d830a07c2800c5352001402e14990098c1e401e274900589ea1072801c92b1a6e22fc38350018a7610727ffc6190c363b5c15e8ffd8f460cc27fdc67d0e5d3fe63a4852d021609727fbc2b907153fd6171847106912a5e5e68a969c8339041dc437b89aa0e54312882b019a0dea7f9c4d506f52ade5d38ab696d708c45384b2b94e208c46464a31821e147443987450ac22b945758aed17ea2e9c5b68b2b14622dac321813f0ba7174c3b94555938215527f8c8ef12553a2e28d8e8a9fdf26ec2aa4fed869211a40f84feb939a227a7f4c1a703e13f9e031807f1fcb12841a44fe394622e9c5fd4fe1887e1edc1704fdf8a6614e420e4fdd8a822cc27edc0d701d2003a7ecc21b03dd3f5e1e983d11af60b4c1cd8345167b013459e4fd586fa1edc1a14ae195c62b827e9c1f3191a1a0c0c243138f6e0c4a7e8c5a90c493f3e24d8da89f9b36fc6d44fcb8a7236a24fec3d313fa2cc27e4c7d506923f1e027846e9f8b233c4974fc389e6139c253837c9f8304343204fbf810201f438181f29f7b21044494fbb8aa20f6a7dcc0130ce6362a7dbc7d9061d3ed603e87fd1f67) (ReplayFast.packedGroup 6 0xac1a54b4398a6362c62c88a7084e21245a151f7898e083a8facf970715477e2598e75034a023464681f3175e1a0c8ef86a90e0947ce3418704a3bf0a24259808d034a477c64651f193aa09ea8f7c353076d47b66df8fe6a3d7272486151e98f5a44528f3ce610bc9479657c8bc6a3c7020485b51e19a7e140c8e9813d0202314a8efc22f16214776180812d1661476e3a0873b158d47662b085650a2614642418e94a3af084c20e44db8502136c5884e159c2a18f28eace9515020b2a824c10106a2412409e51d38ac21594222850f09062b128e8c0071511473e838892318b22bec88a51cd8b5e3b528e5c849233d43de36b90f6a39303f409e51c7859e0e6a8e2cf3b0a3e350a8e1c6a111d147065568aeaa37f19a42e351979322465c4c951bd857a0e028ddca8d148d46e63a28772a36f05844658224a36b0d2c1688dd696a3137c1bc46e396a21b8a5adc20d11ce2d6c52e51b390da3bca8d8c93b1321465e78b881b232d3a76439811d0a5a1d247748ae51b8e349466e8e9d04be0ee41dd8ec11262264c38b86a5008a0d4c229894b034246be5258be2a35b08342df8b0314bd46ae08991a983f209728d3c1a111ce46965258bc4a1a743440fd81f915ce2b945748c3f1b8e33a486951a392463bf449051a182ba01e40ec519f914a259a8cec8bb0b2a466e57d8bb4a333089c11581fd03f232028cbc80d070d465628f8749231d464e244919182be07628c7cd430ee146364738992a31736fc1a0518989720d2a8c3c2d1069546162458562826700240058132a3070d441c3518185760e2a8bfc35310d60ee286fcf3121bd45f65208bc4960b2c145e1517ba27e0e6a8bcc5950346292c57e51778a22145c8bace23178a23a28b9c51b197d45b6172916c9fe73fcc1cd517190e20eea8b7c81312c545b617488e8a2d734fc774516985760cc28b3c34f06a6399a8b2caf91d29458e4218892a2c3272c15190c2a2bf02047d94ebd98a62c7462c89391d792c764ff8b1d0c1145765b685bd16b9456e830915989363a128abc6bd0db212dc69351558a8231d472d5153938a13a48038c0d22a323bc69b514f8a8231d4598514d80fe1b748a2514b8ffa37ea8a4c05700aa11ba8a3d00711de26fc69b4fc780a23f1a8a2c7fb0bcd450e0268e9ea2830f4472d87d9110944fe415860ca27b1fec03f8fb2a277217c42c8c58a27336fc80351378ff644ba89ac07d07ae436a899c063216e152a898c009001a03c2897ccd114a1038607080d5001d10b615c815f090a10b454c8330a25b22443c1912b95622eaa894c4f509d210744778c0d13a2449e69b91258dde4462891cb3f1786239a00fc15d0576007a890c25d04be07e40fd818b1d05447e15290ea97eb20fc15e8bf4a23b1dc4668ccd11129446e62989ff18b2250c333495992e613644ac51198df619aa88bc7490ee1445633a8594a2271fc43f28eb8a22320cc879c859112541ee25a89d11a6e3ec46938eb5117a11ac3ee83111ee60024170834aa0d3271473f4edb835a19aa75acfd51a4d3a7e013800e9b6f1b646ff888c9b2722546c2cddd027d301e41d88a317eb223c5a18ba297d305745edc13717b3415c1154bd78ff61ffc5e6c4b506952efe4ee87fb112d2ef6451895c8d931b245d8c8d5124103b606d80ed001d2ebe02b8348974f1be483d4b9d8db21dd45b28b69187e335c6878b958456259c0af8b938cf23a825c3cc0b0afd2e065c38b80972305fc3354b8991de3a125c3c843028228b46a68d8719ae2da45c1cba912ce1dd448888969703210c0a08a2d1a9a361c61f8cd716d22ea411589670eea19cc2158ea096ff13c471a4b7d933a3a7a5bdc3e91b092dce3ca906896e327046c949ad937626b25b0c6db180d256e4e5895a95c7034c76d41eb846607aa56acae315a929065718a40950b2b8c5424aa595c62a92525cae314952cfe5b08b3e96a72d845a94b1b96c22c6a582cb6116092bee5b08afa94432d845104a4996c2292258ccb9d16312c0e5ce8b0295032e745404a1f973a287a550cb9d15412a365ce8a8c96db2efc75a4a27977e289a20acbbf08292d765df8db696b72efc5de4b59977e2ec2580cbbf16012bde5df8af694ff2efc53f4a8b977e2a2a5a0cbdb168128965ed8a24800f2f6c0034b5797b62f6259dcbdb175d2c565ed8b1495eb2f6c57a4a7d97b629f252dcbdb14b528e65ed8a3895e32f5c59d4a8797ae2a1a05dcaf10175012e578804a803f2bc400f4a6f95e229ba593cb6d164d2cce5b68b3294db2db45364b4d974e2d32503cba7140d2d1e5e68b4696872f345a14acd979a2b32560cbcd1581286e5e68a1a94232f3450849ef979a27ba40fcbe9103d1ece5f487b28e332fa438c467b97d219ea268cbe909a128665f48a1894072fa45014b4b97ea2d2a5a2cbf516892b5e5fa8ad695972fd45654a1597ea2852505cbf51415207e5c9881e969b2e5440f4b4b9722207a3e9cb870fa52d265c487d2968f2e0c3e94b4597021f4a3d9cb7d0f652d0e5bf87b28f272dec3c94b4196e61e4a59dcb710f251c665ac871896732d6c38c4ad996ba1c6256bcb570e311a9e5a686a6959b2d2c3534acb96921a9a33dcb430cf52b265a3867a95832d1433d46679682199a513cb3b0ccd289659c866689a32b5c2684a2395b2134222ccacd08b1286e5658458885b)) (q (ReplayFast.packedGroup 6 0x40a47e790b10db236a411c823b1b7e1dcc1a18b690f72390c31285f71f813b3e32790ad1d9d3dd63db88ef1ee947b62318467238f3f544954ecf8c9e03c408784b5027235345b482b31c131b643ba4da59b4a18226b2c35107010f06477900685670a3c7c291fc81e3193c36b92251aca382490792250c9e03c436b926300fe0f043a3810d05661dcc5b78d3f14f23b3c8e3826509da47b420e4ecf80c603b41cc8ecea4cf0e4c1a252638c9e1b5c7e49262a38f499c9348509059e10bc4ba839b0786471a934c36709b20e6c7eb82d305a20ccc1808c271af61e6c00791c7018e20b2933c50d09a6157c12f850908e2061c1678439191a0e6c1b48c12a4c73824907922501e21b5c3ba8b6f1a7e0f0492bc48f0ac90f0693183c104ca13b4682925708390f061e0812d0256304c00782d124cb0e6c26a83c31e6214221e0c3c1095a341428483671d260ccc1cd43c1a38e34141e082cf071a0e6a8e3cd7d1c6a396c167836918260d2a1e0cd050782471a931c0db01da0e646098ecea4c33a4c20e52599a0a0f42704d2250c9e1b5c7048d65900202042468d651042361c67985e5027e18d43b94e0981e23a0490780f11aaa36fc912864f0dae49643a3877316de34fc9308391071a0da46fc84710abe0d1461c82451c114986912920f01e203bc6aa8dbf09fa0e6c6d082d313ca497e6bd889ea4b3483c07892250dae3c9492c525d926a258292dc48f1dd549666aa826f24af12846df838d1fad495623b92538a2a158a925c5490a9e1072912c64f244a0204078924b23da3a12928c2cf0681493e0fc8226a49703c427c864f01e2489403a806921422d945b78b6916c630fc66b8a791c86337492584f7248a3a1411380a9088607e40fd8b5d18a62f7456288a71c7549361cc834aa48b49140fc8ff8a497193c8508b65187e489403f80810966018c078828f09ee3a1411581a72493056c6464f378a1a3cdc6d852478b6636aa8e1c92123861792922c10d0e8e21cc7fc852d03fa3f0432189910b6624dc58e51bba3760682921d1d105f94906198923f952e28ba91ec00f1826461a91dc4431d0903c636b864f242e03c291cc477246f145c2b152358aca158424184772463144474a522f891e3d4290ec48f1eb9366e5768cf3214103c632780f10dae48bc918921f246a02040348075243a1dcc5b78d3f1b3604f28ecc00f02ea32326cdc2650c9e03f40818d890aca476424184771b363a546df8e18a46b193c078922f2462050490fc6d7145e35347a28b690ee61cdc3a28551137621fc90f89b5100212344688920a463193c07890b7010201a403a9230a46716c42ef5231a1422d945b78f971a7e140c2b08565027a120c23b81031b12314c74a8a83098a0e1c1c08849059548be32780f123c31b5c747806900ea1dd48f08b6ea45b2cfc8e9522783ea323435681baa44721fc44f40f181e2193c36b92169b5748443214b438886401a078c64f1b561b5c90780f100fe2d0c4008141092228bc6748a971c6e07640eb91a106620cbc77a85e70bca058415e804908a6484e17e859515f62a3a87bcdbf16612d0e907864f1b56488c078d20f0a7e193c6d580f10dae0a3c901877516ca2da45b38c3f1f2e335c721822b044e056c0fb922500c602040348075096647f464681f50e8a06a4382834b0cda19f433f82b71ac6189413f85f7184603f4320863d101221b42e785d50b5e2d0c10080b5167e0e244248c58a0e7229c9094dab8dae193c8398747021a43dc0408daaa1ef193c87b807f215e41ca87bd0f70c9e41cc25990af00c63f341a450f78c9e41cc87b9227010242ba913c9c90c9e430c14d807f215d41ce32791e320e547ae1a4812b182541ce32782890dae47ac7e7889913921d143b98b6f0a0614fc6d48dbf23da41ca90ac0fd027147ae36b810f23d604f403f8d4d220a2da490a40f18c9e03c4913922b810248a62468eeaa44f193c36b80f1244a01a403a877516ca2dbc7cb8d3f0a0615942b0813d090611dc0818d8918a63a5454184c507020e1c3d582caa44b42dc327521d8e8a26ec90f5219821e45e673b813c9d231cdc3b940f18c9e03c403f92191d2248744ea9179021a0abc09c8d4d16d2436c43f85410afe401c22e8461191213828bcce910c9e03c403f86d7244a20042489089145e33a454b8e37234207640eb8331065e17942f38161008e39a415e845322f1489690c864f01e23a44911d21d13aa487c5288b6f2443140c795521f8e8a39f290ec07f0dae42845b28b6f16d230fc66b85031cc23bbc11390cb02723bd4084810313fe2bf473885af0cce1c5c4b08963114620dc3c94e91a432193c078807f0dae39d4748921d021a04e46a68b6921893a4603f9089145e33a454b8e371d214876144853f23ba22647e7521b8e721db290cc64f01e201fc36b8e8e9d23200424885e703b20cc47fe867700360ae474851eb851240948f540f18c9e478c36b864f01e2485e3a3876d23bf2dbc8e5c5031e1d2d0e6298c5923962d0a078c4b3241e193c14791df20b614fc44c80f1017a030472d40f1982603c290ad1b91391484e2438922a423214c44f520f8c9e483608790952141482e1a98eb8a413069c6d45207834a003a902c1870505480e14789d52403438c8ffc53b200d47f64e485430afd47ee45391f9927624dc73340f181e2) (ReplayFast.packedGroup 6 0x3e0a98fca7b05954c767a4924a906f0d4c41b8386a637229433d5319857a0e2a98bc35118a503c6078864aa62b0aa483c531385523002988cc1306020b4c1a2530f813a19aa986c10b25e94c2e7bd8aeaa61301fc775530782063a0a738cce91c6e075c2f085af1ce13db67b688cca60b001c1ac8abea60733a44f6530186ce086a97fc9371022258a97ec17903da09b412152fb93e236a297ccf9715694bde12184d70a0d260e49089231306229445192b898e71fd463952f59ae204f2979c5b31b114bc60078c1305b20d2a8fcc48308ee24348fc898ca5df0d141a5845d06214bb60ad8ed8a5d724dc4b152e99cea3972973c937132147468e882fa941f3f242a88e5b07a603f41718a0f027d4b967378aeb15da353467992e30ee21cfc96fd2dd25bd4b8e970814100ce01cc4ff52e1820604f296fc7710e72199a96ec6cd0ee94b6e6b3877081e303c432352d98e8a4b5e5288b6f25ab34fc92b52d3a59a2dba968ce5b00ae0f4a967c4c7044d4b362458f4aa50b1d1484b8771250a04240818b6f1f2234fc03992cb98a64a7a964c48b00fa3baa963cb6516de30fc69f8503045615940e48140a58b3c5c48d52c38e8a4b0628e918ea57f152c83a41379a9a04da95ec52d13254aee75c92b903323a5295cceb901463a5446b898ea56f0cc419782bd1df54ad675c8c59178e081c62952b3914e399a958cabd146e05c2957c6c10d9a2f1a956c8a5178d4aa615d82b91d0537de451884912cd1ebe1c3838b0456259c1a984290f5e19e46fb4c87944e05ac5ae4b7187762b0e55b8a748ae310ec21b87ba86f72c442b8828284773bbc8658c4e83cf1b6c85a40f181e22b0c4e092230c9e079c11d8ac301e22dc44e08fef117a13e474084ff09da107422188ef125634a42388a91190e1af46da813f0a3628bc6a68ce91c6e2da40ec81d70eda058439f87391ce108ee56180f11382488c56180f11382227c32781e7158603c45b889c110ee0dec040823b25514aae2878560a553302c74284e5027e14f44778d4d1a6e2da435e876d0e6e4a9e4ab8cce86f7193c07881e715862dc469582d306f64a9c4e08d531ea21af42388ecf06850dee0f38ac31a560b4c07889c1096a13dc742834b068623bc0288ecf125603b43da839b0e620dea953c06300fe4622952c0fd021a341472d527189163daa934cdbf06852b0e56181e701e249a493852999a0a38d2934c64f00c601fc0409299097203b41a4834b1b7e0b3c20e84d324d14a8e28c8562a5431b647d6529b8db235a294cc07f010212e484d528b927632ca922c8d112552b0e3278a311586079c27c4ac38c9e28c407889db0e8a193c08781e70ee238ac5b78b6916c601fc03a8a791c86337483b924509ed085628e8d7483cf03c410a8ac3139a488c10a8ac301e2193c94581e701024a6435e929aa53f15942b0847f08e64a762898ac4a5372734327889f1af622f47768d26a5331d1432781e7010227da94bc47112552b0e10a8ac301e24a564e0922295874a2c32781e7010203c43a28ac30d7e1b2c3b88b6516de335c69f8565252611fc5db8667127232ca949c5610aca1464289929188fe388a947d1a90c114a362d885b318b20af4198832b088e0bf2945c64f03ce03c410a89db01023e449115289857a0caa943c7611bc219ac45f8972a4ff25444b94e719e6a34cc00085b315e639c28c8c4a5191d0ace2429190842b193c0f382150102043c11dc13f1a9a2bac7a8856108fe11cc2878e231c561cfc39c86670d96354a10ac64f03ce0204078810f028235345b482150db2354a10ac4b7215a0aca0f3c0f10c9e08ec0f3807f042a49fc93c8745250b1dc45b28b6f187e34fc115856508464a1a724c51524d50856078927f24f203c411d864f03ce01fc93f806309720d246df909b06961d1410a92851cea10dc72452878ac2159422285130931392614282e1083a05d410982431be243f210ac7451cea36fc16b82d9083a003c10a83711c924a0c942c51f231d4a0e682812b1cb539263a28853079a0f3c06785f72506147c7e08e490ac14a0e142827f03de4a060d48d62a4ff03c493f89c103ce018c327807f09720d2c1a485550f6e3b3c6819118a4ff08ec518864ea4fb1b2c333527b8d7a349a0f3c1e701e249c493cc9c11cf94896289922495872b0c3275277821a147c6b052759826003c0ba81f4a4e7084406752719f22193a937c5b31415079e327823b03ce043c09f8d4d16d22bac5168c3f1dd61584936c5150a1e49ae11587710eea19cc21186950e722b1a0f3c1e70db23a3c3275263986a24aa912c4811589079e327823b021e04fc6a68aeb1dd2079a907cecf1d69417e4778c8e83cf193c0788c191382079c25c8555224a3b3a7bac1a7191d079e25c8fd506923ad46818c1303ce43f406c8e5c9d9f1e5469b8f751a4d306608787451c5508ee078864f13b612d444f88530476018c1a583490fb2306473e8d7b1b7e1edc82f4c1980fe043c09e8a2b1a9a384c5b482b30e8e174e2e98642847703c44ed889f096a193c7678e7d1af6310c3a2823b1832416c8fec10d1c5530663ce91fd09d222f46818de1183147f636c87450eda2d945b78b69187e335c2818e611dde432c115813902be042408189ff15fa2edc7388cb30b6216bc051423b81e2276c73e8745113e35ec42984b50c9e))) (q (q (ReplayFast.packedGroup 6 0x9b45488ed8a7873b2c4da88ef11da1364548841d087619ac37d8d26a78343f437788ed1a6e11c425892db19063c0a92ec64726d228c407889c907fe49741f653bf8bee18929dece170402362a92ec10f010204fc6a68b69214228b466b8e2b1aa61cdc3a391570a86228492e8ecaa7771b2c59f53b988fe143c5624c1f914a307a9dbcd291a6e228423884350aca320c57389af19ae24d44af53b590e23ae29d9c4fd24954ec603e86db1aa54ebe4ff92dea75b3b2c35889aea7570b941944f91a322391a518c0f114620fbc1f4864701023e429d4c21315214e9e08d82e70775051e0a3938d1bad28c6518864ea74b40443354a31a74a28c432353a581e20ffc323808118314e8e87e82411be14e864678d26a73f01a4083813ea73b0af4198539b850e06a4662821116214e662768a90a72f13cc800539583463cd45218165000d4e4e58d8c58a7232a449c2538d850a4e328f3d1e716d14e3e0ba8dd6a71b05d40f6538b92724e260fe8718a70f11c42b15385850a403a9c1c4a51aa923f618388fd0fc14e066eb81a5051a2c429bfcf4523454cb649d8939158d2126451884926594df629191b098230cc419782e725511bb63768c10a6f722fc33553798b5e1b1c2f2537783f6148412e5375906e02a476a53738b62371257acaf50b29014e029864aa6e33a944da536f926e257a9b3c2b7068d4d9645f903aa6c73ae45e04f9d8d6a171a748c07518a52ef66298be118b225345de4d978572121c19843779e3226444c98ef31276235c3c9822b02da388a19ec107020236220d9c1b300c1014e32780531b2e21fc07883ed067a0ddc06c8e7507d222743238081267a4b240a08eeb0a1a35342388b691d2223b47ce921f821a1d1c7154f9d850a069409681ef0cd608bc37d8e9a9b2f014c19e80f107da0ddc73a83e90c8e020499e92c91dd6143428f8471050a069409681ef0ec608bc6f84b1981e20fb41f4864701021b5c0a09217243d188e04086d713ed187e45f88c1117a231c335841d0f3632141858d9689bb25445488e4712da4d9a1bbc05301e20fb41f480eb0c8d0cf6078805307da0fa4915864681d702040a08d4d16d228b461f933d1dd61dd43b88227088a131c23f86bf0d961c445634053913a03c458c864726c603bc0758e7501b210149b284dd1f3a0cf430f84ef191e140461a837711de322c49582e112da014c3114f9d821e04f46a68b6915d61b5c90b87730e6e3e729b5c923123a1fa44744f9d8ac215942868471091e023414281a514e208bc64644dda6ca191c0788b19021e04f46a68b6915d64d8c07784051cea22748f085651dd215849b4850d08e23a4426e8f9d1a4d137647584dd26d61e6c4aa88c69d2334dc4da86bd1d21231e47688ef0cd6231c20e4053861223ac1a380530fc14dae2868ecb26d61cdc34787730db20234142936d834a323226ec797118619ac476876109b94dae614866aa6d3226c07853679a0619aa9b2d32516314d8e9368b188c4720b43cd433d913a03c469588bd067a25cc26c899b186a322a19ec8bd0c4637843dd833d1a0549b6087813d1a9a2da45758a2d187e4bd49368564a6bf22f43dd509d84be06248904ff98d7a1dba58ccb1909f63fe432386d901e20ffc087904d1a9a2da45178e37152e33a403e8b19237242749acd35f26b14a1e9438ecaa6b322749ac80f0a6bf01f47e453598a86401c2b9935ea2631d844da509d8db2200424885e70bca07648d08ffd0b5e05842ca8af30eda1ce46994b058b7e2c144734ff9963203c41ff83f9113a191c7fc936109f63fe40878081027635345b4913126924d6484e536181e212dc2b3900726bf23bc495896d117a34ac4d7535d8dde4d6e4768d36a6b31d1c36b876ca1f311ec87c534da6aa0a0284ec543051e13a480381a7269a07ba7fcc4fb0e8a043c040813b1456384c6928dc722623fe49a4828f213a12dc9ac86ef0352403c05381f2a6b313a427a90ab851e400420e81a70ec540467238d030dde06a46f888c120213fe63a3810f10e614b47fc8fc11d86190c75883b903fa07e4351804706a642aa9aac1a7200d4d3605f821a963303c41ff8647163242246a68b691c11478e23c8ac4963303c41ff864701020fe4087813b145a28ac6a68c3f1f2e34947098b6923c642bc25b8b1901b20a6c7e486bd26b12c663a380a9106e08ac3b686bf0d96199c5e38a4116323c8c9a6838b10923ae28f1c081021e04ec5158cdd1c2634948f184b726aa44c40d2935b0a1a150c80088730e8a3c2c20f8ec30c86264c55f85b10b5e370a9aac28f0102043c09d8d4d16d228b461f8e75269e089c115854303ee056c9a4827f0e6e1db435e9354a6b70a3c11e8233191a2cf40f75359847a3a6a9abc6ef0cd54d5674d821d03e94d4e3b0866aa6a32fcc515534f8e8a425a9a6c87105d219041db80b90c114d2e0f7822f174e07b29a4c0bd02614d1e7cb8836a68b2a3417e5343926e219c4c84bb18d8a2ec29a0c8a50da2248a99fc46b061d4cf60408396913b2274078533b821e4bd299ccc1503e54cde2d788d50c86264c5998bfca66b2b947744a0380ea280a98bd31715894c960879324a66721bc62c5331a5862702997c745231d4cb63fb82bd0f654cae66e898aa6531d8c3548280a64f01d46c45325827a35345758f82a6471dcc5b793219a7e) (ReplayFast.packedGroup 6 0x1c2c5578d87134b27ec0a04623830e1af49fe807d211232245168a2f1a9a361c7cb8ce9152e38dc5b48ba903ae12443758623190a1c2c13983da8e1703341bc46238ffe17944298891243620cc94640cd869a03040668387108a18922bcc53f07d60a4c2bf426789f6401c274853f04ce04a41f5829303de508c2bf42678de2401c29f86230af215d4147870b04ce1aa4335867d0d02408c6df846f07a22cc441289591349408e39b86bd22791c2e311828f0aea15e437884fb09f2401c274853f0e160a0c10d80c907a236fc23593fd27aa4fc2385c6bd01fa04aca0b8dbf08de1aac38586eb11de01fc811470b8e1650662e48348a82f4ff4a0b93ff11dd505e23783cf1369188e27d84e90a7e505c80394150de21af439b8623227b01f44fb46238d5219ac39b8ba70c461bea378c4fb200e13a44eb94190ebe40ec430941d284a507c60a86f3227a1bc2a12c2970a7e04a41f581ef1bc6508e10d845d01920f42a0fd419052e275ca0e875f10c2401ca0a84fb09d214fca0f94231f6a1942a11d14b1756140c5d08c3f052e378c60781f31db2018c0ad813b01fa07bca10c1f70451507ea0c89d7207613a460693eca83b506481d875f200e275c14b94150a7e117c0d3846d1bc60fac8448d871752452c63d941b917e24b2a0cd00713ae0a5ca0a853f2832061c22f81b5034e378c64e83eb0f1601f435e9089145e33a40eb849118f54a369bc8b3f151e4a32a0cc29709f613a429f9417850229c4095821aa82b0f944f854138352078ca08cc9d0f15503e45d891aa81b05d40ee940ba6e207baa04c12b001d501e0578c52a80b29bc5d55403817e00a400754018ffa500443093291f66018c0f9540181fa218473c53ff80fa079a9eccfb527b2214c80c53fd80fa42246a68d8716d22ea49fa93f727f64ff462c93cb27e54ff642d87e71f654fee41f93f98fe6225a9fbc8551066224a9fac6cf0ee94fce71490888d6311ac3ee86b1110d4fc649589b5117a31d278dc453008a3c6a778c1d71d8e114c0228ef09f231ac47c853ef8d621ae414046f78dee4fb645f8d26a7d734a43f088bd0f354fa633593e78dee22fc69453e582c2164a9f1c41b08320034095837125063edc1e84a2996ba28a262dc74510c229448978b6f16d21fbc3f185031a1e04f40a092e1112600dc0388c5318b54f863f18c5aa7ab0a3c29f93d50ffa214c9eb82e307a54f7e032807118a54f762e385f4a7b70f447db9108a7b301f436d89f696a303245a853d7892201f4197923f02814f56147829300fa1ff47d98292a7a7086c14153d18e7e1db29e7c4710966200449053cd900202042f353cb8e761d0459f53c99ee60d0a382c67d0e094f1e2868e5aa78b0f141a253c380e63a0a9c5c07300ce2b9c5758aed187e35346798227027a1dc43ba80af0e761d043668c4ea6e304ac8804cc99b5209046644a9995322f3a920c0730576490409d5369953211627a9c76b1ea641c29b0d0f91821286e4528b3e862f0c5c1db464b88f60b9446b8a1a80a7014c325529d9c2619025e8c48f17a14a1e433881e977b20dc817838706a22ef292ec2fb041a298454751a580aa003a898cc530a324a726d7c96712c22f846d74f918d720a0a782d1a50345312e0d18a4915052c666958eca94631d3c9c549ad8aa244c24cbc32f06620ba415e8c588c9f2ed4562850f0ac22b9c61f8cd71966133c11346478cf210ac70b44058036362a029c0530c9d03c60ae8d8880a728c402989bb01e22c6492e840507d221fc96484dd09622a4464189511d964eb43b29286880b2c643238a3100a626ec2028997135a4da464788ef09464d846818d3712da1aa46254e718a9e323a4d6c053146226ec25c8f912775265e2028a3100a626ec087925d163204f45168a2b1a9a30fc6e38aeb26d2265c28d874726ee097c2ad8f0508e211240fe84dd1dde43b42408ac6932f497458c8a3100a626ec73889ad132e23b43b08c4b136a25449258c351182340a4cbca3100a62c6473880f107ea49744dd864726c223ac4cb928712a2253c4b68505192e1e6c335867f0ae1265e4cb88c124954d868018ddf186926b64dd8de1135a23b43b093709ce326ec25c84dd9c8e4eea202c05324ba03c42028e8124ba191c0878081027e28bc6748a2b1b8e39c428d874726ee09740fc84dd0db2122c85e44dda4ba03c43238a3100a626ec738840516324d8426e8973117e13b454893bba6ba19aa9b0c10f0102146c6f08ef726b939c69b4925d01e2191c5188053021e020409f8d4d16d22bac5178a9719d2101458c93610db2122c159921b03b246840b0855b0a1e14547118e7115fa3ff42ca5361937613fc26e924b250d4d662a48a90a543145417283baa4bb2c643238a3100a626ec07883ff26c21b649ac520d80fe48ba58cc0530c8e483458c48ff926a23fa029c0530c9d227631985de80a74da43238a3101e2497402983f51b9a2274950810f010238ac040813f1a9a2bac7378737278649b628685609dbf492c4da40eb8e7e1ce49dd40538c8e03c402986d900fe4a8474783e880a7191c518805301e203ac1f4926d23c2270425c935d21fa3b7c9e0c747243f34847744edf89724d74142866b0df605e472e8ede81d7191c518805301e2101404092e501d627049e0921f0aa20a149e187610cd61bec0bc82430426)) (q (ReplayFast.packedGroup 6 0x123423f847300de01ec88c464f989211fc246847300de01ec041806308e2193c88c4eb78d7e4f426a2c0af1195193ea008c4908fe11cc037807b0106018c238864f1a8a30fc5b287710eea1c4435e86bf0d9650c40f981f5178e05ec0d28eb71b113516a008c49091a020c03184711a89428e1f08e3e9a8b08ac0ad8df12145350e6798d4504fd193e327848d064a350c1138a6b187e343c5738b65112a225c2b087710eea214c4c488430a1a1cdc35e89b91d9626d44a8896d192d350e3279401189211fc239832506360204037807b0106018c6a183e108e2500c112815b03ea1af4935c77524d62da2a01ca6b24d7343c7284d4388e2350c0d28e7383e61af462082269a87350c6298ac51ce6421606990849ce738fc0ac850f01fa15844328e729a8702b400780df1c7e219444a930b174122760d28269001e037c0ac464fa802312423f848d08e60c7c040806f00f6020c0318471285e193c44e8d4303ee1dd435e81f502b63a6a44ec1f708fe11cc23893d90eea1af40f981f5034a09a4a01815907de22741fd464f80c6020c03d806f01020c7c239848d08fe3124a00942f00a6193c286926b07f650dc2878ac51d32314c2fe80eb28722d92075c77101d61dd2a1ccc3f18c608ac30a858302e150de0948e3f03de034c06f9206a4d749ac3a2877116ca30fc7cb8227284a0e02935c50d113a0fbc094887f04fe396c39b834d0ee23e641c0489da62e143c1c08aaf14da33cc935464f80c6020c03d806f01020c7c18d8473091a11fc6249401285e0c943279437262e0e045538aab155e349471b8a6d19e60ecc1da822b044e02bc6c58fb90cee22743b6543787de04a4997887f0aa207bc59881a7034a0c3c3ca8554a86b2734723464f80c611c41fd864f1c7e034c06f800f034a4d5a327c06308e2193ca1a9357991a07cc3419356a86b13fc0d3943389da1072327c56115da33cc3ba87710d7e1b2c39c8b3f0c9d50c635e86bf0d9607cc59f81a71c322b12a17c471223150b60d38d54a703366406e9380a80311c4031808300f601bc239848d08fe3124a009119a232509c3355317869e4c5aa15c8bd12e550a62d7863ca84f05e437d81f4a84b132c05a8e82a847146c08e825ca83f412c1c2541d92c6505e5568beca2331bbc0f981f512e306b40d78970a14744640fa4c4988fe11cc040806f00f6020c14c828d054e428c6245415987e4fc66bc822698930a9c14c828d18924fc2a05c7430d7e1db29f8cd7927e150066bc90a318924fc6a008511158a089461f8b6527e150066bc8e9aa7e31dd43b886950e7a2cfa624cd790d963122851cd7921464f665b2930b987e089a851c7750ee21a54365873d1c2d3a6e1128dd5987e37524b8c17702ea08e620e800f098602b474140d9998a048407280d9249605dc72e90fd0ec24e6a06cc21104fe07bc3b081db21fa3972068c72b191e13bc119823d09f63a0411c80d112e2428c6bf8ed91d36018c59e818708ca069c234846d018203640a09277145635346c38dc715d62ea498593d913764fc41ed89b50216146c39b825ea7e330e4086874704bd4f664228ee91126214c1ed530b937a1e2c39b810d04be146c1ed83d110fe103432e854aa147323c2778233047a13ec740823901a225c4851930b034d4f563fd8c20a6171af490b8c14a3d7140c69f8141027a48d40348075227b03fc6c45133908a224a851cc8d182a018c0a08d4d15d644642b2848d22653176286839692e311c4548845d08c2117c250845b12e203f44fdd30b0ac925c60f7897107c6156c5758d4d202d25c64b889fb0182003c1bc8021104a07b4598840d18ba32264dd8c8898bb1af491591c50dfd27ee1ed83d1081a3de443f49718012003407a8053081a0f44598882506f10346647844304723a0427d823d046613bc06880dd1b32039466281ab03da32342388a9108ba1184250845b12e231744fd87fd204722547e8cf4b175527ee48189fb07de310c85183d098bb3f440f7811d18b93f4607e8dd718bb146c35e855d15ce2b945748aed1f2e349454b8cf307720eec1a7835105d21e0c42590151fa2317437f4fd1900201ec60849718d7a214c4b889fb1fa226ec4da8737182a05141f18cf69fa3214c4b8887313f7240c1f78b3092e3214c3fe8865108a240c1ed8c210e170d34378cba10cfb3e5c1c34623935e4eb4480430b9bd2225a17fc43701da0e6c1b48df9001e1e6c2d1857084cf0ffc44f42638a7e13e4274900709ea13ec378826313a225c44df85770af615f4133812905fe1ff431181a703de086c00580c9017e032c1e8910902b20c2c04f90ab110a196433487971fa1188e094862308d20a0439b8861225d188e59888530e8a44ba17fc1291b7e2cc41e88825110a1e541be426798b614fc0d394011b7e0bfc8f5853f27de42aa131c4fb200e13a429f826304ce0a3c32881a703e6403c76c857900c6056c0a08a2d187e08840fb940a84cf098c37884f904ce0f941f5857327fa4ffc8a3426789f2401c37882670c4615d4131867d0e164ff48a3470b9b7e3ad233ed3ff1b7e0d2403181e68c47099c29f94150afe183c23093d884cf14fc09482930af2117422f8b3107a207bc4128b5084c71bc427a900709d213e429f826708be06d40d3846908da19ac336867d0cfe15e431183e5282a098c1e88b31104a) (q (ReplayFast.packedGroup 6 0x2dbc12380831996161c00f4247a8161d1c20189db0caa091c3b686bd0db20a9425b943f1e26056c21c822b189229ac0f98e7300c60aec2c38a069e2712dc76c81f5009e312423281bb0876413a123c7470806276c32a8b6516d230fc6318e43048e50fc113822b2242161c0b5861b109a212ca1e911f10e60474789512183fa07e426987471b123b1420f816d083a2f1c29c85af023a36aa762c1f91b1228f46bc817108863b12123cb6f14f2295c5b28c3f0e8e020c36c82b32342075c8908247044d502e3a3840313b61954286943f0db2502c3b6543f854a12dc2bf540b96de295c5b28c3f01061b640eb8249044d332e592874708e250fc286857f054a502c36c8c3f199550fe5928e7316ca30fca05c227045625c40fc8423088611e46c58ec5a00e19844268eac9ce72adc592940b0eda3ab436c884d109650f488f88731803047480a4971844e511c115496b8b6604646d5464f821604fa192c3f91392300211cc6d712761d143b58b6516d22d8c66b8e6119ba09dc4b189610bce179477a88351212229430885af18b2263c59f84c70e3106ae2388063010601ec0378081063e193c11c896b0356014c4ea89c913b611ec36b84870e8a1dac5b28b6916c630fc7cb8c6319ae390c66e83251d8a13dc2e9893b12c224244c785251ce6428a2e9cabd1d2a28dc6c485fd0c2a160c2e781710c7a02bc114432580a60c6e439937d1d2a362408a85fd0c8106ae4b582390c9e0c9418d831f010201bc03d897103560fdc7288ba117562e7c7cb8cd7142633742e989bf138a210c23d8487287d174e43194510ba6121c98b83b5076e148c74a9453822a36222e9c86328a22744421838328824c5a0d5c96b0472020c040864f054a0c9403181ab02b203f4a298895173e2ea47098cf328ae27143a285d2a8af25c411c832528ab1b5c935545390ca25c20d5c971010602043278325063e018c23882a5267239cc7288ba11f2e0e2c422884301c206ac8034e73854a514c742497192d608e404180810c9e0a94192831f00c611c41f589711ce6428c29f80d3286e227499c4e7388e2018c04180810c9e01ec037831f064a08e44b5897109ee0fac1528e850886514c0ac80fd0e8e44743b8886116de271453c84871af239cc0c38258a8a7037c06993390356003a4b8d453112a2ea4679897121422742a29c97110c226faa28c445089638b25b8cb7104bd3f4e20b84651fa5513e6cc81a51e8151362fb80cea87f4c5c1c14ad390860e2a4b5c4710102193c04182a5287e25ac5698239064a0c7c4b8944d287b0a94a1e544da6aa512e43294498e8e44724b8c84312e2225aa23c4231af13a8e30d8ea30bbd51164218d10a87f018c23880830102193c18d832515a650fc1f580830102193c152847100c607cc35e8239064a49aaa21cdff112951062128966a87f0a94646857f267210e428684d302b236c420e80fd0a72218c6f6c3bb1bda2252569c2390106020432782a506360c7c037807b00c611c402984030afe14342698ad3191a07cc99c84390d7a05646d89001083a03f43a4853910e60eec60e8ab895a711c41528063030e25ac624841f087213d40fa884d0d7a0e2c5558aaf164e186430d8ead20de17f42e7873f18a62b34569844b11b2125a99ccc8d03e61a0c21c8029030a08f211cc64f08e208e4041806301020a9499c42398106305411c543d87d644324b5c3f709e2312211cc0830102193c1528325063e018c23881f5047205ec4b58c4907d6100c1fb94050c993126a1f857e92d7020c040864f054a018c23881f5047205f40c3832513be275c4e589dd08f650ec32687571bf621045d08b9f19ae446465e42398106020432782a500c611c40fa806f00f625ac6eb8439034a003c0d384712002107410b827f20761a3c11c89dd1f1108e623d8487047125ae04180810c9e11c4192831f189225ac20f848713ba27a4326943d287f11946e9543d854a15fc1f583f7280b2194422897111214be62368d369893020c040864f054a018c23881f5064a0c6c221844508f6277421c841d09d23a14269857f07d6100c421811d10ca22446f683ba92e344ac1c5496b8106020432782a500c611c40fa84390106020432782a500c611c40fa8187064a0c6c18f806f00f625ac0bc89710cd525ae152847103ea056c6bc81850cd219b4344896b189227a432687570ece2184420878b112a27745d08b9f19ae337488c932d12ba24244c551198d8a16bc46a8aca98930a944e58db10afe27a432683f710820e2c637822892d70a944eb878b13d219343b3911f07d60fdc08e931710ca21141c592f9076d193e192808100de01ec041806308e211cc246847f1892193c3808ca503ea056c88c896b02fa05fc4f48239280a273c72354058c9a2104a009405195d08e60d381a5047108660078219034925ae04180630e0207d404089e9087225aaa1dc1a90cd550c68e0838a92d7020c031870103ea056c0408ca500de01ec326943112d62104a009405112d25ae6bc870112d6314c56284c3083a324e0d7866a92d7044c4b586b30cd525ae4e781870f16327411186b914ca24b46e3896b04ae30a428f8c92a8631c0481d81a9034e10742618ac518a617f4a179411939e5042a17c841112e1864a01cb27175150066bc8224a7a3147c28e8128a233020c624806308e2) (ReplayFast.packedGroup 6 0x44646044239803e1d1c12385bd093a0f644b580530ede2d9432a8c3f109a39cc91d8ad50472124c211822a8473121c0d588010472388a483ce231ce500a60fa81f3017a00a48d2481397fa33cc4b5876e87b3007c3a382470b7a127402986551c361b5c5b28b6916c62d9c66b8f4518e60f643c992ff1b550f666398cdd19ae398c4c183d91026263c4838960902724ec4bb881287b3229c1ec4e638a56149471188a712c225ec48e49839322264c78c893b11ae160c711816d2635241e48388a3114a25dc46a8cdd10ce3b5c4c18efd04122b5a409ccdd131e264c409891d18e6229495c92bb22311276029801f0e8e091c2de849d13aa25ac3b58b6519ae2dca5a6c937106a2d326d5ce730f2624dc5a6c5fb10ce2d325b9cda909ee110c560c84d13e709dc4b191fb12cd127614f801f0b7a1d1c2018053158215fc27d8da909ee11c424e84430936213436d89f30ede2d945b38cd71e8a1b2465e4ac180a6007c2de87470a1a13ec6d484f7088614e4426887315812d6e5b28b6319ae33747cf89671dfa264a560c6550dae04743b59337220527ce40086548b7b2724201889f0806272432a8747048e007c4f982a50b7a32d4259857f069610dc6d849f39a561e7443f811d10a6007c20189c90caa1b5c3a3824700a61dcc5b78b6916ce295c7218e611996190470585fd0bf6160c3c989ff02ca01e456089f303b116f640086d70806014c15290eb064a21343b58b65161e318c037906e848f091c152801f0806014c2de88d30f9a23643e090eb13920c948608655109a1b5c6d4876b16ca3a8c61f8cd70b0e08ac054864712cd16f612382a5003e100c02985bd21d6272419290c10caa213436b8da90ed62d945b18c3f18c6335c11582270152186c4b3919f085607e42c386471b1616d40cb8aca8b7b007c2de896b8dae19522e7c9670c8e08aa2dece63048e33742de89d5287a21bc95e45bd8ed6007c5b38f4519ba384c4368993131614ac29289390b7a24645bc85bb159609443214247803e1b6c12389d513921d243b78b6316ce3d142de85ce848f1d1c00f80530caa42845b48e611c8616f436d82470f8e1f3446c85df0bca01b45ad4247803e091c029840312d619548508b691cc2390c5b28c3f16c616f436d83cd08e2122423e85b119963bd42ef8079039207145658b5b10e215042bf9401053d2d6e321863b02263bfa4b5c5bd0db61d243b78b6316ce3d142e7ccdd11a61d2436d886d1c5a262c2958525127233342dd90668b7b1fa432a43cd8db63d545284247803e13ec80384430db61d1c3b68b6516c630fc77790cb044e08ac0fd81fd02be388c6bc8667031216f446c8aca803f100c4ed86550e8e173c1e6801f0b6225ac36c82470eda2da47218dab023a40124b5c747054a50fca1e911f023a21bc3218b2d1c2630fc5b1822b0eda056c35e8f12803f0f3427c80530806276c32a85cf0e8e0f344b58b5b0eda2da45b982471996007c6dec4b523da401a5b9c05312d6212c2e7840313b619543a383cd16b61db45b48e4316de29e45b28c63187e50fca1e911f0a1a0474439825d04be190c705822b008e05ac8904b5b8e8e1afc36586d9287e50f4286811d09f220e442590d11d7207f45e3496b8b9e014c20189db0caa25ac35e86bf0db20a94a1f8f1302b630245fc822a92d71d1c3b68b6516d2318c721840313b61954029896b20dd0f362e7805308061d1c4ed865516e61b6412383cd0eda2da46658dbd18162d6a739c847106a1e4a5adc05313b61d1c36c876d16d2332c6de8b6319ba390c5b28c3f0a1a15a47428b3720c2119c439811d16b638b432188470f9a3bbc7054dbd8e8e1b643b68b6518c630fc5b1884d23322c3c83785af031a1f045654b738e8e50fc3b884d30a1a1d1c5b28b6f187e318c53c8b731d0a1074426841f044e08ac054861b0b0e160c7628e170232439a5b9cb6319ba2da47218b6f14f214343a384430a7214f408e887304be190c71680470b5e16c48d345cf80a6100c4ed8a0709f6173c25b84f71b5221342338d370d7a2d6e3a3876b16ca335c45ac967114224aa2e7c403053e40e44ed865500a613ec8218873140e143408e87470db20f343b88dbd16de2da45b18a791c86337412e90ed0c861904716937d0b6217f42fc8b5a879b091c286840313b619540298063010612d4133834910a60b8c1e6811d00da01e436c87470eda2dbc5b48b6714f2284c721825d21da097c1de86430c8206fc0c580b50b9e16c42fc85fb284a36244ff8793178e22d456042478806276c32a86d90e8e281c3b68b691996091c73980830806276c50386550e8e1b64029876d16d2332c1238e85088613e427284f1170e15d45b78a571ce60acc5b18cdd1cc22d9466b889f16e6054c429904f1a6e349c46888ef114225844b38e2d099224dc4238e230f263b1c3f685b11709413e429844319ba1b643a3904f11a21aac47787070cda262c99685af20cf0634565504f92561a0438388cf0d521ab43cb87b708de255c1cd8ccf11120f12739c40313b62e1c25a84f109ca3a1427c81551f420d24169846b20cd332e721896a940f0a7c81b424793b6195436c87470eda2d945b48b63187e390c00f826710a6432c113822b03f207f40af823b1af216bc0c68643159604744708e7c803f100c4ed86550db21d1c029876d16d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21043358893175634fc2b089dd1b9636a2a7ed0950a5a1d9c431810b25ea0a7438089dd096e13dc3c58d3710861cdc46894fcaab705e414e870102164bd44ee84b71b524be476c4767a12a0a743928701139e1e2c3b3866b09f61accaad864f00c646440f9555b8a5a35c23b3c6690ecd55666c28892aaaf224ca01861aaaab1d3c106555383fa1d3c12e5551888e114c0e7554d8eae5532aa7c16b04455536431810b0a5a405c5158d2507760ee46c38ba919ba371c001954984ba132c4c888951126552438b881b0f3e3ae45b68bdf153e252c42183629c4f02d4713813caa972ea444955498f8a1f3c44a899319ba2e7a84ac10b212a445aaa3cb330c8555165098b349c1b384c70649a193421aea921c5b30b62490aaa0c9512a81550e8a8841caa8330d420e88ef195554fe64d866aaa7b147ca9dc8612a7333c444a553798ea220c16982feaa6b0d9c1e9553387360d9c2845531859e12bc7bf82feaa5f225442e952d8ac253242b285110a2e3ae423f8e94aa57146ca94ccf11ca1546e430951aaa4f12042b242ff87ba0e6c1b38c35068636fc18082ff083954962b0952399de224aa90c80f27274e4c3044a1d93d62874043551f99060f4a4aac9551059547628885171d29546e3ab8fc0aa3344f491a551787ba13fc276841d1b7e12841a05149837607c247ccc8318ea38d41ee92d11bf20d9c3cd841d11f212848a45515912a225c41d913aa5e74bcc2f155038966535ca8155138ff64afaa88ca6d17de2582a87c47d09122b12a86c07f0c89542e8a481b6aa13062412f43618f262a941b055078b663d32a82c7ef1119445645291e52229540e1f88342aa031d4c2d78f4c9b3b36742f154ff87720eec1b18a9f16da0bcc5ae54fd932653e6a7c8bfaa9f72fb4a7ccd0f11252dde8cf8b76a9ef2a8474a54f595120beaa79c82f112553c63fd8e50974b2e945f654ef81023632a76cbf7132153ae0c68258a9d32a143c954e798f6277456a54e595e23bec53d94caa9c704fca70cddd112d2d264698b48a9bf219444954dd929a258a975c82f25d52c5e8ae8b16a9b70f741a154d99b3e4232a6bcdbf1d09535612e844f04b145be405916ea9a7218402954d185a20d04a67c3c30735533642e8792a9970cbc1958421059953263f9883b112d531e4e285411d0a23bc4d7892d126a22844b054c591de26baa61c47f0ac9530623f8d66a97f23bca1953e993724fa2a5ec8bd1a5152ee3ff911ca973097422781a0a96f113417d54b590c21d5c32154b38cee006c70b54b1891a122c38054af821a4bd2a56c83310ae224298cc83f263152ae75c85bd1d2952a614894a78ebe1e2a8e6c5b12399334666887729a1b1b64041849103b234343b954a5a7e2006c11554a38b3a17d2a50c285293f50ec140549d8d821daaa0ec93b283a40ba16ec00b05ba03dc019549b909a186aa4cc8d50d3e264aa4bcd7f1aa9525667c8cbea9272f1c57c8592a92339dc844548f874a1582986c51b2619523659f8be0a917460c817820ea913298410751f5856e47d2a43c593290b2bdc52e542b939a50aaa41c285048552061f4947f984e0d12a3ec28b048551ee2458564a31f463c4c7547988fe157aa3bc0091b3205d414c8242a8eb35fc6475473831606346e1cabf1b85330636586bf265a33046598b3b96762eeaa38cef5238551be03790c8a8db01ac4ff4dd1931e3744246856515da51ae6798e1aa8d307eca33cb3f28cb2f844a64dd193821d246908dd0a8c740b462a88b8a8c34aa41c54dd1938237444c7545f8a3e1d246ad545d80e60502a2dc8a7124551661f6889ea8af36fc1a4545187da488aa23c07d0c9d41f623c907ca84b27241ff90c2a8170cbc19387a50572399a95dc23912ef25dc80b52b9a2a236a2907ca47034147ee2a581f2a34f19cc115513d820a44f2371ca250dc546961f6925ea2433534787511f95420d92881c5870bcd4176426861b0456089c4b3919f0b0e4172501c1fd03f23c9c5e38a031b11439e08280690271173e7cf85cea18321347cf861b0456259c2c38646a0cf10f40c2504f80621ee42d54f558fbe017c2e34eff80c60d2a762cf770cf53a8e1ff89c904ce1554907887e9cc722f42aa4ccb93922b565c48d36931f42b411c49779a9a2da470d48138e7a1dc23b7c4231c2d19ee44f834b05a634aa2dec1fb044d127661f8d1a87b31d0c3b642479bf2396a11cc2391686007c24e824707b21d1c36d876f16de295c32a91a116ca30fc115822702be07e40fd8d79092701b485e448782c219ea1ecc2470472275400f87470b7a12744098403054a50f4871852d10e6264c46b848712d61dbc5b28b6f153a30fc32a822b044e056c0fc81fb07b1121e22d900687b30a94871943d09f2401c2328c8d00c632d44008c10848f08e44ea801f0e8e16f424e881300a6100c238896b0ede2d945b48c3f1cc2091c152943d21c614b443990071326110c23288d5121a08ac113815b084607ec0fe8c8d158a2cfc03190bb013d091e3a3801f093a25ac3b78b65187e2da411c89d5080611f432a90cb199625c211cc01f0e8e16f424e8053048e0f644b5876f16ca2dbc61f8a79047211f424484871ce6388c0fd8525044a070412d448780a6335c23e89f28473014c3a3801f0b7a0f644b5876f16ca335c6318b63048e195411c89f30892) (ReplayFast.packedGroup 6 0x3f409c8757145a28ac6c38c3f1c262ea405486432a3622342d8883b105e21049c94eb1931e277a21ec3e5096610f4029898f2b1e31e44ef90b10afe443428685411fbe0434ac88063027228b45158c3f18c6335c6e390c120ba065c758443d87ca12cc934857f087a563c4eb88432b0e3bfc7cb8ba1155e361c09e80fd2b19564620b958aa4d312cc1f2843d2b1e3f7c29c9007087210dc42192692b0e0c04913558f93ba1c042bf8f1308723f7a21eceff1f2e2e845578cf31b0e0f94259813d028203f4031958f2b22210c4498853087a0d22ac8c9d12219563e03183e52b1a445c875558d87ca12cc4219163112e214ca89843da13636fc21e8fdf083a135472d4eff87ca12cc77f854121ca15fc421958d13893f2e15b834a9dff0f942598fcb0afe3bfc4ee89d7108656361c582b72b0e0d2a934c4b30682544c03194e09dff0f942598fcb0afe1d2477f89e113ee401c6df8341056e0e041a6958d23920f4277fc3e50afe2744421838b056e3bfc9348da89dff3bfc5c04fcb8a723f2c4219006ab1b35345b49116ab17426c21e49f780c63ddc4fb4fcb9fbe14e41f284b31f9644344e8909b087a561e031854b0ff6538221ec34b087a489a7e5c3e509663f2c1c582b71dfe3f7c1f284b31702561cac4c54b06955386a708140ab0f05046c38ba9177e225c3fd843b1f1156161f28da91b7e0e2c15b8340ab07215462c558180e604eaabfc9df10c2224aab5c71f0cd5551e6ee8892a667056c115508b8ffa35b465f4e8b926e26325a1d3331d16043463c8081027628b4631908b168621348374b439ef2114c7458c79021a020409d8a2d1f2e4dcc5158e132a8e3ae43ab956b05722d0c74a556b821a020409d8a2d1f2e4dcc1f6921116da2a7c0868081027628ac7098a2d1f2e3f042fe83650701551e3ab88670bf63f029b9c2bd10960e2a999ce8b0eae04344368c79248f02049b9508b9d1604342298067027628ac7bc8c7907da384c3ab92469e670bac5054f278576161c4f74e8b9ef2263a713c6750b252916a3c855b140711cc56248698b0e160c80a8b3f10d1114e0228e2700a6042c296956b058e0204522813f1456384c6928dc7145a3e5c517875710e64e9c7e086431e16280c12e84531d864aa42fd85af0b623c9c0b7884b2115389e085956b058e020409f8d4d1d150b0624282c106612916ab582c701020114029810b027e28ac7098d251b8e28bc296875710e63ac49d38fc10c8609746ed84531d8617e42fd85af099631fc1b18a9f148a289c20a8b5d0342059415f89ee940721cc040813b1b8a28b451585b11f2e3494761876682df4054705879313de05bc711476789f621343c144538216389c3b342c794060b1c296810b0eae21cc09e8a2b1b8e349412e8453016a0ee2229d56b00d201d46c48a5f148e21cc3ab807f008a014c296810b1d620974999820d0cca17e40d08fc108a63ccc59a53338826132c0d083b90b5e551c55c4a03aad60b1c03480750a5a042c09e8a2b1b8e3494709875704ba097c0fc8c53151e21cc32183bb0b62114c17d42c78216280c09f8a2d187e16f4163486990d24ccaabec161044546ee2c2884b0c2d0b1e085852d14060114ab5813f1456371caa98d250eae21cc758825d07760b1c229956b021604fc5158e131a4a371c296875710e63ac432183bb008e16c417d85af23754b161618429258955ee15b8342aaf312042ad5577840e1c5462985870c2955361038a14a4bb095c265954c9e0f1f143e885e294070114029956b021604fc5158e131a4a371c296875710e63ac47e0864304ba376c1dd85fd0bf216cc2d884cb08a64972163c053027228ac70986430b5e16cc0fc8c7f0b623f042fd8a2f1c6e33a4516818b19023c1cabb85e70da63c545018d1d167e0b1c562557798c6014caba879f20dd55d65a08b8d10053c1e36e8f072326399aab9cc53154555c6640956f80262872ab6c84d12c5246633a866f12310e8e17283a325520e02ab5d095008a31e2494cab31252128c44355698e46210430c41ad83e607d40bc81750cd606b4007556791aa1d544c955658fde20fc4474045808a1a1c84a95650ff61912ab2c863021639e2aaac17903e9553612b955504bd372e6c28e50808b1a1caa688630a5a042c09e8a2b1b0e371c6928ba907720eec44a88930fc61ff43f78831108a2d043c98a89008a001405a8dcb05f51a1e3438bab0a06405aab1c7f318b155862c98614aa930634473468790c6042c296813d145634941dd83b919ba371c34387572a911a1e431852d02161a1c3b3c3b91572361c09e46878d0e14b408580b51ef62bac53a82570ece158c0e28d608ecf0d443b384f8aabf2d04a7a550d82c2057c56354fd96822e3440347678d0e4254431889511261e7c420882f10861d9c515950d0c9d1d9eaa688630a5a042c6e38d2507720eec3e287930ece01126e5c45304ad01161dd83b913fe53fc02284cb04ad1d9e296810b0eae389a343d0950a5a042c34392f505511a1e296810b25ea12dc84a89dd0ece1c04296810b027a28ac6e38dcb29fa1a1caaec68f1a4d1a1e25b89dd0e023b6467f818708da097c49687370d0e1e2aaadc41702fe33faa7ed4fd1db210e480954fd8a5a061c7584dcb8cd212dc4ee87011a6e3e2435c843b20251d9e84a88630a5a1d9caad94fd0e46)) (q (ReplayFast.packedGroup 6 0x388c3b68cf528f1291655a8ab91a4a30fc7cb8cf315ca08ac3b6869b0386199c59f8a41148a3c8c4c795e7908a0e2aaf2c5f90c3155161a995e32a8a0ecaaf1c5fb10d61902478c8f10dde34daaf0c3a7074a1902aefc583239936ee38887151b75577628a855b088e0eea929c47324a5576e2fc95d4abb31bdc33555d78b8e016402e8282abab08ac113820f119629740b68a26ab972b9c5b285650eea11c493d4e49955e3e5c5368cf315ce15847248564a52f34fc254527f89fe50ca878d4350cd53c0e8898e948ae301fc0a08e870bc90f064dc83c10ae223b44cf8de112e515c61e089b9196e24aa1e0c9b9078215c469440db86d2036c1cd496fa1e20f4a33fc6d919a915c64dc88ed1bc225cc4a88c96878326e41e086ab11de23ac6f095cb0f3625cc33589510cfe15c420e43c1937225bc93f89b90d7a0f040298c7b0dd64a5c931856515d62bb46878cf3112a1dcc4298f02a4c71ffc93143c1878226e42748c0d1255574e43285af0e7e190a69cc2b91a7125be6f0896f0d52333aae8c2e508f234ec83e4d39890a0acc69c8330ab9f254429b89aeab9b1ffc04186d915d22bac5768e371a1e33cc2f288950c661dcaae5c94f12e5572643295c79c021dca76fc75f1dbd4b1621092c4843356d4ad98291182a19ac0fa81f302fa069c10c95c5842e1072ae1c7db136d570628e88632a7156fe5948b251a7e2fb42ae847713e556f614889df09664004addc3ff0afd56e64ff8e72ab6f415c09e55b5ab660a44aaacc152aaa19aaad9c29103521ba40f955b1912a56be6778562ab5b2e440fa55ab83ea07cc0bd9206a3af3414140827f034e475aad4c47725454c9e09e8141006e4c9a126cb6f16d2140c68793f72b4e56841268c58ab4f216cac7424d849a465409e8141053600dc07f95a580e6314aad1c85b1129568641f87ef112d567e44b8d199a322ea289acb6f222d09363a48453226a29441268b6f0a3e34fc65d5595931e31e28e3c7150445436e082806502713546443892e8afb0f94a6b83d2849b15f488b824d07ca0a6c2a08d51138a15fc1578da91b7e23bc8e34987930e26ba6a8c29b0afa1b6c3ba49878a82423459880c510520de239ec7fb00fe5382126c29b0afa1cf425a84a7049a139a39ec73d218a12d239ec73d21b63cec35e85ce8e7b0f9487282af09f515f65b78503027a041407f829b028201c44ff806316d2343c5b28f9707ca15f442190071b7e126c1a4457d9126225c3df857d0f4a0e2a2bec793058f205c1c3429b858e0aa414d898f0afa1cf46a88987108609345b28b6f187e3e5c66b8503044e08ac1c5919f027a07e42138019020a362a126cb811086204c3b883d90eea1b345e38b83027a44f412680152a07089c853cc6f07152e0e4218a2d1b0e335c5c14d51a02e35346c38b691752204c1ec87750d9a2cfc934883b105e44ecac78c58930f540c1f882c7055215f42598d51214e42845b78503130d354616982c7055215f43cd8df9059e3f7c1f88e851b7e0f4495f80fd21423f9c6a8473d89f20b1c154898f0afa1cf4aca83e48e7b12cc39e8b6f0a06405c0a080632b3344e41a452158f26235c71150d986ca2a943c9473d858e0aa43b8857d058e0aa486c86d7257e1b344c783d90e7a3c3c89c8d871752564a86cc2c70eea0aa24bbc009001a03ca2bec57d09f215f44bb8453224a12cc2e7c9d107ca44e475a457d92ee114c1f282c705521d244c7829b0ee22d945b48c3f1f2e343c2be909710862e041c5889701fe0414031822b056e00645eb8a1c8afb25dc2be82c705521d243b88b6f0a06114c1f284b30b9e1e6c4c3c10d184e43622e7c3e509660b4ca6b83428afb0b1c154898f12ee1d24229912505520a6c3b88b6f0a062d9466b8c3f096615f42b48d370456056c3cc89871d0a221c4218b810d26004c2e7498787ca12cc6df846d20b207c46fc8063242a0f424bbd125058e0aa44c784b312ee0f948a389870e8e1dc45b28f9719ae56624c3c9c5224a12cc9ae8d370cd623ac4c3879aab331e5c44094c7212e210c07e8387069a45524bbc2c712ee0aa251fcd27118e34da3d7c8430f5e217c449443d8342096481881f90c110b1e21e8a3f058d565e8929060858f0b1c89284b3138a4186693935d1a6e23bc67f868f0cd5381e38086891c0d28fe21e82c72b2e272c08590610966405c5168c3f1f2e318cacc805307fe509463c90e50afe21346d8838b0456186c7b2841f003219dc1658a3f02e1566621e810b058e418480b8d871752565cacc559d982a1e2aacdc68d0be952e64e5878b0e6e1d6c3218fc10cd616cc2d885af0cda31648e68a4920621c54a5c559990ca225444987fb108a1912acbc43d02160b1c830898f2b2b405c6a68d8716d22ea41ec92dd1026564e8888bc7167e49a441f913b1d72563e3f18894a4d3225c44987ef22750f6636083d8a15f1dd44888966a0c312cc73f9069139604f45168d4d187e2da427b877504561af47bb815b03e93bfe7bb834a887b12cc21e90611dfe49a40318c1306d242bc834958d87ca3a142b58dbf222e0f445b7887981fa21e2857d2690a96018c8578efeab0f0f949c9d4571d093bfe77f9269887a41d6a6b905d87ca41d277fc4b3087a41844eb89cb07ca563c75880630a96304c04b87fb015a0da42b584f71d0a36fc50483d110a6) (ReplayFast.packedGroup 6 0x33963fe849119ca223ab07cb3f176a2f1c550893b126e028c3f38365111e2e847cb8cd70706259c21488b8ac1b206c4a6503d8fce40f266fc96319be262aab2c9c51b623b2a895d3192256559269ec1891a794d8e9b188e8ac170aec85390caa8d307f4a345609967e44eab03ce23176d581651388df16d92f2e5e58992983f316475c8b3f1782307ab01c2d12bfe58062508d54abff32349138469068149f693e8774abf7331465a809325f257fc3a395fb185a355418984a511de449449755ffa5f2210c42289b920be323c1e088bd0e8e57ec4b6854d2bfb31d44d755fb996a027c3ff8865223957e64b689aeabef426c07055f58fca3162af8c3e72b3732d40ac4d6d9ada15829d0c8610a3e549297cd19500b946b625c9427182e07cc69b86b908da221c3ca93a0a2af0ba417288e6a26b224c44a94c9105e455a68cc05d1a3244d469f92929a33218c68c8893112a57ac3f3879f0f2620c432451578fce1e4a02ec43d0af60172894c6670d961daa703c11705ce37b22abd4bb0c91017621e840307ee0174422864d087a100c2ab83fd07d601741fb884510c6381c3ff86489c0f1d2488e4557887a100c1fb805d108644a202ed12500ba12dc1528557201e3b6427a84fb1c8e06122abc05d200e12dc97c405d896e381c3818d370ca6381c78984b70e060a9404f81f30aae1ae423681bb001201748ab959b0309455e25b8e070e060a9404f81f308da155c20e84c3087a100c0c383eb07fa409c3a4852d2359381e8928e069db720741a886089c0f10f41fe84030ffe381c44b8ba919e60a9425b87710e924182703c43d096e0a943808e071db634dc35c905182ae07ca76dc701087a12dc1528157194a509c69b8edb08da06ea703c7010aae10f425b82a522ae381c69b901308da0a948099051030a00240dd4e07854a12dc2ab870122ae10f41fb840307fa1ffc1f5866d1c0e1e2c39b864d023a2194acfcecd280a2e7c15e8e131e7d455e3348d370d72404a828c2a502ae07d22abc43d08060ff425b82a5082e10ec21c8f130aae1c048284f13896e0a94381809f03e9155e3ff889717422ea466b8cf312ce1dd44509156887b0a9421e84f52bde155cacf943f09e210dc21c88431e261af4380870317ae3442acfc5572bde10f427a84b7054a27744e2874909e210dc21c884303ea1af43818bd719a9155eaf7843d09ea105c65a809f0aae1ffcaf889dd2b3e2712af9c44b065d57c604f8cb52bde1ffc152843d082e13d42ab943f08723c4c35e8d110e0157be11c89e88aaf155c029884d1d09155e4218e84887b0a942ab8eb113ba27444e287492bde20ec421882f10823a1427b80e7088610f465a809f0ee22da468788612bd510f63a4815901fa19243b8886116de2da453c8e43296a19042d885af0b663ae462c8a47163610f286eca7921b923ce43088f2abdf155c4e28eb110c22774479c7491a5d20962378b3107a223cc4128884a35b0474431889317562e7c53c8a131c26337413083bb274e52d43208993016e1c5417486a1235957b602d831103761e543ee86691f8957ae3ff88948aaf44942ab55e98ffe33422abd43f1fbe12dc2698db10aae119c69b55459d32314c0b882010d8e2cfaaa1c38b2096186aa57c17902ee492ca50517585ca0ba48ba53e991762cfc5da53e78ec24fa28eac9b927cd45fe49995429f330c8421091d49c1f383c1158a6b187e2c945568d0f15ce186c30c838b070e224c44b85610aca1ec440e8421098a1efc733c5171ccd383e7078f991652318c5378ab1174216f41c583871126225c21388170f4a1efc7334f998c36186433b801b1f3215842b285110846388c958848b19ea0e2c7cb8ba11126225c40a87a30f7e1e4a7cccae715d22bac61f8f97152e343c2de838b070e225c67a881d06320c8c3f383212815383e20785170ac22b9c5728aeb187e3e5c6318dc71a1e089c1c5861b0c32224c0fc80190cee18b4318909d032a362a67ac01b084e1ec48ea4c6985de3ffa553cd3f1651291643f869b87d23faa0ccc11d0e8e0664293851b0a42263c4228865154e384c32085f91f320e8e1d1822b14d630fc5928b650c3619bc3b643a38ce619dc63441999c1e1d1c08e90d103fa07ec1d18a4522fe0e8caf58747023a43440fc81fb19ea0b9c95482e92bd2263c0fe869b03310e8e67a82e705d257acaf48747023a43440fc81fb0cc252bc1158a6514d630fc7098aad16ca578c3c183a30eda212c32186cb1cd533d6af595e9131e1d1c08e90d103fa07ecaa28cf5295e08ac5328a6b187e34945568ae7077651e44388e950f06212c75c54af931e1d1c0b686730cee05aca57876d1af22da402380391cc2178432a55ebabd2263c3a3811d21a207f40fd82e524a655145738ae515da30fc6e38cf30456097c3b6867319e957a63a3811d21a207e40fe81fb108a2194af482e507762ad455c8c3f18c629dc115861b04be19dc52255e990ca211408e8aa71b8e3494709825f274e0eecaf1864325520ba435194050ffe1fcc7354f99823a1d1c293851b131e21144328aa71c2619043218e490d2e16ec3b68f990f0539263338e23057250143f987e71dad2a9e5538b9f0f061f9c7664e0f823a1d1c707825e99eb04743a38249148a0eec4388865131e066415e869b909639241c541999d721e4c5e381990d36))) (q (q (ReplayFast.packedGroup 6 0x34fc679896712c615842b288130e871dc4338893f0a2e11fc3a18ac691133fccb3b888901be015c02e96792a5e59fc6bb8d26aa5b1d1c3b8911d16de2da442e8d3f1a1e54b2b3fc7470ee22dbc5b48d3f1a1e54b4b3ec7e72cf535de450882f12ce2fc45f78a6f1a7e33cc2b08d77044d54be35e87032a5e1ffc4178d10aa5f017435e87030ffe1dd45b78b691a7e343ca97567b90ba2252b3cc0df1fe64be426e56779fe6037c3a38ff301be2224b37c05d07f6015c6e880530ee22da47218b6f1a7e284c53c889f10a630e4a3c966f10fe1554a11811d0f3a07ecaf19091077559be02b805d1ba20fec44f8c3910a61dc45b18cdd1326234489355ed90fe21f444352078a36047412f4ff393d2015c06f805d0ca61ffca9e8ff2a0c316bc4734ff393860a9c380906101bf0a3406f87012b6632940fa81a7240e27a47f987970f32221c4978d370d1e110446789ce9fe7037c146870103ea32940d290850ca62224ad990a3240e57b43de805710c61ffc3268ff31bae05641fb851d112a2e7c66e96332cde5044468873713253fce3298701051a015c005817d005e40eca088ff307ee58ce28e87ff10c622545d08bab18c6284c9d3884120dd57b60d3870100ae221c69b89d9139e24bc450864d1082259c5f68d0f195e194aa5dc8630a3a21046578ba11756335c5098d3f25d6258c2ae893b08e611fc74a9091154237b4926c3b501620d8a903c0df0e0256cc146805713861d7c3c58c9d161a27a43298841195e42665d08cd712ce22847c440df851a222402b80df1bae481c84c81a50352069c007841d01a6085c1b690a302b2033c1fd88652bda493439b91250cd607d434694bb0c92182c3cc93dcabdb222414680df1bae481c84c81a5001e034c0ac83f72586428aae2c8610ffe4ee6420888ca40f0a349035357a24a56b293ec17f03e94936925909904fe06940d395c5001d481e21c8308a30f492c20e90dd89ae09fa06fd24d07ee037c86e90a300220a3402b920710ca57aca5d918717521ce439f811b022a33cc4ff927ca52357ac324524d81be4374851828d00ae219492690771d0a27140d3874503e61af4af48702a49b0a3406f815901fa43748518057230e481e38181f503e605f4a1d518790ca57ac5d58ba9142634fc67992a1229315842b280eb2771437606f90a307f63fc4961800b21ba3fcc3cb8554a1bb0b6c2aa4ff193b641da7f6c17b191935461158c3f15ce1594929929099271dd45b48d0f11e32194af548899aaa0a64a138c9326ad1bee70c8e228ddf571c44986bd175643740f94309a24a07d20ddc0570376015c071839b062635547c4892b1a3223ba0ddc0e313d237440dd87970f2a0e6c44f83131aaa22247f841bb85be0e6a02bc3f3196a12e4478834906960b4416982cf00ae038c14c942702b2375c0dd935680af0fcc65a84b906960b3c1688057051a375c0ac909901a6481a02bccb509720fcc478834b059e0b4c168834900ae461c33486fb0612003c06986ef125e1a3c7f6914886131bec33484b906960b4c1a4830500b60c240f8868f1aa215528c3ccb509720fcc478834906960b4416782d3030a06ec89281f08ddf11ac3ee841d0f360c44b3d41bb80b611a40dd86b90dde24bc69b88cf1399015e0a58057213211a40dd92270cd2419a478ccb507e623c425c924ca13332340f986fb030923c64789099230d4cd64508d26a30f0a94834509987e632d484c918702b20a9c9e0828ca30f461c1f98cb509720d24171909901fa375c28d8865266923c68c39099097232d41f9963302b2375c97c870103e601541a4834b08d20b3c18881bb2bda273c4785187897232d41f99186ac6758cc1535099897232d41f9918707e632d425c9677054e58cc84c8903001e034c1b496791906396c63a82d3073559e61679678acf70dbc26b84d3019e208c72d5679897232d41f9834aacef12e465a83f32cee05648c38902acef12e41f980d301be426c0075675834e3a12b39c43d221559c61f9834107a20b44481566f939e1c04153892d03ea230445f8184acdb08ac11380b7190159ae3e686a11da93d8e41e8f629593160c3698161159159a64e68972828713fc0a1841caccf1d24a7cc86329f24af2218c4310f7558262c285832c1131be8178c6f0b795996476866aacc72114707566180d6045c0c482e71415597e0af822a81e3388c74a8667238e1804078565dab9a51ea94bd29716dd596e4218262acb323041e05657861e1f744da56558dae1b6402e56539086225ab28d2930f25593e36c808323cf479c3b9564d8da605840ec4ceb8916020ca3d86c7031a33aab25c859105e223ab24ca85176d591e42195c6ac8b218cb17564385a23fccb20c79925dd58fe0c481d6a66b0eec6929334ac7b1b748d1495392a625caafac7f12be958ee3878962ac73128c6aa5637917e0f02b18c7fb2c6158d625a8348ac674be414656318dae3342b17c74919a158b64218cf1111d58ae024804307754b369668baaac531fec2479022ac4f0ba4194520b87760ee4174920aac4b45ac5d5561b8ac2586c57556238cf208aab10c2fd2c3f28043c9561d99de223ab0dcd0f2bd558668898894ac2f22f41e0561587ce0d12410c8951042177a5cec8431b6e1fec5ce482190422ea2700c8431c01584e188846308d20a0ab08ca571755) (ReplayFast.packedGroup 6 0x61416f874703d259ba16fc0df030a0fec0f48cc501a6024c02b828d1bae3fc44f482df087a4cc42ab81a703c226741b6836f083a34dc69388c50f364b0c475455783de032461b4553842250b40f7443d9fe24cc47f8843d249614349978ff0887b106420b85530aaa227c46289a712550b7e0c283fb13d2037c0498dd7051a07a466280d30112015c1b482df115e341216fce5b07a2226443f8fb708d611a49948d36830b061416f80df013e015c3ff843d1aee017221ec0df013e061421e82df0292055402b87ff03d225f44f385570a1a54a42a845578292055c04f87ff198a42ac44a8bab1a7e15842b2847308fe155a855c85310ca351e1b48e5a8aaf027c32c814902aa055c3ff8cc5011222542ab8ba90e6e33cc6a380eb01922b1428794ba92fb271427b84e509e23a142b590ab034e4ca433490128a133a142b581a703dd10f606f8157013e015c3ff8cc5087a25f41b48e511756284cb4185089a8f49b413f450981be33140ab843d12fa0db41b4818505be05240aa809f00ae07a46a38509192610ec93d4d479a8e355221ec43d20ed25f602b80df03d206140a4815502ae027c3ff8cc501a622bc4be8d551a8e57ec753c8971b8751ac5d44d479a32119c8934d19834e08440f7497d830a0b7c06f814902ae027c662808900c6015c284841b0986134c4be8d4708e611fc7118ea71d2922be21b839a85bf0b7c45780df02ae07a402b8cc501a6024c61bd12513390b7e45780df02ae59cc02b8149013e1ffc66280d3012626e427f839b05be1e5c3ca953b0a1a14744428e5a915f037c0ab967300ae027c3ff8cc506d222bcae089b8915f037c66280c906da0da402b81e9030a05240aa84ff083a22bc61b892d11de119c2368d1903dd30de45780df198a0db41b781e9117a30dc3cd48af81be331406481550292055cb39836903c20f8c35e8d75030b037c0a4815502ae07a466280d30126015c38081852c9622bc4e7899d06da032427f841d034e07bc8098467283526764ce8d26915f037c0c2864d029205540ab809f00ae1ffc0448cc500c621046e189dd13861df443095c517422eac5cf8ba319ae34fc66e8e3712c6259c975893b266a0da4a5d850d1a0a157420f84731c462edc457878d0b6222e42c185e2915f341420f893b0a1a15742398e23178a3a544578eb911ce16142d785e2a9770a0472d83d1034e3eda457c93b0a1a34142ae8993083e11cc3a88e95265a22bc75c53358ffe52ec3c696329b87193442080df03d21c0402b809f195e33fe5d0846599ae4cd44b341858c9a1c0406f814902aa055c04f80570ffe07a466280d30112024c02e84652a7a270c0c28841195e2e845d58cd7142634fc4b396830ac23ba4450850d125a396c1e888ef1f6d06164e18701030a34da4cec313073506164e1870111da23bc64e941119fe267427f89730d1e0612232c70108ca06bc0bb8d5504823a042218841195e2eac5cf8a131a7e384c66e96832d0e147cb4280cf0bee157423f967f023a54b431d85b10b5e26444c9893b1b855a1e4e19150acff5a1406785f72cfe1904a96c85310c254b2b42c7372d0959fe432967f0c825a163c5875713855a0e1a6836910ca146c08e83b888cb08c406481f70e021ffc76c81872d063554740846508d221041e88ecd023a2eac53c851b04c15a0e38087370eae270c3c5956b0d7234da0d7ced9048635540d7956aacff1cdc432811d2bd62eac5cf8a131c260ee4320834d2899592e14c8cc50126375c108942d1db22c44b0dc179207554b66418e5a9aef35dca96517f937245faa72c8650a36586a9f1c5fb0c2d3a9e5db8c931ba21b2c35f8ba11752199c66b8cf319661c3c3b84dd18ffe592ca6495eb10be3ae26a3c0ad0aca130c5748aeb152e343c6e884ec83d312dc02b80df012633140448a91094a351c0f481df196e135c6ae851b08e2156c5768cf315d6343c5748a9709da130c056809f00c6374470d89e89ba31ffca6495eb2c960cc4197885f21220afca724d5d9bae07ba6a3c36d07c2240c65b897d9d263edc72d40df80ae037c2388a91096e25f41fd967f1aba0a342758d470e8a1dc45b28c3f1aa215149f1943703ee22747534d518a3a356a6a3cd5d12fa1954b3f83fb00a6037c25b8a9100ae374427684eb098611c46a38dd700223aec39c873f0aca2b9c5768cd719e603ac3ba8be10d96199c6a8864712ce258441a894c9d7711c496d4d47851a056484281a50aca136c6a38aec9ba315241fd887f06ce3aea6aec97d2cfe0fec06f84a5096e2a4402b8dd10e8e32dc26a8d5d1872147c28d8ddf2d030f4c96888eb061d59fe4be89e8acef37444ec497d81be12dc2388fd12cee25f402b86530c9a59e64208caeacef4e6406f55df8bfa190431f86150e9a577aa97c8612b614a46ad788969d4f088c8928ea692fb037c548897d09d93fce41890f292fb037c25b80571522130c238856515ce2bac5768cd71a1e33cc3b887432a5e222442080e72146219494848898e86532444b889312c61f9c4be870f129a3ae45ef4743905e45bc44940df80ae037c02e8ff32cee4be444489b90e8659faa97d67f00b91d0e06f96771fe6015c02e92f9111226e4417874310ae224a3a1c82f17422eac5d48cd71a7e33cc4b389630ac2159440987430ee935de4178d11112e2e845d58ba919ae)) (q (ReplayFast.packedGroup 6 0x37a7b9cd7f08393b3e4768ede9d9315946a8caeb187335347c042db9aa20b6c61c94c307f135465758d4d00ae3e0406f4c3980ae037c61c907708a6263c0f44ced8e8a354261cc05701be0b6c087847f13f52dee0878e968fab55ac81d878a85b70fd444f8853083e037c11b83f500ae114c83b851d0972014c16d8d371a4e1f5446182d3021e2dec1a4854b0cb60274148903b119e1e2ca0890110e492dee46882e308d60cd41dd8887156e56cc4cecbfb1c59230e1a1834b08d63dca16dc0df046e0fd402b845320ee147435e8d750e0108de25c83f500ae014c2aa82d3068647b4767865b0e01037e6e6823701be0b6c44f89e9021a31e46e6805310a635ec43f879d05a61d5c461899d16f611c425a84a3187235542af8f290da6434a5bdcd7b05a637346be834b068606f40108eaa933b37344f48d7b05a6230c43f875710a604343809315097230e469b88d126a204e216dc23701be27a46e691151af60b4c43f82db1187018c7d7918885b7037c20f91151af60b4c43e82371b9a0b6c46184b91a320a441a192f1079624a66df841c85b708dc4ce848101be27a420f8d0518f237342078d7b10fa230c11a815f05b624a41e783c91fad24a616987bb00a627a44ce8d051b9a24a46768a4f187e08840fb84ed04fe10743c38b7a99db076435e8ab31983128c93f49299a0a54cc115802d14d203cc67480bf240a073a16dc8a1117a08ac5348a6b14da33a46a68bef2c9a07640e781391e5a1b1c01f8f34846b0b6c11a48c3a076230c4944235851609fc11a849c92531d743bc8928893b0a2c63d878a81bf08dc6e6805301be31e488a88531af621fc3ce849d1982267216dc3c9025a04ac7ed800f05b60e6a660c08108fe3baa4cec29720c51276040810d093a4c54822848502723ca45178ce92c99127623f8ec8873333b4a614237893a37346609311046e227c6bd887f05b61d149f9931307320e443818a9113394c46660925f8cb6014a11bcdcd24be373424e8cc1083e227c43f874527e61c0c989841d152234dc236877116ca30fc988839b06d227e40f881f302b608ac11b5311883a1c0c5488d3708ce0e54988531389ca53043b853118e061e5420e8a911a6e349c23588f50f6a0f4459e85f5254b01642e352638a06422224ecdcd1982014c88a8d7b10fe0b4c3a2865b23da12741a18cb724f5127624e9262a4f737347eb834506d21722931c3c506020e6cb2f8fdaa3db12e4ac44cc19b9a037c44f8dcd1af60b4c7198ae31a460e6c1b38fa081f71b5c66040f781ee002c07d4abb8ffa2aea8ebc1132bbd21a62c28868a2ef561427b47678ece13da5b9cb7309f5187e4dc861ea24f1d4499b5119850a4d2a64bc8c7192d154e1428552835f0a740d751159b9a227a44ec28d1139419e1469436975f01345d75019a6622762793c07b1e4d3feeab487249fe355fc4e54fd38f5a4452751c4b51d453e664e795409e6f0a44a0941e583ca50326bbc45b23d90e3e1c792669a3300349884cc99e6e3f7a603c7ef180d2efe5df89de986f0a1468c4c3190ca54b260dc29d2aa9269e3fd926292fb0a148eb4927821a52d2462c6692ab5192e3fe95128aaf1d4488c446f8a52192a06cc28701b110f622d8fd2878f043c952436f8a3e45da1b6c74720310cb61fc8ff086271e947cc42df937e573a014cb3d005108e611a8cc883d3272c98941bb93b6099a0c2c02f20cd054e2c287f90bcd037e4f480df131e0a4c83140df80ae1954041818508e227a406f86d900a60f8444f887f0e8a1db45b78a5703ae061cb2682b316c633745b48e611a7e2a745b28cd7187e310c43e8d7b10a615640f482391a5210d43db88bd097654cc0dd845b028a054c60d42398e8a23442308e2d1316221c20e85190d264cb427f41e9810611c4b2686d923420acc3ce89271ff625642af8c310a323bc47118abd176e29ec45c82cd12ce0cb43f68e7281bf061423889e907c2227c43f874500ae195436c80832086037c3b98b6f14ae075c0f48d290caa27a40c3887f0e8a1b643b98b6f1a7e0b7c6b1823885bf21fc35482398abe30e41438cac83d3015c32a808308e227a436c887f0e8a1dcc5b78a5703ae061c0ec8b691cc234fc5b28cd701c635ec3ce805307c2228421a87b7117a12ec1cd845b069a0f245a6855f12c23cb461c82870ec61a4c0f4858302ce17842d98eae83d31d148e680a30fda593a0c2c3e1113e35ec4f4865500ae061469b892b0d021edc46288bd0e0e1ab40f480e307360f1c1e2846f1aa907a632a89e90db221fc3a2876b16de34fc1f081bb025215e4682932902a654ca0ddc239187246120c2cd7b0f3a27a443f874510a6015c32a86d900a6234406f876d16c633740c28239187238b20c2c0830db21d143b68b6f14ae0acc5b18cdd16d239847218a9d16ca318c2bc848b234259340eb8e2d1316113c2898ef11c462af453d82cd065a1fb47058793007e203483740df91a227a443f874510a6195436c80832086122c3b98b6f16c6295c66e81d71c5a061c28693d118720a1c9f7876280af015c06f8093198a07a40c283fb05be0174b3b81bb13d21d1c3b88b6319ba30b444f831310a630e443f892b11a238b20ddc18513d206141fd82df00ba0db408e851b113e214c0dd834d1c8106ee06f8093198a034c0c283fb05be07a445781ba86db) (ReplayFast.packedGroup 6 0x22266b1827e8f5f130c20d828f09ca28ec02987af09ce401c4218b8100c60204b1984b70e0607d40ad822b14d630fc5368d0f16ca2fbc4448770ac67210c3fe8b83112e51149718ba90d8233cc96f56278e8a218469755fb82ea4dc23d7c41b0f5e36a28fac45111cd1ebe2598a3b00a6139420c828f09d22e048fa806302b61ebc0fa51f5908608ac5358d4d155a343c7c0813d070e224c1f280fd069a30c23d7c4e51476014c35e95fb0e0647d47c08a2d1b0e30fc7cb8cd717521ebc27451f584c60f9442194450eea2f5c8fa8b64abf7139451d805309ae14d414795fb1f0204f413180fd21ae09faafdcb8309d1559635e81f49477106c51d8da8a9470cf474a536985ca235c294936921f1505ea0b8966947728ec27452c5945a35346c38c6316d22ea430c87710eea49a43868c678d821b3459f4a3b89ca28ec26b853508320a3c63383a30e6e09fc07e813d294628b4429886119ae559449a956c874721143b883a316ca2da461f8f9719ae343c115838b084e3a82633c4e51476135c29a828f18ce2e0c09e80fd04fe3e0486bc4b307ca416c4f084d5133244225c1cd4d16d22e0a51dc4e50a6a130c14790d7002213a442195fb09660ffc2bf89db13921d143b883a316ca30fc6318cd70456089c30c95e512ce02dc10788a714ba28ec0b850d789d2139407b84d70a6a0a3c42195fb09660ffc2bf84d51392435c07e934ea1af09fc0f78737034a1dc40078b65019e318c86b50af908628b45178d4d187e3e5c66b8f4516d208ac1c3838b215e4bfc8cf8f9f0eea4b1400c8e1cabf7139442184d70a6a130c1478c67096e276c2bf83ed20923e045168c3f1f2e318c1158227205a0e2c30d8619057619dc38a81711a8732c41074c67abce04f463380fd1a862abaaf3c843145a353461f8f9719ae2da411582270716259c3ba87710e220aec360864698cf210c1c582bd05760e1c0a0813d00ce020407e80b104fe27fc39b8afd0ee20e8c2c98c66abbf2abc5568d8714da33cc5f6945d04561dd47cf896708563872ae7c5f90bfa313a185c841061556ee74b8ddd2bd5528e420884daa8e04f22cfc8411a5d0b763348053001205f42cf82dd0f2a171ca514843909a210c02955898812098aac2cba703e955a6026813096ab19a45aa471b961a1c6c5aac1a920251b7e43184b70ffa22545d18f451756284c2818ba118c619442618471021e04ec761806700e6020432288410c32186c2fc85fd0bf627fc62991a316aa2b1433786df114e235448d471d8dea1c743c551ffa406275c131840923fe378a901c861108631a6449887986d62eaa347c61b10022ec463f8c69065d078615481e118f21a3c53881ef207630543bb809d10f212cc7f84879809a03f40298063043a029c098914302fa04ec1f68691145a480c4508cd7109a259a347c1e118f2277c02980630552069c0ef81a51fe215fc10e83ed07f2401c0878131109a04ec13f8a2d14561cdc81d875f1f2e384c9b9866d10e63cfa0f0c063055207844e589dd0efa09fc53880fd10f236148a541e180c60aa40f08a7103de40ec3af8c1501fa55a4259854b1db21a3c09d8d272ae7361c3fd8ba91bf555a6031813b1b0e2ea48a584b72aba3b620f0c2a90352069c0ef81a503b6078443c857f1d0a401c20488432ad219144fc85f1025609fc81d875f0eee1a4443088a11f7a336666c8966aad3210c031865d014e1ffc5868011004e52a43c58861207622343488ba1175622847cb8cd70a06257c1c3813b127624dc0588109290f55cc1b24ff193be56ea43cc0630552069c7429007108621e4ab48865021e556243cc77d1fe209fc43c8baaa4fb19ac60a927ca7db107410b8c130431033632282a9096607cc0d39585200e07d4b3a81a52b664fb4066878b13be272c4ee886122c62e8461f8f9718c6335c335817f909a056c336817f02f205f420e800f079608a47cf861b04ee521ca4540cd909a069481d875f04da09cc0bf81790d1a05f4ade80f7001e21844498ba11f2e318c066944da89a18629f6c2a9096607ccb3a884d2b1255a463c886527da224aac4c2a9096607ccb3a884d13be272c430916317423e5c6318ad3003a186aac2c2a9096655fe0fa95b30d1219aaa42d485041d4fb65d5850317423e5c14b93ed2afe043c09d9581002a579c156557f97423e5c98a8845230255a629f83e50966378aaadc7fd22d14fb628193b180e205025a7c65d0bf21b7c6998b4e8ef340ec3bc93ec875f1b6c3ba8b691a1e2dbc54e87fd00fa12449d88895075e0cbaaaac53b08360a3caa0c1a72a59476e8ed876caa77131c1dc48fb91f6333aa96ca710502030c10d55298b7a08ac7878a2d1f2e0e2c7fb82bb256154362de8227045607f4a86510d85524432a89c10d00fe3ca409c816117b153060e981d90072068aa1fc37f0c3550de1a7850f0771504e59f93e917860ae4b1388e8a81b22f4693535185d21fac197534b90724cde2fd8618a66b2904711903308f2113c0e753318e7e1b0c3b65313945a3e02988cd57199d4a6e2d9806f1415481670591898ea6434e3a68b3e9f5f100c02e9001287d037e23f856523823fda00fc0df13d20b6c20f80df003e120494d8654803f0fec00f900105262e1a06fc2db01be3ebc0af8c39845630e45354faf9f5e13da808c7390ee13ebe16d84811d92)))) (q (q (q (ReplayFast.packedGroup 6 0x135436f84c30d1e014c0f083ed01ee07d4087817d09be5134007468f805e0a3c29a817f09ae09fc81d866d182a053c20d8e85108608642b986df10c2452c8ff912b174202040398f9718c619141c3838b287e2c5c34746df82fe00bc20d8419051e1b7a10cc17f005e14d420d8419051e0b7410c86df8ebe461a16ec4b713ba15fa10cc14f02fe139c01785350986106c20c828f043241dc2bf84d709aa210c23884b304fe07bc39b903b182a061c0d281df03ba4f6c08784df0f5e03dc30c86df0c3617dc2c080cf001e0b74019808110020adc55447af90e6043c02986450ffa020492393692259137e5948b230a062ac4237813b0716460c03392a8843305fc017841b0832277c3d7821909663a1426a8c3122c62e847cb8fcb15a508666f387af005e277c0a7817f0a6a0a3c8a58ba31e8a2e7c7098bab0a062e846318861034a10643be827f09be0864a5d8471021e2d3a6f3c17f0a6a0a3c6f347af805e277c0bf8535051e379c031814f02fe00bc29a84c308361064147818703be135c74284d504fe210c8ff8c312076224c609854b0cda2e845d58b9f015a155c7cb8cd70a060e1c7cf813b167e043c551914110120d920a7c02f0f5e1df40bf8535051e053c6f3c4d703dd053e274802f0f5e30543af903b0a6a0a3c0a790770afe210c25981dd0eee27a4329864d2b8a2e846318cd70c323b4430d414f8f5e09b40c384e9005e30543af903b02fe0a3c1fb8403108621846f384b70c9a13547de8ba118c6557430c81f50bee33140a780ce9bcf100c1fb884307d60ff43fe8de7173e2e8c23788610ca6155c5f347af851e14d486e817f89ae00bc60a802f051e05fc70887af0c99384681d82731c2d1ebe0bf8121198a375c09480fd0a6a0a3c53881a90f5e07d40be866a8f5f106c742900709b200bc29a84c3096612dc2bb89050f5e27a20bfc02f0a6a0a3c0bf903b287629c258bc8430bfa18645948c6315622e841c58323112d1a3e03180cd0b26019c708417f88363a14803884301fa00bc147866d0d1e277c2bb89cb13ba21848b18ba117562e7c61f8f9718c6335c281838b1f3e04ec00a806303e607d40c381a504e605f400780ad02fe19142ab8069189d05fe67f817e8d1f00bc29a828f0d1e2c5c3448e4983c207d258bc02f0a6a0a3c3c5827303c207ca347c66d08363a14273900701fa00bc23884b3096e2c5c0ad868929521a3c430914b17422eac5cf8ba318c6140c7098f45169d1a3e421805318f2020409d8a2d145e30fc6318cd7152e3d1411486191f3e02dc3474b17883612cc25b900701fa00bc724813b0102191458b8c789c93106c74284b3096e11c43368669200e210c26c802f0a6a0a3c5168a2f1b0e318c54b8f4517523924538878b120a2c348a586190bf231e42fe80810d1d39260178535051e09cc0f081ec9c2f04846eb8cc502fa07b25a7c7fd0276020432288410c3618642fc85fb234619bc5a786970ea2190a67fc8410c32186c09d85870b0601a42ab95ce962f12cc51dc7fd06151ebe420886511262e845cf8f9719ae384c66e8abb2256259c3a88cfe805f106c0178da88e67210c0298387069a27243a2876b16ca2da45b18c6319ae390c66e861b0b023922178c353129900be3d785350986106c14784d71d0a401c26a802f0e66385c0d282f102520fac88483d104fe3edc86b42f1851e14d426b84c30f5e106c7429007005e1ccc178827f0e6e210c432916317422e7c5d48c3f1f2e318c66b8e1319ba33cca4e876b14760e2c15b82bb09660ff477f4a3b8dae37dc4218963233e460c51d811b1b1227fc5e38afd0e26164c309864885e3210c07e8dd7002221948b18ba117562e7c5d48c3f1f2e335c5098e1319ba33cc8c1919f12ce258c51d876b0e8a1cfc39c8b79167e199c5f089ff129a0bc48f74a3b9086259c4538a3b0e7238741154a3b9086259c4538df712c6460c320864310321c4c58b8e1d1475385e4218d5d14e207bc008873701fa04a4432916317422e7c5d48c3f1f2e335c7098cdd19e6460c8cf896712c637dc3208643293a229c40c87131c2e2c5c51dccff14751cce8cb87af0a6a3ebc01784d90836401c7428403051e15fc3998b651792195436b93cf0ed6234439b8745199d1cce0f181dd0352014c399884318c6335c30d86191da219aa8cbc28f0a6a1ebc26b84031f5e15fc259841b1d0a014c803802f108629c439b86550dae20043b58b0f16ca2d9c0378c631e8a3ab483788d9279d3ebe20d900700a63a143d7802f1086135426189c912d61d143b58b6516d22d8c7cb8c6319ae390c66e861b0b0237dc42189671c9322844e480530806210c1c582b719fe04a488487bb1af533fe4218387233e3e7c43991970a520e945bc8ac10b7716ec321402f8f5e106401789db1f5d00be89287af096e106c8038e85108600bc4e2857910ca33fc4494b5587163fdc11482bb1b1528ee4a68be1111329841078228805f12dc147841916aa00bc20d90071d0a210c26b87af0a6a130c3a2886111262e845d58b9f17523e5c66b8a131c2633cc7cf896712c64bac3b588890ce2218442180fd0252375c32086431d86460c0088697265a39244588b16805f106c80384b71d0a210c26b87af0a6a106414783fd196a15fc4e2874510c2224c5d48cf30ed61af45aa81f51ac609fc6eb802f0695) (ReplayFast.packedGroup 6 0x53c0178651051e0a040ab877d0afd0356326814f005e194414780d52412159c64681f302f205d46eb866b29424ca43b045678126331c66240d5829e030c1d5802f0ca20a3c06a856700c6024c04f8cc5011232d426f8dd70dae25ac0d3841d083e260c5d08ba3175230fc71b8cf3228a17943b585af0e6e1ce413f94b32841260e47883eb27b6594c1b4496b8dae07bc14080c90e6e1dac5b48d0f11e20fac2bc910913c2266206ac0d501c206940928fd88acf0a3c2b381591bae004407e86490dae0eac3fd814f005e38fc0618e5117422e7c5d18ba91f2e335c7098e3719e6574c3b587370e7225acaa08e8492d71b5c421918312ce467c7e98bc7228a309401e8d888acf030c0a783ab051e0ff41fb83eb0ffa210c432888d17422e8c5d48c3f1f2e335c71b8cf32306467c0a686490dae1daca37873704fe07dc5aa414f8ace0a3c0178651200225ac4c180c3051e00bc328900112d608640ac944f075614342a1853f029e210443189e102fe41da0a7c8630c9a039c32487450dae210c0a7496ba002107c29f83ab0a86218c28680c300c6027c65a84df2bd62eac5cf8ba9153a337467990f912d619343a28e2d13224df446a89391583388c894496b8756137c65a80630a7e150c43180c3013e57ac5d58a9d21f22e8466b8ba312d613c48004983ab6649f24b5c843158232f446982e90b6a2d1a10cc121198a08621d5c96b0a8614fc1d589e892d71954017865108060a3c2bf89c913be0eac094896b00a6030c44c874522122cc43b582e316ca2d8c66b82771306061c0d385571d0a210c5bb886d11a616c43f48b44930707bc99480c9198a07ca1d5c0c300a600bc328896b08060a3c1d588430caa1d143b58b6916c62d9c7218e6119ba3d144c1850d0a522d3c74281a7170a2004a3790730636161c03d85e6970b32d41a58c8d03e62d6e34181849307030c1d5874510e625ac029876b16c633749be8b650caa211c71688d311ae39cc4c18e23169e107c8004b4f805e19441478b179b5208e40f581a728ee35721d5c0c300a625ac32a87450ed62d945b48b6318c633741d54a5991ae32f21d5ce4310e61d1430c861b2bca3d942fd85830b0e473478c8f171e7e046c1d590810fd22e121bdc053080621cc0bfc02f0ca20a3c1bd857f0a1a400421c843b083e05fc52c8893169e2ea40fa8cf30d7a46e252cc0c312d61d140a7417f8186507401786511e2605fc7cb8c630716460c30d8f65003a160c52c417f96ca2fdc0bf4a59987e318c66b95e512ce22e45d68bb514b23a64107817104511cce5cf8ba919ba33cc0bf437b818600bc1bd81a7083a107c39989db11262e845cf8f9718c6335c709838b2306186c7cf89670f62007433a88b9175a2ed44f58d3315f6046cae985928e671d1406189e112d650743b58b651f2e335c6fb873312cd0dee061802f0ca20a3c2b5850b0872323476c80931bae4ca20beca592915053e3b58b65268e2d6a061c02f0ca20a3c0a7817d13aa27444df826310c6030c58b84f9108a224c5d48cf3169e4d5464681f319fe1af4800856f04323d040bd815901f202fc3b5873706f538460598ebe9bcf1cec38989909a9f20644a54cff829e05f44ea89d1137e098c0618b1709f22d3c0178651051e32340f986830cd61aa4140952d271d331e1088d5c98631b0433347af8352069c3d7841c969f218c4228893175233cc5d18e371756284c54e8b9f00c6027c6628cb509be365c87c86d7015a179c2f281530b0e160c5a7852323b52d3eb159015262e0ed47638efb0b5e18ac88d8b4a962f05f44df814f0e8a2754131886313a258c432480c3a6aa030a569c745021e3e0494e8a2a95533e046a791b88f5f2e9cad640c382fa15ac06144df8ffa1fec2a540c389f60a3c26f828114e2030c017821a89bf05f44ea82630e6e043c26f45359db207cc807817902ee003c335841d27de3f1a26fc17d13aa098c4df886313a2053c0178651051e04f46a68d8716d22ea43b988950d7a1b5c3fe91fa82fb05f426f802f0ca214d427d828f200e069c0a7952d0e6e1a3c35e86a90eda19ac5b786830a06323436fc06302811a3e76c81f302b6018c1159057028114d62b3817c81eb21147014021804203d226fc02f0ca20a3c2b384fb200e069c26f952d0ec219ac828868302ae323226fc28f005e19442b39007034e13d427d814f2a5a137c663901289bf19a46b1421984e23fb46eb417f8e8a38b43b588d10d7a1b5c496414f829e275c0bec28f2401053e0be817f207605342b3814e82ff05f44eb802f0ca20a3c37a90070a76069c8718157194905f64eb802f0ca20a3c60a84fb200e13e429d81a721c607cc80781e1043600340bf958902f905fe0178651051e05fc60a89d720761d7c80381a703e6018c29d90e307ca0ffc066810f1c8e55cc09d40cd8dfe152c066417f851e00bc80384fb0a7655020bec0a718f1053e147934c805f13a410c857b029e05fc0178535051e05f425b870109ae09fc81d955d1c9105f610c86df029e05fc01785350836106414784d71d0a09fc0f788430e6e30540c3817d2b7a0f944309163021e2e845d58b9f1f2e318c66b85031c26460c1c588371f3e04ec321864100c6005401e80cd19fe2c720bec53502fe0a3c26b81ef034a061c017827f182a40ec0a7841b1d0a210c27382190ae6)) (q (ReplayFast.packedGroup 6 0x1196061802f0ca203341f6905b13be27241478089065a11946d481a70af603f4095812d02761d140078d4d201e2da47fc457b819a0fb4147802f0ca214fc6d481a720b6277c4e48c37265214d2232d0af02810336029808901860cb40178651051e03342a189c90afe0ffc232857b0b7613ccaf381408b77210c20e8443021e04ec5168f9718c6335c817902d106e18644b18e230e262f8c4a6457b805e19440668543051e27242bf83ff0112030c03180810af6142c5d387408af700bc32880cd0a860a3c4e4857f07fe0224040806308725612232c02f0ca203342a1828f139215fc1ff8089047210e423280631d5207d211cc75f051e00bc061850b04725672232c28f011203344e4802f0ca2150c19680c308721194516814088cb014c3af8cd72ada305449a89051db10336044805301860cb40178651051e11941ff857b1fe20334ade850d083e16ec51686df1ec116ee86788431f2e318c66b9183071620dc30d919f1f3e00741658a7b15e227ac699886f020e449a2bdc08900a6030c421832d005e1944147857b215e412409e8141020e018c2028b650eea428435e856e880b30fc6318cd70456186c8cf8967085610122bdc0c308ca210c2bd86bd0e8a1dac5b28b6919ae390c4b585bb182525ae061857b0d7a11943a2876b16d2390c5b28cd710861ebc2ddc4f300a6030c196802f2002107406a844316e603f465e886f0b751ebe1ff802f0ca20a3c9048f41191a40040ba800f04622ebc0f7457b88ca0224196802f0ca20a3c3a080631eee40922b7c7af03e51196061808900a60cb42b78465005e1944147857b0d821b344b58f84930704f4a2e833c92d7210c5b28b6f187e3e5c6318503205a186409e814128ba041c080833d00c63ee45e391c70e8115ee061808900a615ec2b7474183ea07cc0bb8733834e10722bdc10f10e61d143b58b6516de2da45b18f970a06284c7218cdd205a04ecac08ec300ce0c6a2b7c08900a6030c421941d021e21cc63c8081027628b45158f9718c63494709902d0c3618647b28ec30b0617e479f8ac50ea22cfa232c08901860cb460a80530d7a2e9c421941d10020204863858708ca28b454a813b21f2365ca5144659086020440090c70b0e1614a0e8f9718c640b430c84650af62dbc3b5873b0add15ee2818a9d027643e4a51456f8b0602044008741279631fc562810721f248fc09d446582020d44301813b212228ac6a68d2516d20ecc1db89890ed50cb6892832d2002276c01786510e150cb604489db005e1944147857f07fe0cb421d8d270d7a1c04381808121690cb6017865113b60a3c2bf83ff01120cb40618843083a142c0d391251f7e3b6411881ef01fa04ec2328a2c829f1c0407dc78b2c363b62044c02f0ca20a3c04480fb029e100c4ed857e829f022402b896b029e030c421802f0ade142c21c8caf1e2515be044896b0af600bc328828f0ade027c399496b8af6053c0448057018600bc328828f196a07d421c850a8adf02242bd802f0ca20a3c2b7873383e606a40d39357083915be04480570af6030c0a7802f0ca2018c2b7850b0e1710ec693456f8ffe2eac54e8ba119ae022402b856f0186210c4ee89c51f3e4bac4b383ab0d961afc5128d33167e2b445d689972882125c2239289117115be2bd80fb0112015c061814f108600bc328828f02520fac2bc82dd138a142c21c8437082e3c4c76c81f50ade06946628cb5015a4f6c44b834d17422ea43a28f9719ae33cc1c18f9f12c61dac15e86cb0d7e2184b07457b811244922b7c7ff196a2f5a1d5c84310c60dee4498219975233cc8dc417fa966186a07dc14f0186022402b8843005e194428685430a7e15ec38580fb1a4e1c0c1bd884310c61ccc44940fb829e030c2bd854301120eac0d2828f005e194480082190a7e015c42189db0ade218c0bf80e10e8a03ec0ac470b887640022bdc089005e194429f854300ae030c42189e913ba159e431909911250eae8008439075503ee29f854310e6030c800841f0a1a022402b884300c6027c65a85670ffe3b345d08bab173e2ea466b8a9d19ba33cc716876b01f60b94af94567829e030c2a1853f0112015c4218053080605fa1d5c28f005e194404491251db1053e9cb8b4e81ab30dc6d440898112053c04f86d70756137c06a80c31082344223dcc8d02f205d43358dd708df1d84a50414f81aa030c04483ab1082053c0178651051e159c23d83fd07d615ec3fe8e5117422e8c5d48c3f1f2e318c66b8cf312c6259c45288a7162e24d42859183205e0e2c30c843905761c4c64681f51306061c35e846f0ed61cdc482447b851e00bc32880c30ace053c5a7850b087207d435e8c8d034a10dc20b80d5075602242bf89e1108211ec094834b0ffa4f6c385889688f710dc20f834b10821ff47288ba1174630fc7cb8c6319ae3d148c1902f106e0e2c30c919f2ada0aec3898983129a11ec5ee892111ba289a2b3c0d501120eac0178651051e3a140d381f30cb22e9a044c14f005e1944147808912d615fc2b38e850f0a069c652498391964ac4114496b87ee159e0178651011256d4147802f0ca256cc061927d0a1502262b381a7030e0eac04f80931bae137c65a8089198a030c06a8841029e00bc328828f02ae15fc4c189cb0efa2e7c5d188610aae09fc5f380c908de52ea2b3c0931bae) (ReplayFast.packedGroup 6 0x272c0bf875b01a905fe3c5865d0e4103564e58043262a00bc086808102720aa487583ed0ffe28bc54b866b193a1974b1b8d971396010c98a802f021a020409c8d8717520aa487583ed0ffe52b45158e131b8e28b47cb8c3f200e4c6422194b9009b2174a554043805e04340408139145e2a5c5158e131b8e28b47cb89cb0552010c02690eb019a014c192889b26e630543c587370eb64ddc335866d01aa401c2b98db9088620046cb8e232bc63c54438879281ab00bc6d8856d1189033615490eb0113102427c404d808600bc08680810272361c5d48a2b1c26371c154804d0ffe2194a788ecd0e0220ec41794b8809b00bc0868081027228b46318f97187e28ac029832526e6210c2de934b205a186c82480a9045642442c385831b16023c0cb929a80873054017810d010204e45178a97145634945168c631f2e30fc154804321d63274390865d11360c949b985bd2696013428685371b6215b48bf841f100243e47118e950f2621c4905404d8eb6272c15493ad16fa26d2021c02f021a020409c8d87175228b46318c3f0552022402685270086014c19288430c36160ca94404d805e043404081391b0e2ea45158dc7145a318c7cb8c3f0552033412e8223009a1d4c3a684b729e2023a066c02f021a020409c8d87175228bc54b82a903f607e40fe80cd08e212dc40094f126c20c92066c02f021a020409c8d87175228ac6e38a2d18c63e5c61f82a90d1e08ac0c3825f0ea6023c021d4f10085023e0298325108640b40bf4089805e043404081391b0e2ea44e582a90a6e36c432888c501121cd40294089a9e2565a026c2570446061c976404393960aa425b82dd22a21024742402f851e00bc3288089019a03541968239009a272c3af878b2aaa107421c8ed903522c3432e804d0a860a3c01786510472272c3af80d5065a555474280cd083a10e476c81a503ea010c044857f081210dc21d89f90be204ac0f087bb019231d4b2b8fba809b08e4196802f0ca20a3c02680630a7501360668089009a218c021808f0187043cadd408f811201340878239019a02240268863018619146c28fbc809b08e4021832d005e1944147853f009a14ec03189f9011e142c1b4812b07be41e43be94ba8a7707ccad981a724fa1072026c089008602040268e850a17022411c8043019a00bc32891fe809b010c1968089005e194414781a7009a08740f9404d851e00bc328832d0ade035429d81a7201e003c0268fd88473035404480c3019a010c196802f0ca20a3c2b38b810a1602b42b789f90ffe42dc8af82390d23271456a456f83e656ac399450b8a16033406180d50112010c2b381411a9a2da43b886951b0e2ea4a648a2f152e28b466b8c3f0456089c3a186730e2215bc3338bc7167e10442678a411d722ed44b08f230fce43ec659456f8a16033406180d50112010c2b381411a9a2da43b886951b0e2ea4a648a2d19ae2e04196802f0ca21c441078a5d14c6298451386cd226a214c11c913b298d159e0448043065a00bc328828f00c602042b7450b81aa0224196802f0ca20a3c3ba8b6516de30fc281814100c64ccc0fa423990c20332021c28f04720ab42b389dd0a1602240218063183241a22b3c0890a16152c03190b7051e08e415680d5005e15ac74281a70efa54b2285c239065a00bc328828f2cea07ca11cc32d005e1944147823903e607d40d481a71722107211cc08901aa030c42180cd008600bc32880631702142c4ee856701aa033404480c300c62e0428589dd065a00bc328870b0471142e04480cd0186018c421804309be225c162cbab0a063a32021c32d01aa033404480c3005e1944147853f07ca15fc43788430a1610e421d81f51db2018c609854b030e06a45c080ad02562efc4ee89cb17422eac5cf8ba309be3e5c66b85031c6e0e2c1c3919f1f3e04ec1a682c50086178c2c0866b0f021a42162d1410aae20245e38d89003a0b148e685e290df0f9429f886e92d727fca66486f9d0a36fc82e8c130f5f04ac1b483d08b7737dc165457b80ea00742f34535803a0e2a284d63b0ed5035606a832d819a0cb4044446598263232196cc150cbe2e9a06ad39724120a3c01786510e8202240668ed902f20c3481d80d50cbe152a06ac02f051e194476c81790cd613dc04480cd051e00bc328900f04fa003c76c8177083a30dc0958409220a0c3410881792076030c7c98d5713c2035487f427d8e82003413e430d96d63b6213ec04d0a69035618687951f89033606684f7005e194414780cd07f20eb44ef832d0ad63a140d3827d16ca035461f8063249208aa13ec7710eea428439b86bd04f9035606683f9051e00bc3288089075a2d945b78c3f0a06089c09c81f701fa1422066c02f0ca20a3c066846500c603546d4857b034e04ac09691d881ab022406a846500c6030c0178651019a0fb482d89df13920a3c29f8843065a42bc28595df027a105c21c838701fa32341a681a527b5035602980c3005e194406683ed20b6277c4e4828f10860cb406a850b083e10e42dd86bd0eea2d9461f8c6319ae08ac113861b0c32467c7cf956d003605c405b893b1a8516ee0fa8ed90a96061c8508b6516c630fc6318cd70aae430206ac0cd0a7e00bc328828f0b761d04609812b01a916ee06683ed051e00bc328853f1b52069c82d89c913be4ca40958c130f5d))) (q (q (ReplayFast.packedGroup 6 0x14b4ab381e1057e32d425983f7160e1e4c333883b0fde14ac5d08bab14f210f42df85891f961eca328ca01154a15ac1de859180920bea2b5c0b906c514ae41d9504887b00bc08e852d0eae011c12f42bf823a14b443087570ffa381c6f68e5105d20b945d58b9f1426384c66e83b90c8619049be95671322206405c8363153e2c0420a8b5d16da16fc15f858d180d0786430802f0eae04cc021805d10860784296811d112653e47af8bab173e235446988d71426384c66e83b90776190c32089912c561c4c55d82e306a204cc017804300ba12cc1fe8cb506820bec8e882b715122c545a08edb0b1e301a0f0c0430266210c430802f0eae01740f08d2f10c2210c3fe888d1742194c326817b10c21ff44468b9f19ba2e8466b8757087a264cab38a58887b21843fe888d1742335c295843d0cc232f221ec8610ffa22345d18f451c6e2e8466b896325d632f449c91cd0d8a2ec40d585e483c3010c1f58133054a00bc2598cb503c23f3c82c857f2b22374a0f0c043196a12cc099884310c200bc02e82a513c21e14329864d03e61fec0c3888d17422e7c6318cd70aae30247568cbd0b62234c17a8b4482f716144244133805e010c02e865102f6078409983f7080604743ab87fd10c614b470388951bda2eac5cf82e91426384c66e83b9096e3b04320956713220d4438987fd12962f745ae8b6d144e22a42c88bf4826713ec48781e10ca200bc0bd852d21c2010c02e82a50ad613d427c90071892110c0998801087a018c3ab811d0e6621cc6fd8bab173e2a745098e1319ba365c76086411322388c3898be31a9d10f60178043054a43840bd890f200e15ac27a886e8267027c099843c921f07840bd802f0086017415290e31d62275c3fe944a83c3438402182a507fa243c0f084fb200e2e1423492be921f010c65a83fd02f64384152802f13ae15fc27d84f5200e21be21e8c49026704cc99c815883c300bc021805d131e1fec0bd865110c62254328802f008659543a48cd282f74384328802f008650f475889d70e9213a4437890f03c2595451d817b19a622320bdca3b008650f44eb802f03c2595443790e109d219443a48eb115a203f448180110cb205ec0c3877316de2da453c8e4304b21904a5a8715016e203c2d98b1c82f7010c65a802f00ba0a9464681f302f647cc7ef841d0d563702568c04307d60a94af886592bed28ee0178043287a3ac4430865083c343840178043287a3ac4274886f121e32d432889d70e92192483a88450ee22da468781e0921f010c65a83eb005e0174152864b1b7e562c20e486f805e010ca1e8eb100ba1ff432889d70e9213e4347864910c25954668484d954a2f8a399c02f008657ba385c92112361b3445d465180860a94875870b080600bc02e83fd0ffa0fac1fb89bf0ca21c74335864d0ca61a4c422811d10ca3b345d08bab173e2e8c6318a131c2638dc756861b1ec60b9c9d3946f0cde3cfc129929a8e17010c201802f00ba0ff43fe944b07d5194602182a521d6100c017805d07fa1ff41f583f70e6e19442f896550c921a3e4228d128ca31cdc02182a521d6100c017805d07fa1ff41f583f70eb60474432864d0ca619ac422866d2b3d17c63a3886519a116de4228d108adb1d1c668456798ea36e2285c84312c5010e0178043215200bc3a38042896f0d4c42c83b8892f585c1e088ef18ea57e2196c13d028201cc89e4325820a03fc62942df938a4ae216ec7e72b450aa646882de85371cb4688428f8e8e21946974239acb236c2026c04d119d023e59880c507a501363da8624808700bc14d80430c8a00bc086808f009a28ecaca404d805e08e47878d87175228b47cb8c3f011e010c322900709f2110c63c87fd108a4c64a5688911fee0132047c4b7005e023c15489cb2b2d08e604789cb055200bc27d82dd008631e43fe802f021a0c2c322422390c2065eaa38f0e811f010c322802f0086114caca8861021a065c4264043805e010c229808f04463ac411c4223805e04343ff808f00863a5c6c38ba909ee078442184fa83c321844484197908221144eb83df2219035642294e0811f010c04780cd8ffe21848af408f805e010c22980531d624c545a1810d0eae07ec29290d080870204154802f044602b406680d50086014c1928141108628b45158c3f1f2e318c2de80a9045640b430d808f003619dc6c58197256204142db8f328087020401780cd0282361c5d48a2d1f2e30fc06a89cb00864c5442183872632078206ac0d5019b272c017832d019a4c5485883ed021a3a5c6c38ba92ca613ea066c081005e193c6c38ba91456384c6e3832d051e125c066428f865a272c154828f09f5088e11184fb04460cb4017810d13960aa41478e971456361c6e38e131752125cb299314892f00bc08682a910ca53c47668701108220ec417872329710a3e0408053064a05045168f9726e608e40408141145a3e5c421902f205a28bc71b8a971b0e0e2c1c382bb106e4124848828e865b272c154802f10020b7625b9596851f4adc6d48443157e4c5c3b38ad10b6651bc4388497121e1f4a11cc3ed2161088e017810d1396020409c8a2d1b0e30fc7cb8ba900864c542a080d510860e2c1c382bd069a078443f83ed1cb64b4409741e190861ffca56889110ba05fe5b68a9f0b7a493c1b240d5982a010c15490eb07da) (ReplayFast.packedGroup 6 0x4d74ab594a8940f1ff444b499d921e3162178c41105e1243e36786c3167d0bc615c896305e20e0a46dc15d238d22a623587dd062121be05082d3069521363f387f30f2521261dd84c5076d1ece36188650f6621942fc87390ee244745b487e70fe6390c68786410c763fcc08d8e6a8f67122c36186cf178e3f4444988951fe620f43f38eb88e67504c20793e88c271d1c08e852d0c261b0c61e90ec8c2704743a388650a5a184c1dc87b3274e0eec3e8864b0e661fcc88e47d18db257a23d9c811103a224c320876796662ea2399c2e90a5a219408e8b411cd62eeca5a91571c862672325c7fd225d148624f8c8e808714843248043131e21943a3859f09f5184e3a38ab9156e2ccc53b8cf317f6190412e91b91322379c2678d728b1b06345b78a5716ca318c36d83d503a21224819861a8a43010c4c788650e8e13dc0f4c02f0db2263cb2384fa8087047401789e90c9a194c432804307fa0fdc04187ff108a3b345d58b9f17462a745098e131c6e0a9402e81e90cce1b4c85d41e9896604cc0f484791c4512ce2908c5683d30cc419782bd05760b9480a85211c4504ce24290ee80bb17e43a68640808727a4329864d053e00bc27b88450086020c3ff8ecd00ba04cc81c404393d2194c326802f22c2010c4ee8a071aee36a2021c75710ca047436e87fb008601b4a8341e1857a4242099c02f09222e845d58f97153a4d4487c876680bb14b43ff808310ca04745d58ba314f22a745098e371d823b0c9d383bb077212dc1a88c11090a424498b8ac50b1a29842f381c724b9010e36e852d10e61d5c08e88450ff6224ca7c8ded17562e7c5d188d311ae0bec5098e1319ba3d145448ec1096e19044c88b5716822afc2fc8d4f091231ca017c02f008657bc099802f008601740f081e9108612cc43284df0c9a3ef45d08ba31f2e318c66b9183071640bc41b86190c36467cab6827712ce00742fc88a7129a2f7453f8af716ba2db48ae84150596164c17387e511b62d1a26fc7471a5d12ce021813303d2210c0f0802f00ba12cc44b87fb0c92194c21e8b651c3512ce5d08ba919e610f470d864c887b335c6318f9710860e1c30c934b2ada02e426685f9129a0ef64268364854b1d4c759426190321c4c76a41e984c2078402183f703d204cc017805d054a19243a38865023a1fecb2a84f71c362dbc5b48b6714f2390c6878f452ba6190c446852b0b6616c441787931d0a184c525844303420962152c2a503c2010c1fb81e902662104753802e854b010c1fb802f00ba0a943fe864b09663a1427b8469170909860f0804307ee07a42a082610126027c6628903215619641de426189be078402183f703d204cc017826101ce210421e8dc31119098602183f7054a09840ac44df805e010c02e87fd09be41d2130c261087a04cc42081e100860fdc0f4802f00ba05243a3877120ea2da43fe8d0f111918ae3cc830e887b13dc02181e107ee07a4130802f0e8e04cc420843d0ee218c479e8b64887b00bc0f0804307ee07a4099877116ca335c130805d10ba215c13b802f03c2010c1fb81e902661dc45b78a7916ca335c4208eb917be10f40fe81fb29b9162646e8920887b04cc017804300ba53542c4426189ee010c1de885710ba00bc0f083f703d204cc21e8b671e8a2da47218b6f14f22d9466b8c3f04c21924b2a805d0ff61d1c74284430b1220ec113861398b22c6c0fc81fd0c1250a460f458992ce258c45388a31d723a540fd84c904b910f602181e107ee07a470d802e877b010c1fb864903c207a4017805d0ff65122130c04303c20fdc0f4802f054a1924b2a805d0ff61d1c0738541026603f40ac8063198a0da485591550f3a13dc3b88b6516d22d9c8f38c3f1a1e3d142d785b1111a20bc0548c1e83c304cc017804300ba0a940f0826120f22784326802f0086017409982a503c2098483c89e10ca61fec4308757108222345d08b9f1746318c7098cdd1c6e0ef421e9085006a41bc75685b12ace155c12894b4887b335c02183f7026600bc02e82a502b203f448186430c8200442d985af233e573a1decc63005e1d5c099804300ba018c66280ad09ee0ef408c843d0c7617942f185f90d8a31fa21ec11918c618ac2d78a3118fe184a1ded01d0c850986430802f0eae04cc021805d0a5a09844c88bfb1a1e0ef421e8841111a1fec329443d808619321dec861005e14b43ab826113220afe68b8bfc84c300bc08e852d10c21d5c1308bff17f629e47218641057e02dc12e42bf805e010c02e813310c209845fd8d0f0a561d5c08e8e430c82190c5ff8a13127224dc49d852d03c20fdc15f856b077a0b8c3e8864b18b2223458d8732857f2a7c5518b6d16361f0c9dc860884c304cc49b893b005e010c02e81e1057e047429688610eae4af4ab388d311ae10f459a8e1314f2284c5cf852b1d721e4c5238a01154a16240d082fb04c20ef405a83628b1304cc49b802f008601744308757257a234c21e8e13173e14ac3c98aa516c62cd4509893b03c2047429683f7000a0d8c1de82e30c96223442087710c9910f6017804300ba21843ab8133257a235c469852d2ace24e449b893b03c20afc08e86430c82162452586511572349453b8b9f087a14ac73581a118b21fec1308b1b111a02dc399c8410c1116260998939005e010c02e893710c21d5c95e8efd11a6)) (q (ReplayFast.packedGroup 6 0x210444994c910ba3b5c30c43a396e60e8c3a385550aee1dc45b48d0f16ca335c61f86db0d9e1b0c4218b912c4e45bc4b18ea128d2057c11245778db62bdc0a543a385261b6c0a584ab20022dcc606849f0aaa1b6427290070aee135c26c86491086589c1d1873716412e46700877096fb00340908a1696e71b6c81a814a96ab1f348914ad38c76190c059860895a321843a2911c85c3096481881f91b49052e17085550db61af4569814b15a227447d891471a6e40049fe8293221613a420e846d11ea05343b14ad185c2155456986db0d7a210cb1389c51a4e22844b38bed17de343c67993fb1126404442e88571339184e5d48cf31f09052e56886db138a184c0a582e10aaa2b4c36c874716aa410c1d1864896ab1d1c03e91fc969f217442b8c5896674b8c3244ad18aaa052c56985679086589a0a5c61315a6155436d86bd13a23ec4a068d371fbe159c56883eb0afe401c236846b02962092568c6bd0db6159c2aa93fd05c1159e7ef85668c271af436d82e115a62b444e88d3711a2155436786c3228e218c3a4852d2cce4af441f8bff14f2284c08e86132aa6482c5e34b1d8fce558a569c6bd0db61a4427c82e10aaa1b3c361874510c22b4c3f3911c95a7589c4cbc8610e8a20ec4178eb901462f045e3901116c633744c591f513211ee6430810d2ab116ae028933e85c316ac17086d90d7a1b6c34895870b920da4031868b07e2535c1a182cf1fbe0f4409584f7055e5634831468b87e202849c945ab8d7a1b6c36c82e10d220fc44cb82d105a61a2c3dc80a106921f7423588a9110e017c33485f50b5619223dcc68b05c21af436d869107e22b4c1a4846b1d091a2e170899705a60b3c35e86db0db21a441f88d37125e274446786690d161ee458bc3491eaa17d2569c0631831265e35e86db0db20b8434883f1179a1ee60318c1901410b8636c86db0aaa1af44cb8ad307ca2c5c17080630f723ad490189c48f731b6417086bd0db6265c5698b170aaa018c5c08fcc85c31af436d86d9132e2b4c1f2834b0692309c6df8301163a24bc69389c5110e1ad42fa87b9006210dc1704b1787ca02841a58349184e36fc1808b17163b3f8421f87b70062233c8df85f4962f24bc69389c5110e19a435a85f5209e1922569c997108615544328893175233cc5d5850315a61b3c36186db20222f1c19e829307fa3e1458ac543138a15fa56accd911250cf60a0813d00e20cf2569c99715a31554421828e932f1b6c2aa86cf0d861af42e7907b07fa274469b88d1228e3e046c38ba9145633747098865021e1d1456988951316224c321883f0f8609822aac6cf0d861b6c35e89db0aaa349c56a88a115a2265c7518b0120f6173a580c8431b1e3e12568c9db113e214c69b88d119961d1427c8f85003e2d8c66e898b24764cb24cbc6d90db6276c32a807d0aaa2b5444f885300a6263c81486c30d7a05045168a2b187e3e5c6318d2515a250347f78b012349155636c86db0caa15547c28b6f0a06422425a455580a62c5436c86db13b6195425a89970aaa227c43f8f81145a3e5c6318ad11815155602986d90db619542aa879d162a12d436786c307f2303c4218a2d2c16318c55d49978aaa1e740298b150db63034261898f0db2195425a807d08e21b3c361828909ee40e4844884307da28b45178f9718c62a5c816934b0c362aec848801d064d15560298b150db63034261898f0956400436c89db0caa12d403e84710d9e1b0c8d2810f027e28b45158a2f1a9a3e5c6318d2519d22a5c5b48f850aaa0fe4421902d15a2186caf28fff132e199c3e28871266a0eea58ac6db15ef127c8034ad58db219541ff83ed15ee2b52580c10f1e162b4c76185fd2bb52bde03e8c1895ab1b6c36c89db0d7a34dc32a805307f20ffc8448a2d18c63e5c4c78543113623bc6dc8da915a31b6436786c31086582c1c582bd15775794a49861a95732bcc2c941e182660cc40f0832e932f00bc0a08a2f152e04cc5168c631f2e0a2442195e5269639dc36d890f206e0fb481791e3132d2ade6829535083929de03480752b9d26c60348e908d631b142ab8f5684eb18ec5968b2f18c6185c63f86c5159909ce6e28ef90bf647320a7c3e913b212e4380814f147634dc3c581a9034e09cc13a86b12bda2cc20d7c1af1086014c087813d145a28ac6a68c3f1f2e318c6928aeb106e0e2c81789b104560c1c7b2842700325774165887129d129663af849c9363043c97a8053035e210c087813d145a318c30c85f90c36160c2c38f65145e33a46a68aeb1f2e0e2c81784a9070e2da471b8a2b1c26335c28e8515074e270467a8f3f136203ac2b29441158926c651d875900fe4de4363831303b10c1e1158cf50c3506be087805307ea06bc80c813d145a28ac6a68c3f18c6384c575822b044e3e0c0fb865b046e057c1838471095e30d42ad84c30a2a26c44928555113e0b4c3dd8dbb0b02232c2fe86149363492c26c89b0860f014c1fa865b0ebe10cc1a1834b00a206f445495691a6e584c3738787060e06e458841af94b20a1425c81af1fb6069404681f30d7a48643804a59821e01fc09f8d4d16d23824797963913b20fd42198a4786860d2c02888a9195510ce1fa82d30aa906be029865b09720a141fa89d90e023e2469b8a3b235a304c046809d042222a40d7834308660b4c4674a3b8e02) (q (ReplayFast.packedGroup 6 0x52f4694866b0f3623042e0841d08ba117c4d087e08c3f1af436d85771eaa254436c8c190b3a231c1e087b30ca9167636d85771eaa26e436c86bd19fe25444a7917f1336187c69488eb11da23bc218c79b0cd610742ce8430933726e463a899b297933fe36d86d90aee19547aa89b90d7a3edc63a88bd297a23bc67f4fb78db6052c2bb8f55124a1b6432a8fb7190615342a896592cc6323a7dbc6db0db215dc32a8f55137226bc9d688ef1f5f4dec67fc92502961b6c2bb8f5513721b6436786c30782331e64788450f62572a492c6db0aee3d540a586bd1f5e0f847db89b91f7e45fc663894f124a52f46948c750c3d24964928cfe998f26e46638c7509fe320ca62841c9f8b26bc96883d311d623bc1874fbf9372106c2ac83670a8e503469b8c752d013ede36d85771eaa1af46124faf8db61b642bb86551eaa1af47d78c250f67052c36c87b29f5f1b643244f558db23d543244fab89da3d7e20e8c3528ad3d563a28771029615dc36c8b6f1a7e3d542b24f5790c244ca7aacb691a1e2dbc69f84710916195405088611f06224c1f388450692230e27f84ed125115de36c85770caa052c4618f3d9f0a2dbc5e6c5031a7e3a4468948c39e7a15dc5e683f50db61af44e092791eaa11c469b843311d6230a7aac6db0aee3cf493c8ec902952f362bb805302961b6436786c30db6210c32a8f550e8a27045e685651dd62b9c038806518c6573c30c4bcd90861af40e68bcd1e853d5636c814b0aee195496d81cd0cad3cf62bb8f338db2052c36786c309164b6c2b2873915d6199c6a692e30ca93c864e08f139b9a488a77fd0cb2ac13b0642b94f29d7f120423a8e229d531f0c44a4d0990ca0ee2607c90f2a4e388a4cecdbf1aa915de0a586d90d9e1b6c68485770e8e1dc45b28b6f16d2335c53c8d3f1a1e1d0c2b285610902071c28f84c91d42303c42087170c92043412c490f88ea48da2bbcd090db215dc432899d1f7a243c8088b6f0a063e04324490f8aee2194684899d1f7a1b64324890f1c0328d45b7490f821e243c5f0814b10ca34244ce8893101a1dc43a292f5099225324cec14b0d9e1b0c5d58ba91a7e33cc2b285612022120423a84c9158d15de4ce8577083e34240a586d90d9e1b0c36d8ea915ce2bac5768c3f19ae35346878cf31d421d0c8088771108220ec487874517c231644a687bd2cfa133c1138e00933b34240a586cf0d861b6c4218ea915ce2bac5768cd71a1e33cc75089670e86225c4499011116226722bbcd090aee052c36786c3175634fc7544eb385a251fa2bbc57707ba1b6c6828d09126a052c36786c30d7a3aa45738aed19ae33cc3a190110ee2243c39b874517c225342618c35083a23bc6df89b7125e0d0c3db8c749d5315942b0848108ea13249968ea7957e2b6c29845778aee2656964814a8aef052c36c86cf0d861b6c35e89950c9251ec5738aeb18c6343c2bb4995825219244ca92989d2f0b44169800f0f36208c0674e1786ce0f1461a83489b7308940e182589b1f320c71a4393a10a2b8c180839307a134260a586d91b1e36e441d8d5f0ee235cc41d86491a12073409f89630c7253ea684c83b17f6225c3d08d0912b9357e41d8d5e9b73052c36786c30db636e44178e1715e23ae45d68bc720222d945b78cd71a7e3a5a748cdbb028204f40388e498206314a70bc6db0d9e052c6c786d910ba385c44a911d17561ce469f890f176a3a4270bc85d0f7a1b6c36186cf029636e470b882f1086363c36c87e70f86392439c8747121e2ed47488ae715d630fc66b8d4d1c0208ac0af8cb29c0303bc700813d0c913a462b28481039a32cc5f8850302821922724c14b0db21b3c36186db0ee22d945b78b69187e335c69f8e430c8618ec0598da50e2a3a447248bb71d2f15942408cb29d2311d42b24e498ac21594113848101de388c2888e009c2f21843a28997223a1dc43e0932b16c538263c9885d2269374e17f8dd305a24402700c0fd1ba6043c3244dd3aa620bfc94c8dc985a631d26dcc6cf0d86317c8088bc712c62fb46878d77912e224c3df8d769b1f210436786c318be40445e38d8f1b72258a6e1c2d1281136ee0328e309b7321045f68bef164a343c6798fbd112e1dc43d18f209b1f21044b18bed1a1e3ef46c5c85d1aef215c75c4d739b9228b26afcb6516d2335c687895d0f42225a6a1c4130a32252c4c64d179a7e344e5fa8561244a159267fc9b912a245fc6948461186a13fc25d4cc7a4fe52f4230940c994b0b4c9af4c5d86d249ca4cac8531082224c5d08bab1752335c69f8cf312ce258c2b085650ee222844c084711a4e26544974c5780c60da4624cc5d1cb530f66af947a984b13b460ccc3522fd303e487946498171f9c42f8894980f13fca5f4bfd907a4fe25fdcdc917411ec661f8f9718c6089c865838b0c3618643d885930e2a47925fac47525452f3645081412056259a553c565154e186a5b9d5230ac526763df899c8e1b02cc3868c4e95731474ad8414b82961b6c55c8c0a96430abc84a906295731b6c0a584b5074601f45b9849f0aaa2e0480345ff8db6052c25a83a300fa15545b98c0d098611c436c86cf0d8605045168a2f187e3e5c6318a97181621147fb861b0c323ff446d8ac50bfe3eac62c45ff903a17fc1c28d3305762ae246dcafb167e236c2c943a38db6052c1d18c0a8aef) (ReplayFast.packedGroup 6 0x2e2e1ee909b2479249615f8719118e120c240805710865104a358bee918f1c6415f847f0906120421284710e0224945c58cb500ae231c4e18d3711da306c4208e0e918f015c42088c69773240caf84b8b857e249424184810e32108c2388b8a974b1e2c5c6d35b2ad52e2e5c589c316e608ac82b8f0e9717147c430856119de3ef25b9c29d2b2d249638c82bf0906120421089d913d204343ac82da8e330afc23f8483090210842118471124a201c4ec871905b6210c51dd0a704551c664f489d9083e28ec63c81af1a0a1c62463ccd91ead201e15f8481100e120c02b884108420e2c5568bed2881201e420880716e628b2403c2bf108211fc2418425100e231a5b9ccd728812c1e04681a503e528664be89a1825a2862403c84112ce2e943df884112ce2fb4592861b0c321e8c40a8b41171a201c2ed8140924b0afc23f84830902108421289251082259c5f88bed17de140c5588b251a1e33cc4d088970eea04f40a0861b0c3202cc2ee803715f3005c50e4a19825649d24d0c38b00ad249615f84830902108421289250f3e015a492c2bf0906120421084250f3e0b6c4e092c3057e120c240842508421e7c16d89c108fe0fd4211841f08e2426c7c28b65187e26546be8924932b08ac7ed49259a0a0fd471a865b025647b440cc2d1001d1e7e421941707150afe21084250846104420f8471005e122424282bf0f3e050c40c83ff13b615dc620822a903300bc0a188411b211e7e80089dd052e378c1568ff107ca0ff4421838b155e3e5c5568d87164e2e845f68df5108600bc30c896510321c4c4a6833d17bd0afe01784850912108c20f84710f3e277415f8fdf07ca15fc82282ab045629ac5368b2517de24944209440924b0f9482289dd005e06ecaca8e7d10a63d94a8942bf8f3e0afc4f48471005e12243cf89dd090a0afc1fe82ab0afe107c6d8884110c6231ea7d94408f3f00bc0a1879f131d0afe210802f0912121421182bf02864aec3cfc8410eea311ca2042bf88a6271408582bf0f3d21f63c38cca8f67210c1c5479f854639fc3acc8430e5f0e2c823813c8e33107c148870107d2276455982db1a6e3f54613846b27da355c443470dab5215842b285130db7120c71145cd80a604ec5178a971456384c5168c630bf23be431f874b0e221b6c2d985b10b9a4d2c30c89c70b0e1e4c50089ff14320dfc73e8331065611cc17e46d980a605045178e3719d228ac7098d25145a318c08794371e2a1b642c3870d0e3217e4388863f0b6616c43c989ff06a2286238cce131a4a014c8e6863f0bfa1c649bc86c70d3e075c2478481091611d474a95751b121f1450547198eb23b5cae7851d05e60eea386c141145a318c9a546d98db61b6441c93e28db717e430a46d9a39a178431f85e30d8e3b5c3e287590a3a0eea367c29720111b0e61f8c63044e185438a820e8c2711cc2b14607908604f401b860516522dbca4d86190ee21dd433780170d2a1c32302c037156234fc1c583870aca15842108015016244c22cec403201515de14492fa841701e488141cd8cc622ec5d68af113d62af44a1860704161c620e5c103000a19043218605144a04f457f8d870b7e2ea4754414382861d140e692db0295050e0e6814b0b3a15dc36c86db0d7a26e40e594bd028634a446086131a95187e0878dca8c2726e4086810f27ce31d464241438b3a1b3c36181430cce019403889ff020607344fd814a83971b6c36786c30286199c2bb81cd0296167477588ef039601c403289ff0206323c15fcbd90279050e2ce873927e61ce436d8577137207340a586bd183225440a188ed297a356c476850d185257f20a1c5770d7a1b6c36c8c19083626e40a581430d9e1b0c3359637117e331c61241cd8aee1b6436d86bd08e207344dc86f72cca34da0e6c745057e050c4308745039a052c2ce86d90d9e1b0c3098e2d1316144c75f8b070cce1c4c3b88e2b223a2da40848e430c761f0c2df4613828621840a5847509161b6436186db0c26224c44a879f0f82201c4738bb91715170628e8e2c828716742bb814b0db61af44e681430e8a187ca068d3711a21704245869b10e6147408789931fc604f234dcd7b0d3517060a581430b3a1ecc36d85770d7a273430f940d1af6227c2e083e88c3f187c2388143029616742bb86db0d7a3ccc25187b307d23fac4e680531af621f4a1594bd110e19a43978c8e8f6714743d8cdb31f01187e217814b02861d1423889350f62187c2bb86db0d7a12ec1f48feb139a214c6bd94bd11a20afc4c547b18a3a3c74498461f8aee1b6c4e686bd08c225b469445c1932a16720a1c5770db6273436c86bd028652f48ea8d371a5234ac460861f12a2253c335841d0f36170422e93ea8c3f15dc36d89cd0d7a050ca5e8d2b1a6e10c665b89ae828715dc36d88ed26f615dc36d88eb11de23b44e686d90d7a349c0a18951129e10c20a1c6bd0db615dc4e686d91a4e052c7a1859d00a6417c47786cf0d8659a40a1842f0a0a12ec2618a451f0228b46a68c3f18c61ec4575822b1096156c0af85151d2a2b1457c8b3f0bf23bfa2cec6d90caa3d5436d859d11de23b42bb8fae8b3b1b6c2bb8f550db2475433586d90d7a052c492859d0db615dc7aa89b91a6e11c430f8c290caa1924432884516e5187e36d85771eaa26e436c86bd12a2253c8bf861f23aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c3ff8491218a1d1c5b48b672c9e34347308f450b62179c00d91cf105e215c6db43d7805e1edc029814b01061ffc1eb87470ee6593c5b28b6f16d216bc2d885b3187e295c730907d0bce265c4e29043056652924cbc77316c633745b48d0f16de295c430888d105e20ec4cb8eb90cee2f040ec88e7090a262c69dc93b1d290f5e01787b700a6052c3ff944507ae271483182af09ed0f5e04183d71e752bd6172901a8f6f00bc0a5808300a61ffc3db885320161244a69854320320a4c43283eb02523f7457a82e31a754066017900b010642da809d44509ed402e3db802f0296014c3ff900b138a404c1498865288a418a809c02f0296020c85a500ba9a61eda57ac49100a6020c3ff81d903ae061c140873714a20f34b278b6916ce1a8422b85b31cc23d140d185e720e24d04521801b15e91ede029802f02961ffca21443f887e1edc46750098ff647ac5d588969fff39bc5758d0f140d3fc64ee90629fdf29c414081f701fa56dc113456f87ba54cc06d8419095a304c2b74fed908630fc7cb8cd7044e0e1c4b1871701693f8ea3d8cef195d35be24787fb1add3f6680f896485d711e4175832e9fab4fdcad395a10f253f4e42a885b1d711f8661387e09f9b1544a5081a927a53f2e41e87f11a213efe4a88fb7952245fa34acc3f16ca1dd43b881430d2a2afc56d8e23187e2d945358d0f0e8a4b7c2988eff09313ebe38888ca9ba3131c112471b8ac214547748f832556159438d8dd1084a108c2e1805316ca2e843ba87710d961afc7db8b3f1f5e54527dbc70f0e22258463082249ba3014c2b292ab1f063ba42b085150e362b1474a84991ba22ea467980ea8e3711c4029875f0522270c380864d0f16043c432871b2b76107c24c4faf80a6159495585610a2a2b142128481083e11c47748f8323a62f8435e8faf0fe257d489d882f11263ddc3af829113861c6c3c54faf8aca4aac2b08515158a108c61c86489eef2e845d58ba919ae34fc679896712c24aac7c18771105e1c3c4a64f55aa624a626afc56515da33cc3ba877115d635345738c3f044e1a541278711098e04f405795d4996715945768cf30eea2bac6a68ae7187e103c659813d0456050405780371f7132ce2b2930b15cd296e52d84c70406133c2b0896115da33cc3ba8771122a19c434a8d33175a32ca52dca5b1e86232c55e8adb0cc61c4438b8bad0ee225844b18cb31abe2dbc5b48913105e3ae469f8d0f112a569c2b0885f0a613d0e52f8f431d29296e52d8abf1e87083c212871712c1360e81986771b053cce173806b065d3c76159907d1c453c560a587749d8b29c4271952c9817219460594c9112620bc62c88412bd61914017814b0eea2dbc2818ec49dff5324605879310b244d2754cd3f29863aa2762c13d0282040408395a49d53140c69f813d0282494c9558101020e4f0a715c9b912a228fa028c79507ba0b4c1a5834305fe01440764e0f987e3e5c110838b02ba0b2a700d00711de14f46674dcb85560ff42bf4d918ea61902658c843187e3e5c66b822b044e0e2cab689670e2e19e4a458cb11e4535c6421902f23824aaa6a5c3b50c620eca67fc3b507663366438811b1c99332e56288cb1d3217f4a1c40b5899602d44654c5180060aec62888ca998f014c42182bf100e332c8248cd9027a050401b8cc70eea33fc3cf8967002a0c7c5f68a1d164a176430d4cff8d7a11c445089151a4d33664218a2d1a9a3e5c66b8aeb16d240bc4b389630ac21dd43b886710e1e111434a8ac6999719ec5ec8843199628b46a68cd715d62da44b38f830eea24544e04ccb8cf6210c5ec9049100e050409e8607020e27042468cc70eea428448a8a1d002a1e7a663cb6516de3e5c69f948f070d2f667c086fb805e155473b467b8cf61bec40383f902861dd45b28b6916c630fc7218cdd17b201f403880650392331c1158576998f0afc4ed89c908fa1d1418d4bd98cf6260e0a190b4924b4f241a5480782860afc23a877516de140c69f92ab067a3a5237dc67b028611c4229810b131e123c2458d5300c6231a33dc02f124a12341fa8477100e1bec15f847113061dd45b785031a7e4aac562882d0a9619ea4c1c02f091a0fd42388ec4924b201c37d802f057e11c44c18b6f0eea1dc435e8695132a11cc5ec850f1c4624945168c3f188e08ac1138673190b1c443334c47a2a235525ecc4710df6201c017898316de1dd435e89950ee21a5415f8bd909864aac5738aeb187e3534a2e8c470e8e1af462080631d19311e017822b072e089c97a8673006e4ef2620c2850e812f6601784710df6201c4c18b6f0eea1af44ca8473057e35c4492499587ea10cc4638d37068602344544983805e0afc2818d3f2556249428a8560924b3a544c18498918f0fd4219834a905b04f40a081011361201e961802e8df700bc15f93c11c024b0c3ba87710d2a1cdc23889c1091a11dc3668f77122a0fd41a4834b059e0b4c9258d2b100e15845738cd712c224d438789b70cce11ac37d48078a1e388c96f42bf884a108415f848109061c64492879f100e114c7748ae719ae259c42089c105b5201e2128421057e231c492879f0e3211fc24184810846107c23883dd21362e2c1b4880705b6270444c87490ee22d9461f8cd7132a25841cd893505a620b472d8f4709a624a2416c0c70cb620b42a590a50f35) (ReplayFast.packedGroup 6 0x2dd62f28923124216bc2149174958356bcaf54ab9982a2a664de94a8889b1134228832f15322482478c96712c61c4c5bc48518252428c2a98cc48f93030c91580cc8f6f40ec4be47898e8a2184668431796ea2142066c0cd00a6030ca728317019a014c06187ff2a7a26e4b0b83c12cb231d44b6859519061d9676593ad0ec919de2d785b111cd0c5e18b80cd00a6030c32687ff2cba1d1c02b8843112e33545d58ba90d7e34fc67985650ac20e64409847f0a222b022cacc830f6d0c5e066808101861e2418b80cd0102030c2ca83c12cb2320c086813f1a9a2bac5b4856508e2386ca588e2b1921165606183a1810249da1ccc5170c250c5e06687c900a6030c066831701021ffc44b94c9074220bc288810d1c1204fc1cc8e2287434cf406143178102145c2398f0c819b0c5c06180cd00a651ecae6864c8657218c55c4317819a4b2406142e19386529a06cd6111129033602980c301b2033432682e104fa23c45d58ba91a7e33cc9299148819b165406c827d019a014a13ec9b92c6e585c1e0855126a631d44b68eca81b3014c06187ff04fa015c4218897175634fc33b871b0186014c43287ff1086225c5d58a1317423e5c06c8351022a0e0c1db83151e95036602980c3051a210c18b80e5080e19343ff8897175634fc9298865174638dc5098a9d17423e5c19580d902b203f46eb943702ea3044a3084712aca51ba195c7ff1086225c5d58d3f24a621945d48cf3173e33747098a13153a2e8466b8f970a3a1d147cf93a70aba4df423f92a91c460cac1c191290742574a18bc0e50186014c3ff8897175634fc929840710ca284c5d08f9700c606ac03781590aba03f4287946106a20c5c1c1467784fa193402980c30ffe09f402b8843112e2ea46798bab1a7e2e8466b867712c603ac2b2856109922b7c2398530992752844be84b1284d19de06180530ffe210c44b8bab1a7e2ea46798ba119ae3e7c33b4a878fa219044cbc0b1070d1f4605c83868cef1d1475b9293225109f613e85958102014c3ff861e885b1c043e8427d885a165433b827c8fa3270ca54467780a6210c04089968b2b10b4380829100a603344e1875f0aa252a458681a91d8a326a13ec701052213ac6aa8a910e82069c137821d270a09f4007457b835209a487e948288134494204442d8102014c1b58b6f175603acb3e8ec129923162204d383050a1544204872921fa4d4c0d4830c881303bc142840926a605e4a41826d1db1102614285511aaa069c18643d7952e38dca65832b003a178a170c7ff15a1030e204864d07ae00bc17084910dba030c04180530ffe1d1c5288d0d16d22d9c7308f45228a248c00d86770f5a10ac8ce440987ae00bc17084910dba020c02987ff081234f4a2395d1145628bc6928ce9152e38dc0ec8331229a15ec2138ffd0cee16545798afb13d62af489d8c7688130f5c029802f05c2124436e80830ffe043409f8a2f19d22a5c71b907d03b20cc4197914d1dea51bc2bd8ffd0cee484a1ebc0c300a6098c432802f05c2124436e80830ffe3e6c4788bab17462a7471b8f45228a248c7fe801d085219d48ce42e1818600bc04180530ffe0b8420483d70fa2010c54383c1114210b4326802f023a219404187ff02961d1cae88f4d0b62334ca568891107e3ae474a8ac3a6ee2b0c2594a8780a62194326802f029658ba3e8c0c313a21f44b1b83c126a625b470047d1805e102432682e100a621943a287d08813014c17080c313a200bc1eb8409150e1b3ca238d87175223c257bc5b11d712a1e017814b05c2324c02943d7818613e2170c0c313a2014c3ff82e107d60f5c15590050f532bdc2bf43d780a6098c017814b07ae16e62a089d1092e401a1ebc8612c5d0b86061805304c600bc04187ff07ae05045158a2f1b0e371c6748a971c6e2ea42dc84f902660434a568a8710c21d5c1708891248e369c2f387a91d723a54651c1fb0a4a0972170c6d300a61ffc04181411b0e2ea4a568a2f1c6e4de40868a971456384c6e38a2d187e546ca5a82e1251a070c8e34a878a820f043dbcc9112a2328a2dcc0530186098c017808302963f221ebc4fb01870f5c061864c8a5f16e42f240c380a614bc43280c28a5f0f5c326802f0a5e014c3db84f710861cf23dbc05309221b743ff8f2b0e7a3ed49eb8a2f105e20ec3e58ce91c6e3d1462c91a1229a248c57d91e88a5f0f5c32687b70a5e210c543501989ce2b8663d8a3e950f014c3ff88970f932eac28194ee8a5f1edc02983d7005e020c3ff8ff105463cac5168a2f1b0e30fc6748e37175214bc83e82b30bca014ca708fb3299220bc3e494aa8a5f00bc3db83d71fe2014c7958d87175228ac6e38a2d187e020c3ff86c70da60a8c02994e11f665324417810d2cfa21847048eb915c22f1c3a681fd0b7a0974a6a852e8f6f0f5c326802f0f6e124436e805301061ffc80c8843140e2eac5d18a9d1c6e3d14197955b0bce1794838892126823b1c2ca804908aa2bcc54382fca03300bc3db84910dba014c29f83d7052e020c3ff84f72032294c5e78bed232646840eb90711242061c468901b13961d7c80ecec5199d406e24888d310c23e6c1668a7b25d62bc280ccd4d1e55402e081813a932f1ffca7047b7805e0f5c14b8ff100a6020c3ff884329c219321ebc02f00a61ffc0a587b7132e17c41eb499780a6)) (q (ReplayFast.packedGroup 6 0x13fc0ee850d0a3a58dc412cf992a7d1f2630f80528adf273c25c856e88cb014c2328aeb255615842b2871b0a2a120475f8e95158a20b46c38ba90f921fc4889885929e51f2644a889710762162232cd4d1a1e20b4a8a95f5105e43ca137c0530cbe25642328eeb02820e5c2388445145a361c7cb8ba90842210c41f827d0a261f2413784811fa63a523e4c9cf0e4215be8128e47207510862228893112e0e1c1c58817098a108478144658186119427f8d0500a609f45d783dd09da30d420e8dbf29b60b447af80a5009e04b4412446592b2008c02980c30ade11943e48c751dda01423e4c55107ba1f22232c8611e563bac1cb8fb31b0e11d424085130fe21f945d48e2308c915be06183dd0046197c25c909b01da12e438083dd171654c409583691a0a0f442b78c27066a0bfa4acc65f0186014c031807f1cca0a4425c81f32b66069c586842d10c234341188843139e49f4335841d117e254e4a98958846308c44494d0d818601fc031865f1cca008c5d7856f85223ff407684b903e6069c29d909908320d9c61393ed0ade1edc1e78e96977f3a4c7a68348846308c45d54baf81860f745958c1302560da406d84ed1be52cae1ee89e389fe3eaa467c3dd0aa212e40288c750f9347743dbc0ed2a621de61ee92991b8654ca391c22b1a022e4a29ac4230b85134e16783ab87ba0d2a118c5030c0a04f2011c02309f608c4011802f00fe0a2406180530756272c7e782ad021e21946c291628757014c1d58863004613dc42188931756140c017807f1d190eae0298231004600bc03f828901860f947e790450ff61b7427b8843177e2e845d58ba31f2e335c2818e37229a179429a919f20164de42d98d8913d62f1c579893923d2257a118c02309f6008c017814b0186014c1d582310a8600bc0a58289096a41a44e2944509ce13cc81382df134e1a0446793530f2e4a9a1d5c05309a6008c017814b075613da269c023005e052c061805303b608c63fd901283b70f9429f802f096a13dc6d484e709e636fc1be8f5f06861e5c0de82d906f2029409683d08047008c11887230516076c03f84d31e5e1d7c4de878b245e31ea269c1db0046014c03f810f1ea2187c6b0813f0fe21f942878d871d7e2ea4232cec10f2507760878d6083b708c40118053018611943fd81db1d02323c22185a90a3a218c44a8bab0a06284c69f855d0906043c7858d09158a0d444d88e8c83b7008c118828b0e46030c269875f0b52076c2568cb71e9a461c26b8a7100aa077473a947c83b7014c2d48d5508161d7c14587230ef24fb492591871f2629c45d781311cea076c72e45a98ebe0a2c25081a70a9e305418644d380a608c4011846529e22eac69f8865021e1fec28e91271bda157422384d310862f9a269c053004608c4232828b29e22eac69f851d0aba11c46aa81a709a640ec60a81791db1134e118846500a60a2c4f187232b391196145872301861c047fe84b91cea49d41088e5d087205e481d9025139e119428384d314e206a40edc1db1835119672e81790422002c06184b91aaa069c5388b1108ce031c312892f0f6a16a2118c023046241d42328501191e41dc92588ef2c6e26e41e0935312da333a232c2311aa6008a118c0530046030c14287b70ff61b5cae082310a02323c92584a1034e219430f8cd100c61cdc59542318ff6570436b828520ae366c6aa92ab24aa159425081a70a9e120c7118e2b10b2334439b8a71042208c423247b780a6008c06184b90f6e3a046478443183a147443195c11f0641443f887e515ca2bac4198d251a9a1e4c9cf8a0105f61f241cb47b7818612e40298023021e21943db8c1d1aaa210c4498ba11756335c2818a131a7e217caee94370aca510474a4c1d850a069c2a791251db2343418647b7821e1474ae087450ac2358457685dd18391de60bb90791ec1008e061865f0f6e01fc92d80c30cbe1c8c0118c8f139e128c3bc849c84df35346c38aeb175240dc44993f7112a20fc3f287928047197c06187b705161c8c029826f004630d4275905b14b331ec170426f8cbe030c3db872300a603bc82d826e8047197c391802304df270c52c40238cbe030c3db828b0e46014c82d83dd1aaa36fc137802328fa0844a6d839105a244041e840239aaa36fc27e8231004606c47a54023a132008c052509987ba0d223dbd0990f6d42963af94aea1330a2c39184ad196e3d3426b81e528fa39d40d28f4a8f6f0a2c39187b71cea08f4046936c8f6f56d46098e5d025610e40bc87b68cbf197c0295095850a4e8a83cc08d25d2304a83bc07f1e5d41d603f80530ff6187a82ec3bb0aba0b8c2388340a0b701fc90150599fa2224a82bc7fb0dae5112828cf8310c6548a5c9cb9312cd354e03f81432092354c287851500fe014c1d88eeb028601fc2408e951f66444c4178e02a09f3afc3c95049828635d2823c1430e8a21843c491b92b8e1fc43f28b6f105e1e4c69f90378ac215942898ebea06b0a34acd502b98a6543a814ce771e553f26096830107ba3f2484d502585221c043c5501b845e07b27fec4b90e022c1a7e4c4ad1e9a3ed66828e929e9b1284256841c9e97341409681ee90bf4b84993485990b2217c3c94e2b907634423e4c3b5077602c440889b12be903364f391ac8187030c066848d0f923d743264d3d891a3d72686c17926a5) (ReplayFast.packedGroup 6 0x202e07280231b3e255402980e50ff6008cad08895112e202c086885d169e3ae491a8aeb1a9a4b844d8813e92ab03942328dc30046030c1ee805301ca1fec27f84ed23d610747a68bab1b7e2254429895519060f4c04783911826545a4aac3dd0a3e49dc97a806301fa25541a04ded895a49426e1c05301ca008c78790091a9a20ec4178aeb0046014c07287fb246a3ae442e88951b3f47ac5d54d9b8ff61d1c36b8d9b19a2335491a885710ba20ec75c4d85a3d62dba24bc39106810396011930d01ca125c62bd6372c2e0f04b2c89b9190631d4335896d2759125e24b80530046243e28f856118ae2bac41f88331a1e243c6b6cc592bea568a6a9c143242d125e01180e5021a04f46a68aeb09fe13b420e85611ef214344dc849681cb014c07288431aa628b46a68d871f2e2bac5d485611ac310842b24d539e1e008a62bc51f0ac22bac68793f7112e57d4487d27700ea0c9497a40e580a6008c072807f021a04fc6a68d8715d62ea4760890f112e1fc43f28c0f8f262e766078b918a221582487c0530046039403f810d027e361c5d48ec11a9a2bac487883b0ac215942888481181e3a543c991132cf52c5628f8d6c92ab0e447a340e592aa0394011822300a52556011810d018612e44aa8b8b015a014c41780e52bea147c4d88d6092ab014c011953d01cb030c25c805107ba008c63a80e5011a304c076836918ae22bc41640e58046030c25c805107ba039441682cf01b60d04180812e905b31d41ee8c8311f204bc1b480c7011e309c6df879b12aa1072072c0c300a231d407244d3895e3cc41a58c2705ae1e6a1decc831cb62cc41b8892883e3206c1de40e589a6363a070c6bd03e1008e070802f0186008c1fe864d02960a4c02980e504c609ec872886513a21d143fd8cd081cb038401780230c9a052c02980e50ff649ac02980c30046038432680e50ff600bc0a5853f025237fc41640e58046038414980c307fa12d458a802300a6030c0708b9110ca1934017814b0e8a591c061802301c219343a280531722219407284b5005e052c14984f72c4e1dd43c4882f16ca2dbc5b19113187e335c52b8cdd12b24df40318d231d0a02b42218e9502be07647a18224972312d41fe864d00a614fc0948579138a1d144308b9116b7535c55c40e580460384326802f00a6039c5ce80e481c3008c070864c83bb305458340e181c2487407081dd00a60854b1b83c12cb226e49a9924b12da59946674b0d91d61f644da4a1facb2492cb1b935313720f044b6885fa0be333a10ac1430e8a21843c491b92b8e1fc43f28b6f16d22d8c69f8e4319ba2fd481b8bc50f262034407898b20c218ea070c053042a1feca2a82150186008c65a828d07ce393c07080e5060206947ae847119862c1c5ad8340842b077401180c310be2c3410a9125143d2c3642f80c30046077435e92c3143f0a3465a84b903e63dd40d381f52c6e59649a98185069605348c341dd80460774326408590ca3a545628a1f167e16bc2f28821002e0214629803b077507760ee921d1619343603690c8989b114474a8abf1d722b6c4698530961b077436b80530ff6008c0618b0d28aa393a5d7c8a7090630ca042c037002e0212586c053288a039a0eec02303ba19322b3c89304d74c845d541dd80a6077443285671086224c5d48cf304d61c6e0a1877484d7014c2b381dd004621944218893175233cc5d58d3f01860a3465a84b90e3609ac3a289e71ff246b2135c28d01ca509c586924b02ee3d04135909529052c369a980e5051a11eca5081a904d2375c87e81752905159e02981dd0046015c0a185670fe21f943ba8b6516de2da466b8d3f1a1e1d0c955904f0ac925661f991b502b1159e0a1926a83bb008c32680530046030c0ee85671086217c0a189590eea2d945b78b6919ae34fc68789630e8615942b0911308ea12042648e9492b3050ca22805290bf030c01183e71c9e12e4afb45678252039ca9b8f5483bb014c01190470ace015a011c05312b2008c3fd8e5103ba00bc4ac807f05891c8614b8895112e218c42f402380a625640ee802f00fe197c14b80c313ba0ab40878865027e3ecc5168a2b1b0e30fc6928ba91126444442191130e42401c22180231e162962011c02303ba00bcb2f8e949573367c1e8495983ba00bc061865f04de014c3fd826312b248845d54959852e37ec44b885f9396210c156482d912a225c429884316fd09be1f2853f096a27746f141dd80a607743fd826f08721f265d58e508873140c69f882d23a509be0ee84650cbe10e4390805303ba09bc55c443983ba10e4232c07f24b510e602981dd0ff6119421c8843112e2e845d58f970a0634fc1c3885f0ac215942628add08ee14c221cc05303ba1fec01184391f660504775839729c2215c42e8a2d08ee120c41d8793187e4b3c71144398186197c2328fc90aa21d7c148802308722e845d58c3f0a0604f407e85a3a1aa09fa21cc06301da030c1ee805303ba1fec01188950ade214c4d88779115e02b421c8f31059e37e40078c270066168c3cd456f912a225c760885d10763162232c05303ba09be3fd8dfb1756140c69f85610aca56a4289848318990776137802300a6197c06184650e4215bc03f87c903ba3bac0a08397088a12046c3850f1d2a2ea4888911283bb030c32f802304de1194390856f00fe))) (q (q (ReplayFast.packedGroup 6 0x52c01191b916d2343c9fb911317822f7c3f88d6d16361f945b18cdd1c862dbc53c8a5710c21d1c0b294b5054a19042ea84df1b4e1494473898b0e26252a154c0c301ca0594017802300a601fc15489d706de3cac5168a2f187e38dc3dc87fb26f2401c221950c8f73030c07282a902ca275c026870787ca12d42e790050f0e15fa26fd553251d0dbe1518fce85530394017814b01860f940b2802305520abc795909f21c90aa6072816509f509361548920848b093479d4165848a014c011804d1086059443284df0c990596122864d01ca00bc0b286dd00a61fec122804d1086008c06187c916ca2da461f8cd71a1e39844468d0d10a621842a0870706de432c9278df70ecb314c5a7436f81ca030c1b7470790ba215c3fd802f0dba1f245b48e611a1a2d9c7a28b6f14f2295c3a38471094e0f349a0892318e6130c4538d8b1d2a11440c588dd04b6074c0eb801325690dbe1fe8da91b7e2cc40a4834882cb091432680e5018612d4122804d108600bc011805302961f243a38b6516de2da461f8cd714ae390c68781650a82271482190cb249e259c4b188a106de22343f887e51a4e340c383866d09a204646298bb52bea407c45c893d288234740e944d18c820a94130436f926a214c3b2416580a6008c12280e5005e1f245b48d0f1c862d9466b8c3f0e8e01344218861111a05941b78f9f2196493c97595f51636314c2d98ad286df039406184d100a50596029804d1086008c072802f0f922da46878861111a1f943f88b6319ba2dbc53c8a570e8e052c286836f132238b40c5893711c2112c12f95f50146074c089811902ca314a268c3fd1b52139c2798dbf1ebe3f0c0a48b310f2e1e54442436f80a60134421802301ca00bc3e48b691a1e21844468b6319ba390c3a3850d1fbe2644716841f126e202a122c04d10860394017802300a601fc122810b0c9e28b45158d87187e3e5c7098ba91d9a21943f887e5054a0dbc777937486df134407280c306de014c0268843048a008c017807f0216162c25a873193964062328c6bd0ba25a14321458b8ff6538a268c95b048b0dbc029804d01ca00bc03f80231086030c1f28541028228b47cb838707160d3415b824487e31b4c2e88b3f0c7e2074afa4245805e01fc0a08d87175253844498bd710a606f41228e5a86df014c02680e5005e01fc01188430f71013607284f906de014c1f88865004603940618043023a00bc742849b09a214f402686511396372a026c4d101860394742849b09e2008c1b783f10086014c432811d01ce41a44e288ef05561d1c3b88b691c8619042fb869112561cc4340804c89a313442c5836f0c9913460728e850886008c1b780c307e2010c01780530c9a1d5c2968865023a1dc45b28b6f16d22d8c66b8a791426390c66e92eb26ee43b417c94b5132616c426846518dba1fec3a3877116ca2da461f8e431cc20a946e1458b81ca00bc36e80530ff60dbc011875707e214b40218865023a1dc46db8b6516de2da45b1883b105e29e47218e6119ba3c6412e82f91a1a058498d858b03f23af2268c8e70ca22f121f8c0c301ca3a1424d853929ae0dbc1f884d115710dbe029802301ca00bc03f836f0c9e361c5d48045018653c425a906909ee0abca73495b80460394017807f0c9e35345b48f1486df039427c80e5005e01fc0118053021a315c1b78139145a28bc61f8e371d0a366c4ad8d9f0ff61b749bc8dc39a1a46626cfc0c301ca126c29c94d707e200bc011805111de453ca858dc09b37043403f8139145a30fc5158e1310c252d415285b32331315e011836f01ca00bc0a5877516ca2dbc61f85032196089c11590e702be48ec6bc436f81ca13da10ac02f08fa122455f905481cb008c02980e5042a0dbc32687fb0e8e1b5c3b98cd519a22dbc41f8d3f1b1648d21b7c053042a1fec011952b01ca193402980c301ca085462b80e716c2008c6cd83f30ff61d1c36b877316ca2dbc5b48b67187e295c69f8e431a1e3d141b7888d0abe30cc490850d0a221e9c6cf82b11dde02a46e180fd0226056403190bc9b871904321880f2cd5367e27f84ed083a36fc65a8f4d2a2e0e44b384b6187e613fc276841d1b7e11c42478cb506910dbe3a386d70ee62da47308b6f1a7e29e452b83f309fe13b420e8dbf08861fec429885d10c2320c6c7808f01fa240c691801105a2545c2478b611a1a0f342af836f02be22ac0e98d8b031a2f04474436f9af253ac1b74d9b9d02315e072864d042a008c6cd8052981f0fcc238848f196a0a645dc800905a205d4aff421581ca19340118053042a219428d811d0e8e15845728aeb15da384c6878cf30c8622542e887728cff210c17fd6251125085617f8c5701ca008c029864d042a4be217fc0e505fe1932212c1fb12990bfe17f884300a6008c3a384250cfe050c3e489558fe21f94ae38b6f10ae34fc607442580461d1c17f884301861dc45b28b6f19ae34fc4b385610aca109428b85110931202e02987e500461d5c88995f517823a5458d88e7128e16bc56944d181ce0fcc481809529a10d863f8911306c23a540fd893b09a253b217fc0e505fe008c28d80570ac22bb467987c90c990bfe07280e70186202ca9b95311b1e240c04a82d12c2a309c17f480b80a6039402b82150c991f263a381430ee5039601180e5101645ac02987fb0f91) (ReplayFast.packedGroup 6 0x2bac5b48eef0aca1dcc90d8ebf0ecd000e2dc8003143d20962dc80032c6e26e40288f811a9a2bac2b284712775000e072800300a601444328843101b224c405ca351755000e00181430f73486402847678e7e199a34ace510ece18fa001c0230e0616e43dc8003137258dcb2c9353249619ac4768fbf199d000e405805300a2043c84b873f0e723e0497a8ea9145a14546af869517e230fc23f800314b6089a34ac5150a1e357c23f86951c4608ac5f18eff0c8e3dda405c051021e4bd428a850f1abe12642118c388f7316e46aa87af894a30722dcc0230c92014401186450b721a96017814b155116e601186452586014601180510c8915ee42195248a6b2a7c1b244898e8e0acc83e8e230a4a07ec716825b0d4a239a204c3e5200a15fa028c02300a219221e0d2c70ee909f60e4856482cb147c3a48cf680a342b402840ef87321584a61923080a3008c0288644809b210c430804d18d10396011864480a30aa4028802f0296014c131816510a60394028802f029652441ef853f0046535cb1a80cd8f5e1722028c0230c92014c028816510a6008c40583c1091209f426f88430b72224c5d58d3f0aca530c2b08473098a3a9a028c0230c920594066840918ea050c0f4953700a203bc2388cfb1966357a0f4c1431f590336066814323722dbc69f8d13019a050c8dc8b6f0a063a42066c74500a6059442981e9019a1dc49978b650af6144c28c8d5f0a6a1262066c74500a6059442980cd0ee215ee5b78b691a7e343c949913482cb0aa40b280530af6098c017814b0f710dee430837a8af705942bd82a91017050c0298f3d04fa1ee673b87b79086050c9708dbb2762314c688877516ca2da466b8d0f12ce224c3d08b4e8cbf317c3ba457b82ca008c2bd864907831edc32f827d10860f0406f8ae71fda11cc65947b78cbe09f401186491086014c0118b810ce219cc5168d4d1b0e30fc66b8aeb175208ac2b28423172519ce970813d02122872338c013002a28ea32fc0230cbe192402982390ce235346c38aeb17524fdc061467190c24b8c0a0884d106608c232fc0230c921d14714874500464b8409e81410212287400985c31a3515ee011870302ca014c154848904fa154426f840d0b720d349688e5b1cea04ac4fc800f02ea15ec9c645b99086197c9718a2d1a9a361c7cb8aeb175216e232fc8430c9a2e845d58cd71a7e530c2b2856108e63a9c26489628c9b4fec7608e088be32d945b78b691f2e34fc68785b987061594190889689bf0a14381854b0972305ca1393531431122615480530e8a03343b88b6f16d2140c68792e327f64fdcb3e8792819b0a14011870300a6152c25c8c41019a13ba0b2c165005e052c1ef82a909121dd45b78503211212d4a6b94d889130594154802f029646e45b78503091204b4095800f211212d4a6b82d129b512260b2802f02960aa48dc8b6f0a0614fc84484de8553008c324416582ca0aa407e812d025604a4076800f0812122403e8c3c8913008c1ee8dd30b923aca204c48908110aa60b28551055212240a1877516de34fca3d84df87ba4a648ee80ed2a61122613e8053119e0f045738aeb15da30fc66b8d0f19e61d0cb3e94c920221dd43b88eb90e7e469c5e343c184fa15842b294c3088a3a9c26384c927b21dd401190110ee21cfc37186730ce2544411542a982ca008c204864925920aa20b2c0230c923cf40b242a989fa4a620b2c74500a62184011870303d20594096812b13f2003c12896270ee244744178b6f0f6e34fc0614251a85a4e320f4c02303d2152c59541e980a61d144308d2f00ae08e402987e70fe60c5c407880d00a61d1443080230ee207a45b48b631c863374320898b132204243508519160908e6568805283d31d1402988610ee244745b487f30fce390c687863b1126203c18b416580a6015c3a288610046059407780ed2c4e1dc401a911d105e2d945b78c3f0a0634fc113822b028204f406180af2add0596029874510c2589c3b8911d105e2dbc69f80c31ea903964218e0281874a4c426404d908608c2011c0530186008c072802f009a059415481e9047209441e083fd055643921e0c865023a1b743fd807f0c9e54045158a2f1b0e34946748e371e8a2ea42598ef51d9a52b441f879316822eec83f8e2311d212240ec842b123d09460f482a90046114c326423981ca05940f489d70552013401180c3096a08e422983fd1b7a372a11cc16503d2039406196372cb208e441241e980a60aa4072802f0046052c0f487fb0be107a6072816503d226fc154804d005e030c25a83c10cbe0ff4803896d11de380483d86a9200507a6072802f0046052c029804d0552218c3a49645226e09440f442a98552193415480c301ca0594017802300a6052c3a384df0f922d9c7a285b9049a214c89b424d8a821fec1f2824d22721ee40478d22849b11c412684a68f730f94acc45b980a6008c072802f09be1f245b48d0f0ff637ea26fc16501ca16e4072816513a2030c25a80230e8e00bc0a5805310c246e45b18cdd09be14347ef89931182491226fc0e502ca274406184b505520f942bf84e909ea05547af425180a61f943f880e5005e052c01191b916c633745b48d0f16de295c4308747009a4fdc6b691131782137c089811918a6057403c81d103160634128918c89bf014c02680e5005e)) (q (ReplayFast.packedGroup 6 0x1d1c086800b0ffa27d4017848d242e1b0436691cb16de2eac5e9914b2cfa225444b8e51105e1eac09e8a2f1a9a2a5c57587db06520cc41cc8bc100764d12005c0c51aa60314086874700a6485c00591cb10ca2cd45b786430c4e3f02005c0230a9600bc06287470016014c00186bd23962ffc393890b0bea166402f861f10c2147c4c94727818a008c00186c123962eac5b786cd00a6152c44a8dfb105e017c3ce861f905a363a2bed239075e2e4471140c580a6000c06287fd0c3e21940878e511b262eac03e857c8c3f014c06280030ffa1d9c0a187890aa21c9c03e80030922014c3fe8503153a34fc09f832f01fa0b8c30f8b308ecf202c001802f091a014c3fe90230f4e1d9c39347a780a6217439c873f0e8a000c017848d0ffa1b345e38a251b162eec3b38bab17a6225c3d387db12362a5c4748ae908a232fa417c053169e404459f480b805e15be2b787708fb71eac3d3891b11d211541944767800615f6577802e818b03142be872982864862357c1430d5e1c9e5b787748d5f4b54001457d818a1abc2be87450d291abe1ee802329ae14fc506808f094e506234ad2d7000515f61ee855123ba0314011857d0b92003c02f82d10ece4a62062c0c50bef032c51a8b6f0bee189e31387708bef014c0018865019628d45d5889316de2cd406387ef0fc6043c01186410e7e1ce42fb92dd178d17de5818eb90b7e204401e8049027e37641db40cb80a6219439380cb0e7e1ce44ad40cb80a6383446e40c78d12014a062c3dd0046152c017805f253204ac096800f0b360b44019951724ca05d202fc3dd1049002e011864900be0314001800b0bee16b43a3810d0fb618f40178aef1669017e02980030b5a002c2fb80c50ffa17b40638143092201f43c4880b141e0f7c02980030b5a17dc3fe85ed0aa2202c02f8729193e3eec3cc92a480bf15440018053077e017c3ef830f0b8e11ac23486af135a0a0c4db888b0196253c30645ed90ca043c34a45eb86d2086a063c053000603143fe802f091a17ac00580c70bda20bc02c87290b8e1e6461147298bee16b435a86af193e209c39489b6905f0f6c405c369227d17b61df805f0fbe0c3c2e3841b082e069c357897d0506032c10d40c78016014c00180c50ffa00bc24685eb018e2cc41e9882b184517ae286952f0aa1031e01185eb0bda017c3ef830f0b8e106c22e8fe90cd231040c280db22f503160118649018a031c3edc00b0bee16b43a3810d1c2a1f22063c0230bda03140a1800b0bee16b402980c710ca043c31f8e1316c61dd2063c3dd104a4a6402c80c7001e0b443b3d4cf06891ca6029874510c2383431d472780a62194087863f146a2cd234bc00324aa014c41792ab0f26388c1d7c4830ac906061ea88e88017008c2f486250302008c324800300164ffc02980230c92000c3fe83af0d13202c72843af805e014c00187fd0046192456890ad0aa20ebc02c856f0ee21cdc344888b136a1ad43ed85c68d1315446f086b5135a25a44db456f9f4a000a1d7c003005e123402987fd15a215441d78fbb06ce11bc3448e6f19662bac5768d5f1a1e33cca4a856f2022319a344cde10e4e1d847e6446fa1fa1ca423743af80be1f7c2e3830f0cd21d8420d8fcc8017014c00181810ffa008c3248ad10016050c03e8491075e1dd41b48b6f141e34fc30fd47b07bd002e05680530302008c32480030ffa002c432861f1ca24474039806717521cfc39c89ff19e64b74333400b80a6000c0c087fd0046192456885eb0bda42b40958369001a002c7dd8c5d0fbe171c18786690d6e105c22e900c84830f741b48f31107506060628143004619242f485ed0ece16b4312877516de2da42818e431a1e1a5c7c083dd104a363c02c800f05a200cc344818104811a5e02980ad0afa219408788dd0c7e1ce448f457d80060f741b48697115e04ac641874725ae15f241dc3dd2a3d031601780230bd617b432487670b5a03143a3873f0e7220ec46780590262003c1ee8b8b05a209447a6926509d9233e029802f00061ee4467810f137e256e0878053005e000c4ad8005017204f45158d4d1b0e34945758b6917520edc92a8775112a1f1417d86cd1bf920ee029802f000602b441d80fd0256219450f483b815a014c017800310761a5c0878a1f92b626fe31f8b351c2634fc5cf8b63112a1dd448b856492b7202c48fc0530006225444987e30fde5482062c053005e1dc45b78b691a7e390c06288dd09522e2a46ec865021e190a3dcc7b91b1d233e43287b91c49031602988cf01fa0314321886507ba04ac06d88af05a620b2467c053119e043432188650d2f0f7434b83bc919f20ec321810f07ba15446a3483b90ca38941ee8369115d1d9e02988610e8a16b400180230c9217b43b38a5116d2390c493864301fa043c1ee9299104b0b3c7b347678046192402987450b5a1d9c7068861124e190c07e810f25321ee62568b8a8ecf008c32485ad00a621843a2877116d2390c493864301fa043c1ee92990d2f0b3c06d40038046000c32245ef821641345178ce9145634946e3807d1b8a3be49bb856b076e0b9c8488e6b0d2e0aca001c003055116e601185ef0c49014637591468007000c017814b0f71000e011864900a24c3400140e58932111c2248b708007014408780e5104a050c00192f50a1e3e045168d4d187e) (ReplayFast.packedGroup 6 0x6d406d823d01da1abc131440b828635a2076c0530006002c10f829b0b86032c429828908161c2435686ab01d9102e3418e530c1908f62a880910286000c3cc8881047a20ac35589011b7e0f4c79283e48197014c00580cb000506d6048814300c63a3c0da4305808e39aa0dac0230b920844031809100a6002c0a18003043e154409581b51086098c247930303ae061c141873725ad06d601185c90256014c001800b0122087c2a8821100c606d439b89f6836b014c0a1800304fe0a0c1448187091e075c5298ce91a9a343c5b3813f112606ce31c8a5081b70244029800b0046036c2cb859b0b3206cc432856d0ade4d4c2e1866b060a1e6c47b86bb036a323a182c0530f3213ec20590df0bd20c1464745e991520c4423486ba8b87014c00581430006210c8b195c717562ea439f850319e64ec49708dbb275d15be79e86a48adb008c2f4446fa96e0eda0d9c02301b616642cd859700a6002c048821f0aa231d4237861d0cd606cc007812b042215b47c887e10f3506ce180812d036515b6095821106ea033a065c48f019511be01185e901b7024414d802301b617d214dc0530016050c001872d05361dd43f78b6f16d2140c68793b125c236ec3b2889281b716b404880db277e08e6087805310ca002c00185ed0c7e1f8c3f78b351c26140c5cf93b125c236ec8888e4c81b7014c00580910c4a087c2a882390ec21adc35a823d0c1a308c06d423d9102209c4db4239847208f423787d70b8e0034306446f8aa2327a11ec301184e171a11cc799110220ac2e38301025a3eea10fc1431e7a596c1bd40ed8ec215440018053135a26dc445821f12ad036e1088282819735243db40918046024432440c7847a07b2048c0912432014c01780031f021a246a689171dcd024615480230a96024406380cb01b61dd40768003122e08e2076c0230a960aa404880c7019603b4017423980061b3436080230a960aa404880c70196036c01787710e722f1c11c8ae715d630fc6a6822b02820c5e00986728473014c00180230aca158423b84831d4e131c26282391b1622547d98e791742040c0848c3f08dd08e600580530006568441f86f0819715440118e75034a04b488c40c78552031c065877501b70aa4048802f0006008c5b28b6f187e140c69f81410ce615942b0801308ee120c6e88ea681970aa40638091019633e406d40cb80462e9a048c00b00a600bc001809101960c5c3c440cb80a621843a280230a9600bc00186c10d9a08e43f187ef122e242c06585650b5a2b947098cdd0c7609844c540918016014c01780030122031c18bc7e30fde0dec8dc883316de1e4c69f870c81cf144c71140c78006014c04887ef005e008c35e86c10d9a245c07380c701db3bac2b28ae715d6353407640c78aa2014c00580230a96031c06d87370e722bac0f28bc71a1e072c6c5872d1125039e0488003122e00bc3a292da8123014c01780030046024444a8ba1175630fc2818d3f25c2039c3c48cd10e6e1cfc39c83170aca158409e814108ee120c7538109098e11beab8822081cf014c0178003012222545d5850325c234fc5d08c3f0d7a08e406d85650ac204f40a0847709063a9c0848fb91ba1036e011854b005e031c39b80da81230244073863922f10c5e2a880530016008c2a5829b03962e9c0f2c285182e28620e5cf4d04260794a4140e78122014c43080230ee62d945b7850301ce0504076c6730026170a073c023174e031a048c0530016000c36086cd01221ce431c8bc71b1637a4ad040db850a305c2548a188123000c35e805310c2215c0058023018e0244ad0883f17422eaca708f970a0619cc00a838a818f00bc011854b050a305c063812b025a3aec93a40c7850a1544237897d25fa4d4a048c0530ee22d945b78c3f0a0608ac113813d0282004c057803712d5002e001800b01ce02449ff8003012200bc24680530ffa408c0018091005e123400580e7018e18e44fd40c7818e00ba065c0230d7a18842fa40c78ade024600580e7018e00bc6a980c7005e002c07387290121031e00580e7215a014c00580e701da00d40018023012221940878f810d5e28ac6a68d870196031c6928e1315d62da45d487e30fde495444986970c4e0c5c32088110e7e424c1db409181da008c048830107ba04b479883dd1a0a499c1e8400b8396002c01787290551002e0e5802f0296002c42980530006036c3fe856d039600bc001849100a61ff40a5800b10a60aa403e864b112a364c39f873917562e8c081810914ae3d140eb81d91242115c9ca40db8396456400582a90e4e04340e5802f0296036c63a91b916de140c84781cb2b0d1c9e0e591590a7e535c1ef802316b604ac2e490988d2b2bbc5d541cb8552002c42980530006072c3fe85f7891a408a0e5c1cb0d5e17da0e5c0530016214c001802301b631d43a286950e4e4e8428f92170d821b348e58b3517fe3f040e58de7101e369206dc3dd00460b4c06d839b0b924f12393c0530016214c00180230a961c9c3d387670fc61fbc1ee805300061dc45b28b6f16d2335c69f8d0f0e8615943c984710e1a37241a547a780161c9c011854b07ba1cdc3a28c7505a620941a29533079e25f23b3d11d00a51c9e011854b09fe13b420e8f4d1b7e42620c0c54b1aaa13ac2508c40818b41f40c0400b804619240298003018a)))) (q (q (q (ReplayFast.packedGroup 6 0x10542d28a9f0f1e46ec10bc7d106c9009611a8843004a214c4498ba117563e5c2818d3f07160adc2548216804b08d416b8843004a0b54199834b056e0e2c7cb8ae7067e49b472d433f856e03f43ac433380c6304c0958c4885af210c03f8f2b26120e5c5168d871f2e2ea421042d5800608d423885992612151425c8e5b27aa03f46f44025800608d4421834d070e2abc7cb8d8715ce2e8479593d50972426c16b80251b7e309c19a8371083a0b541b984d2804b0d2401289fd12ea341216bc4b9042f1b7c1a540cf800608d4421833f06ea36fc1808217056e0ccc1c58aaf1b0e3cac2c58d7b18860f3c16b92f1019e10722c5c4371a0a472472d4217846a0cfc1ba83011b7e162c43f8d7b18860f3c3ce859b0696018c10b841d083e16b460980ad000635ec3ce88431dd605041cb8445145a326474a8f9718c62a84540838707160d9416585fb0b0e185a2d6c0630b4a32641cb42178006130c2d28c13019f085c30580ce8b4b000c0318843014a3cac9848397002228b438c84451f2e2af498f838a8b3708d42cbc471261212e42cc84c3108615947758ae715d601d47cb8cd71a9a0e1c1c592e113622a0c55182cb06ca229c9b7458b867e227c2c584190b320d2c0318c490006018c095865b0b2d166623893091e99162e0018d052506396c07e865b0b160d2c031859798263604775458b88e227ea1bac3750ade35ec16c82d726e249622b7c3d31e8e341416a937086eb0d0c1a2847100c63baa19fc23510860d341c38aaf1f2e361c573833f1b7e0c046138f2b06e23d3420e86df06960b5c16a879b06e70dd4007437186e60dc43cd84a925e10cfe11a8843069a0e1c5578d871f2e2b9c25489a480c30f7416782d100c234149b89260846b08d419f826307ba13fc276841d1b7e018427f841d1fce15ba030cdbf1a0a0f7416982d126e24a641e88c7506d237e403088848adf3bb41a1433f867e0f0e29f83c3078b0f747428dbf09362ae21e1c3dd26e20b44272839b094e0f0c1a1433f800608d4420856f10a6224c5d585031a7e0cfc68283dd09523cac2c5433f87ba22bc1e2897480c3003c3eb81b11e720cfc030458b9716426c095836907a20e6c6df8c271d2e135c20e456f87ba15bc2c582cf115e209425783691bf23dfc1a1843b0f360c0474f838c8b170f74682929923ba4dc43bc82d1073635541e184a3068515be001823510820f742b788af104a0da46b78c128adf000c11a8841253208f407e80630b1508d6001865b046a0f7427f8d0509da10746df8fd706d2274c44f8d7d05360f2422f809d1d0240ec9e9456d800617ec49b8b4a867b04e4154c003145a28bc6318ce91812368c83742358006196c11a89df052e456a11ac0030552009c32d809d207634141ee833d13b2227c6bd82d32a6608d219ec0030552009c32d809d08de0f74466838d1af60cf444f438d85a61eea19ec0030552009c32d833d1a0a0f7444c838d23ba1de2237c5a500050e3600182a9004e196c04e88cd00c60f7444c929901fa4dc4095914305a2025c3dd8d5507361b746fc866b0f361a4c3de88fd0b5a0e3409c8a2b145e384c71b863f0c2217821c6c003027228b46318c08867b02740138d0500c60f74429929923ba227c07e93710256450c3bc89c713b20b4404b886710da1b7424788cd1aaa0e6c3dd84431bf219ac3cd88fd0b5a0cf43fa8793071a15b4237855e8adb144c4c2897f1c46229c48e8f4517d6257a237c00315ce335c4f9438d800604e45158a2f1a9a384c71b8aeb0bc2157c30889890c790cf62f28b131cc234fc5e7855f130a2482013c3dd059e22bc1b48df91efa10ec217879b0f760e340138eaa8553000c32d805f07ba0a6c44f823d13bd0a6e1ee8d7b05a64f141cd423d9a0a0f7494c91dd0ef24dc41688d55069611741a242399b165472118c06b00ee314a116c23110f1087eb0e8e6e836b390c535412d91a64852048c3d514aa1b22029c1fb03f2521a011c0a918c23e7a005c8d91241000e011864500061d1c0da821f0551000e029800b0122000c3fe81b502861244a228789025a098c432864b112a1cfc39c8bab17462ea454e8f4519e6248c49093f5167e1ccc5e1878d057a4eac474412d812204b400141b580060244017812d891a014c00587fd004615945758d4d1a1e4fecb3e94ad16661e4a076c42f0979024601180910c91032e7228640812302443a3877123be024601186490122032c10f8f810e7e1ce46a6823d16d24fd2065c0cb00a60244001821f0e7e1ce40768263091e3bac2b2807100ca2b9c5758c3f1a9a3bbc9708c4e81db002c001805317061eda06dc21b1f21032e029800b0122000c01180db1cea00d4065821f10ca043c7c086890e7e1ce45158d870fc61fbc6928ba9222231647358b41163608e454486091db611bc70840cb81b639d4048800b0006014c180812d043e316c39b855101da06c464785c30196214c1f28fdc81db0a0c116828081b7014c0488003053606d406d821f0e6e1cfc39c80ed0e8a21942e185b9047a19b438486ad0d560cf43068c23042239c4141433d9046209c73889b6847b014c0058003178e564c6ee833c81db024410f8737036a036c14d80ed0b71087e029800b0286000c5288b6f16d2140c68793b125c236ecad08c53169e571c9f08cd081db014c0058091043e) (ReplayFast.packedGroup 6 0xb8c39b903b182a061c0bc84590cca155c46a85af0d622f94768827488b3000c7568303164a11dc28c88d708b11736145802510a60f1c60a8028878f47741458e5b0182305493a427380060e34421846507d211c47a684ad0986084c86784d5078e1abc09d85cd145a35346318cd715d6186c4b1855d0b0609ca357c003051603f4084897d03de1cdc81d81870cda3c7c28c83030d8a155c5848b1f1dea41ba181c003197a0c0c7564273930209ca1e3c85310da219c1e3813b145a353466b8aeb0aba14644bf895f11464aca1c6c02501d23f6c9b8838d0cbb13f4682438d86020fa48ee83d11af60e3c04e846f1eda0e322ffd007071608ac2218cf4804b076c017802500fe05f6001802f0bfe42d2012c00303b60a5c017807f004a19740be8f2b1b0e2ea435787fb13ba0ab442294de8d5f000c14b80d50e42275c156417d8006076c14b802f00fe00941ff89df04f60ab44218141145a30fc7cb8c63219608ac113838b1eca18640af82cb0e2a05f453d465d8006076c32e86a587fe277c2bb465b8ac2159411585150a1e108c24c41db8006196c0ed469f8946323a34bc7af191d0c4e0018e9515020e2c1c383530626179c105858505950c4e00187a5062655d42c387c30bc11a0e001807f021e4de42d886670bf218fa325c47509023afc74a8793154216c42b5863e8c93000c5168c63266e1e4a322c72514b1076e001865d03b518e61098f4c8c4f26c456246258b5235522e1d1271979076e2e181db004a1894286851d0c4e11c498484b88c4f31ec3af89d3156650344b68b188c4b4cec012462180063e046a68aeb2af201fc5178e37145634945168c6310e63c2c30e86d9158a1b1c8dd85f9167d1876001810f10e63c2c1dc83bb157e3a541a98a891d8e3ae417d85851d11182e392828b13a61e2c9b28ab28b87076c4e980250b863e045168d4d187e2bac7c1875f2676143428a850f0c160a44ace860d8522327411381f71f25182e247860c8b87000c2e18025021e076c4e9828b0e4a18743af878b0d7a188403f8f2b091e2f445168a2b145e143428a850f1f2e384c6748e3703ae07640c38a710502084409880350c4a290c0d185af0d3e182c2f0863d0b0e17f44ff4625957e058c2138d65000d18862d48c8e8c3b076c392802513a614742f68c8f0942069c60a80fb851603ea2f6c07f1eb5170e0ed802509fe3a047c08d4d15d64c943af924b09da10742f684430ab6143c2e1860d800628bc6748a2b1c2628b461f810f00fe1b748c9964d03ae388c55f8a430c16199c0d185f90b662d7c31e460b80061b745178e371dea28ac70993790d3e1fd4af187928bdb123c2e1c1a7052254b20edc025035e076c2e189c70006119401285ed19624c4a2f6c465004a17b428681e3074e182603195b4874f000c2878515021e210c7468a2d145628bc7cb8cd71c2638dc1c383a7073e182418686650d8a16bc77a85e10b0e2ef2304c5b31422371431f869f11e1078e3af82911e9a084c7c98a712ad6078ca5445ed88ca00942f4806300d201d400584712b6655ac60a94a88017210c2ae8ae715d23e5c66b830d1e8a19943628bbd0fd2002a2f4c00310863a345168a2f1a9a3e5c66b8e3715d640bc41b838b0aba495438c8e23157a29ec6fb82cb0f26161c3f485b10bc5170e0ed80250873000c28e810f10e6449c11a806900ea0c3455a8ae70772157492a8719262d0c36001884318c63ab211ac51d1d1a0c346a68aeb24a9076e001802503b60a4411a843916262fc42e189c70ebe043c7c092f5145a3534286850f187e2bac115822723a6159421181f714c229c413f81a5120a04c449a80ad12c226c436189131bd5170e9928024846b076c11a93b303b608d4012850d07ea355422184631fce0c322dcc3b907764c14a7a45ad800616142c18ed4861b000c0878873224e3a345168a2b145e353466b8d251c26337471b8aeb077615741868cbd067a16c478386110c7d0cf600182fb140239ca186c00310e6449c2d982f30c7e433c65e91f90c22178a11ac29109d63d346aa81a7182a3104186809d2075076e9068025800608d4012802f00fe0cf442282630b5a2e0439e81da8b5b000c19e8845005e1cf4137433d80060f942d6833d13aa09ec32d82968b5b000c32d826e867b000c421802f00fe1b7419e87751e222d945b78b6918c6140c730949b0272161c08480031dea420219ec02f0dba01fc29f83e513be0a5c6f189f108e2129c26b84d50b4a03f419e81391d0e3bd22d2c27907a1166e280897c804b000c012865d07d11666148871f2076528460a89a086673cac6c38ba906650dce1a48dbf191d009619f802486e30e2c067cdbf2af5009601280cf046a0dc41b9858b8cb6000a1b9d09b04ca34144e98291113e35ec978812b0b1614141b987770795162e61b8c8e86eb4a5c3b9437180060094067865b09423d3423882651a0a274c14883711af6323c2b28aeb1a9a04f407e83730eee3cdc7f7437389b2135c4b9827f119240ea1b8c9d3113d0cfe32e8002819f08d47958d871752033c199cd4d15d628b47cb807f000621146b08396819f000c19980251e5635345b480cf1af64c2424789cd281a196c63d433388e24c22067c89f1fd6274c36e8774804b009406742d58006210c7958a2d1f2e0e1c631807f26120e5c38c8445098a)) (q (ReplayFast.packedGroup 6 0xa0b7c16f00051e368dd80028f1321a40014779abc6000a3b3d37300051d96aa1800283330664001473d9686000a39acb4d00051cb6a3180028e533d94001472793e6000a18dc31b00051c8673980028ba7174c0014709a80a000a378d42f00051ba69ea80028dbf2c3c00146d9a05a000a35acead00051ac684080028cb33cfc0014627a0de000a30dd0cf000503e607c80028c333ea400146179dca000a09ac1350005169e2d380028c2b196400146118e6a000a304cc090005180e76b80028c03382c001427784ee000a2fecf290005160e2c180028bf7184400145f98bf2000a2f4c601000517662fe80028b0b161400145cd8c06000a2e1c5fb0005163e2c780028b0f161c00145a99096000a2d1c83d0005166641a80028b2f20e4001456f9062000a26dc8450005119630a800288b3185c00144398c36000a1e3c61900050e9e63f800286bf308400142f7908e000a079c8410005002e0018025001625dc07b83f501e6274c13282f70ebe492c1af934908ca0e56148827f05023cdc0d393ec86bf274c73e42f78006009400580f707ea03cc13282f70a1a14741ca84ed083a36fc7eb42f7a676000c012800b01ee0fd407982651a0a13b417b841d00fe12840ce42f78006009400580f707ea03cc1328d0505ee157c5738ae515d6318c66e8d4d027203f408481031c6a214c6bd838d0f3a30fc0018ead0456089c1818c8718fe2e5c30a85fb109d0c0e3a5871713210bde1fa82651a0a11c42479433033b0a446df81a706ee2cf404e903b050103ce0018025001625dc0798465052206743af810f26923e0497a8a2d0a1a30fc2d1419d8a3a0672079c0f3035b271c73e40f38006002c0ce85130a3203cc0d68a6b187e3534573813d0aca040c38c8626835b000c03a8069033a14642898465044e06b409e8a2d145635346318e1315d6159438c85d30e96332a0d6c5190a26040c1d3862681e7000c012800b033a1434232829101ee0fd4079814108e228b461f822b044e056c0fb81ac833b000c23283970ac24bd4034807515ce2b945758103187e33746a6932713fe10141138a5f1ce621b446991b3131a1d2c49d820e81e7000c28c85130a1a009486780f7033a03f40848103078e2b147118abf082a314c5448a9f00220bdc1af80f306d2396c429830314d629bc19e8daa8607000c5308c530b0e1b0c59682272196083c2cb85f90e960c0c31d85b11ce50f1e00190cf114e0e9c5348a6d1e8a2fbc4b0897b123a246c36886c50fd2028a1d3c00301fa143401280f7083e38d442988a70206042428c85130456089c0b48c531b1227fc5478a5f05ee083c3328f2d06062fac73987e9074d067600185190a26433c09c8a2d145628bc2818c3f19ae384c7a2822b044e0aa421c83c7158a2afc5248a89033a0bdc2ab833d04690f1e00185190a26433c21583c712c217f44bf89810c8110e60018c3f044e335c0008005078e332c33192b0878f000c680816d085620d479695d51e2e1b1448e42a9800628bc71b8ce90dba464c77a890705510e9e2d888d3168d0dde1fa834884eb35ec2b74137800601d40348137219e157c5738ae515d230fc6318cd71c2633747a2822b044e0e9c8938ead106a0ddc3a582750c8e1b444bc43a7800621b4433879313fe17f410086150bb2176c8d1438d99ba52642ab433d8fd221b42d88b48846b000c65e88351ce63164711893b0406286c4b041e387ea4a6472d84ad06d22e2a0d6c1ad2076305404e81f4835b0a4413f80bd171504de001807f0dba123c2af8ae715d22bac61f8c631c6e35348658ef50272042408195b920dd002e012800b13a61194392828b01ae1e2c37480d081af1d74068408d800617e43a58ef88017009409b80d7138e0234031807f00d201d40d68fdb001614340eec1e32b69002e00584712b6906b614581ad034a4c72046c025011a14341d38fdb08ca06b614581e303b9023601285ed0bd23f6c04680c7834a031a06bc235026e000c012843901ae21cc031851d0bda0a2c867833d0cc61d2c60a81ad08e23c7a19ec003004a01a428e8873021e449c1c690cf0bda10e47ed828b067a11c40ee433d800620d428e8873021e449c034855d15ca2ba46928e131e8a0eec13a86d1114a4d0448e87e911ae0cf213ac00314ee09d21c6c30308ee1162063c28b182a031a11ac235026d09ce26d8f4c826f0a2c01283e9026e21fc2a889c70ebe26d423285a903c616641e3878b26e22cf4374802b2902240209bc46504e634142568609000609cc682841f0a1a0e3442184650b86433c09b866111aa1d443578cdf1e3e0424081893b08ee165c5624137826e11dc18185cd1c6104de2ae845915d6042409b45cd940a28b22e1c00304e6341420f850d071a210c4368867219e1e4c54285c320de000408482cb146604ea2e1d5bf0005165e00185af1492314c0ce85870d6109ce232827300c656d4001838d219e165a22cc0031d5a0c0c59485191ab109d68e6863e84e70fa41c6846504e61734421828b004a426c13a8a2d145635347cb8cd715d60e1c1a685c301fa04241e383d11af60b8c97880bf03de061c2ab84588b87210c2e18519197a1abe2d787511b89170e2ae84770b8509d600183e904e60e34232909b0b9a1664421828b004a04ec80580fd02120f1c6bd92f1018202fc1e8827f03de) (ReplayFast.packedGroup 6 0x1d7c2a892c90dfe0a4454c8c9d03521bb4762952d11f6125e20c84bc88831ff47878d4d1b0e2bac5d48cbf075e48e442788950a220efe6c58e94867302bc0178c7900fa098c0a08a2d187e318c5178ce91b0e2ea43fe8491152e0cc427c849107aa1ff426d85bd057a0f1c21c8891169e176446d86d52179041e0578107067212342b2938b1dd50ce6057810704cf00bc0a59490820f31e405787fd020e12348a58861175656c47d985031a7e144c28c807300ce04f41d79306820f1ff4017807d01aa13e2057c10704ce02bc18bcf811a9a2bac5b483058eea1dc436086cd0e7248b2057c0af18f1099e08380af2b2a099c429810f005e27541ff827b052e052c09e8a2d1456353461f8d2516d24cc490d90070456089c777844302be2cfc05a953b1589099e4ea8266820f02bc63c8107062e0c144dd4317815e39f40578c79020e0c163a2877116ca30fc115877116de140c32b92d7062d0abe086851f1dc63f0409c86432366559c01c880f1cd5041e05783e913aa00bcaca827b052e15543ba8b6516de2da45b18b670a06390c66e8f45020e469444f8e7d0f3a214c032859709f1019661f90cb04563bbc3a281e70272190c3208065039220142fc86c92cd9079e61f82270212040c6298b5d13d6316452e8af311a6164c71684c70d85041e05789d51cfa02bc1f489d52b2a09ec14b802f0aaa1dd45b28c63078e17643cc843916ce3d145b18cdd16de140c61f8eef0456432c080813900ca0724ab889eb0d922bcc3d185928203432c11385d9021218c4b368b5d11aa29748fb8e2c81b71d7c372878a819b17fc21c40af819a036c0808ae715d62bb461f8d4d19e608ac1138141027a1dd400980af020e050c50e4101820215bc2d182af03ce49541d785610a1e3a547118eb910b21f8c44a911d17422eac61f8503044e04f40578fae8203079c41c8141027a0404083830515ce2bac61f8c631a1e08ac21c92690036314a182d1d30ac2314c1d8801710f10abe98681e7805e052c0f3877500e201945b78b690a06343c09e882f020227fc6298305033b1f8c3f78c5881b7033406d819d055e0ce41a3c3dd118601841a2433989b608b419b8ae715d6318c6a68d0f078e04f43188892866f0ebc2b0856508ee3a9c26384c518e2089a164c2d305910abe03181e70a9509163868fd4833b42b406640db819a00bc0a5826307ca0abc872824509f103360ce80cd0d12043c7c0823f0fc61fbc6a6856f1d722bac92a83af1d2a143c97a40cd8882036c1ee8337118601840668344866f13fc68240db833a136c06d885311262e845d58f970a0634fc1c58141027a4b842b280150212123c50e40db833a0ce4220822d0aa226f43af84db136a26cc4a8894f066e036c24b433980c6496c2a5433792a2141421b842f068d036e19c83bf1b7e309c19b841d12021e6c20f95b31f22036c3ce848f03ee02b4775856500ca01c45738c531506383a24bc96f1b7e309c20e89010f361ae47628291091e3bac0318f6e845b136c41f8861045911060ce930d05050c1644a88970b462162141c19d1e1e35346c38aeb175211041828283092e214c63a889511261e743f1856f0a733ae491a449787ba13fc27684a90aca10742478dbf0a96125c1e943059e1e361c5d48a2b19ba384c6e3851f0446218477189272b4e168c2b795670609110626d82d5ab4235dc91a42c991860d12141c4ff190506764eb819d052e098c15684db047f2194406419d833a0f9427c84db200e13a427a85391b7e126c11f885311260d245d5806306d508fe4b7879706f906f640e8364833b405c6c38ba909f2136ca6f414f801627640d78e7d00162764012814f01ee06bc00f83f5102200a403f8135037a445428685130a3235ec70b8ac51d2a1e741698fd715023e841a582e31b7e0f3c16484d708e216943bf87870506061c72b8d2911420674084810318a6161c865815d13de29a20cec07f027228b45158a2f1a9a30fc9378ce9105608ac11390cb2a8a075a014c9d9052212e43808f89171634dc01480bf033a119c6828f7f088237c4443419d852206746ab95ed03c506f60d7802501ee007c1fa8135222a214c6bd823f05a63e8a09ac1bd026908fe2af8ae715ca2ba45758c3f19ae33746748d4d044e432cb268139060604240818b5d13d629745d6928b041d053e00589d9004a06bc1f480e91086053c7959309145a11c47cb838b056e0d0c1a5830105a9053e145814f097255ac11f8df081d30fa40748fdb26e20c0488a8d7b05a60d0c2578fb51869000e658800290f3555c00148699f96000a15fc2bf00051c6638c8002900f201c001467b8cf6000a427cbfd0005181e3038002860f0c1c00146c38d86000a425d49b0005211e79380028b1b163400148459a62000a420caa7000505ee0bd8002907f3d5c001443d887a000a41ecabb0005017602e80028417082c00140d581aa000a41cd2c5000520d6a1f800281eb03d400145b78b6e000a0a9c153000520ce7b1800290635714001482f9fe6000a010c021000520b6b04800290572b240014827ab9e000a412d205000503c60788002880b10140014823a696000a347c68f000520464bb800281ef03dc001480bacf2000a3f0d1d700051f6e7de80028f6f544c001430b8616000a3d5d66300051e9eabb80028b3f167c0014799abca))) (q (q (ReplayFast.packedGroup 6 0x154443f8dcd0c0a47742a581e3062e4dc4095802b002200b45c59481068a11c47a684c309b21b0409c844f16ca2dbc01e8d58889f1dd43b886bd0e6e17d47ce89b6807b30fc66b822b044e09dc385840f08a2113c3a08b6916c62d9c7218f450c8e199433187390bf24ef401e863c8c8f387448e89211142191c76e873f1596202440247418eea404470e470b8a623a9c56d88a716ae258438b8e3a8d8328b46a68c3f19ae2da4115877520221b943608be10c8e38ea36dc13d25ea28b46a68c3f15d6089c1d78565098e11dc7534605891a39bc6598eeb15da357c033807319e64bd46ad92dd2022040c39f8c4e851319ec6598d5f2675026604c8c79005e263c14493ff2849026663c80870132210c120813d021a026404380b110fe15444218241027a03f497283e91cb60d341c38aaf164e33cc1e3862f0ee109065168d4d19ae2bac5b489670aca24543ba40b1998e3b2204cc0b101321d1c3b88b6f1a7e39bc120859b89fa320a120c87f0482026c25eca091aa9090643f8dcd00be363c120830125a20e4493d4241825e35546df8240876337342a58d551b7e3f9211ec3011a3237b447c40998162373443f80870aa202648ee8fdb09fa355411e809b14110c5e2a5805f047902660588fa70aa2026418b8551050a35540d38b6b01ad026604c89f926e2154a18bd35302f204166aa80d7850a2e9c6bf40b1810e19ec3d880870cf61454287856515ce2bb466b8cf30eea404437286c116f236ba057c3f51a5621ec16992ee810f12f40578087062e31e2057c0b101ae021c25e80af020a0ec42a886050ac63c345758aed1a9a33cc09e901101fa301403e92e30b361dfc39b866d186233da1d8c087020a02c425e810d0c0a36cc09e41058162035c25e8745020a12346ad410581ae1d1408280b1097a02bc7c5856115da33cc52887730d7a13bc1d4c2851e9a1d02082cf79097902c60578e81020a035c25e80af07622b9c5758aed1f2e35346798141027a03f405886e515062b7c1d485310886323a1d4c0630a1a130c20884c5070e0e042d4801505964b24142877f0df214040bc8f728163035c1d88aeb1a9a050409e803715da33cc5748f4515ce318c7cb84bd0a26146405892e10dca1d145518a51143a00541d4838a8163035c0a0813d006e12f4246945d0db60ae41c583810b2e02c4a4346db9d2a388c6c48bb7016202cc8de83c70b2e04b475c87eb0e150ec606b8087097a0ec430285648d9b050c0eb460590fe26ec24683d987d2227a1d8c3af0a26146474a8ac515421b945b28b6f1f2e140c0a0813d25c200dc62980150c0a0ea61c0859706c9041606b84bd0a22145c08283a5a2422baa082c4bd075e2b148ef83d881af31e4043c4bd010e2eac69f8561020a021c5d5850317423e5c0578e8109b604f41d28386810f041406b84bd015e0ec467e86cd15ce2bac7cb8d4d1d021e5c51084db028204f4449908b006e021c1d4801507091b3625e83b10ac10f661ec87750d9a204c59f43b1820a12f40578e8109b61b6c4498aeb07623dea36dc50f0a2a136cad088930aca1b6c42c4797a4d2168c2d2913b2b1d1d765758aed1a1e33cc37281bd837a168c2d28b4f2b1d1b968088c670ee919ce679871a820b02bc0828e80848b225c44987e30fde215c3c941b3881e14c2082c4db020a2b9c5758c631a9a343c09e814106be224c3fe81b30ce618c400b8458836704145758d0f09b6224c06b8d4d027a2bb467981b2820b12f42b08105097a02bc28686e5050a1d7409e814101fa018c122877f0df205e4a3a477fa6a65282122c4db048a18145d5475d89b628b46c38f9718c62ea4ad0835f11261f8c42b86d5098a0e1a36ac793154a17fe1c383c701720d92163c77518ca0f1a0dec89711261fbc5a74105897a17fc163813d028206f408280af1d01041607f810509b6422c50e8015286215820dec4bd01ae0b1c09e8141015e3a0412a8511037a348491a41bd81fe44f400b801509b62a8436a8ba11f2e318c1c281bd08b11b5626d95a106be224c3f18eb9102a205ca0f8458858f12f405782c71d0114e61e983671e990b1e6a68aeb1b0e2ea45168f9709b656841af88930fc60b1c29c45ff81ae12f406dc6d5027a050c2478cfb04aa4b5a06bc0d7015e1c9425e80db0bfe1bfc9928a988e1b26f4a5345ff81ae354437240db81ae4c3425e40d7815e12f406b848d0bfe036c08689fa8bff035c25e8283891a3f448a540d781ae02bc14180db937a1c9414580da81af02bc39285ff05161c3437f854b182e34143bf8bab0a0604f407e897d0eba035c0e58c1a8eff20fc740470d897a1b544308e910dca2bac68795a70ddb169444946e5a4ae12f236ac48f1a9117fe05784bd0a3e3e2c2ff8f0f053a1bfc28f8a2b1a9a371c575856308e207cc0c38ee28bff147c2478cbb1e1a2bac0388d4d1a1e04f4ad383250b4a225c44987ef2b0516962d1856f18b112f605784fa82cf1fdc9ce4163896628040ec81d70312062c17d8e23076e059c0b183511a39041e4eb836e815f12f4057848d1a9202bc08384bd091a3bac0338073027a040c6c4856515ce2bb461f8cf3044e1dd43b88711255d14166318438897b02bc08393ff005d041e057810718f21ff4344444182c21b540ec4339844e493c41192a900a60e02083cc790672041c4de80af0882) (ReplayFast.packedGroup 6 0x318c21e85031a7e33cc1e3813d028218bc3b8803704fb09f4115407181e601c401782f706162eac5f88893112e53243a187bf1d720e94077430b8a0634fc19680ee85ef03cc016810d1e1e0c2c6c3954b048b065c3df82f6832f2054122916e80e3088c079807100fa53840a087e70fe628b46c38c3f18c62ea42de83c71126205475c8bdf0bf225346b9407181e600b40cb810d00e23c3c42e830b05121414516419781e6065a111c0f3005a088c2be802f0b7e224c44b885b10aa0bdc0618ae7187e335c39142f7851253f421c87a105ed16fe0798ba1175630fc6318cd71a7e08ac11383c71f3e258c2b285611a0202dc26785a1888a232a2bec22301e600b44308405047e1f6cb138bab24c609ba21acb2914de089a111c0f304450c0e281908e85131e8ca7e424597da2c941e340998936462a043ccef0f2d00fe01f86cc80e31e4442b810d0b860f1c5948b1f0a0629bc70990db027201741d88d9100e216fc57f8007144a07e4abe4037852e272c73f402d860600b404c8087006e10d4086824510c237a43ed4245821a03cc11f90ad027a0f945168a2b145e361c2819161187e318c6e38ce9175216f418583c71d8206f444982450fde17e42ec862d1b164f7c5ef8289114e24446d38e228a6b00741c24435806e021c21a88610fb62e8c7a28bab0a062e8466b802d01e636ec74892eb033a0c2ca708879020601c44ff8afd0c3231642c988d3123110d6181802d0132021c01b80f3086a225c5d48cf3174203cc38d8297139639fc11f843c886b1fbc3f180f3086a2e845d58c630a063a4462c844f8b860f1a21ac0f3037a224c7488865145a35345b4871b052e272c21e915a880b21843ed8bcd17550c0e016848f006e0c0c016848f1fa10c0e0de8d491d2100b60168037005e021c086830302790c5e2fc8458805b00dc04c808701e600b444b8ba118c60c2ca7084390206072e0848af8805b00b401b808701e6244c18b8ad4805b00dc0178087005a3f443ed402d880a00dc0178099010e03cc4328861005a159436d8ae70206072a016c55105221bfc2a5802c862f101414886ff0132152c01b886510c2154418b802d8752441c0164317806e2184432802f010e0c5c31886da880b101401b802f010e03cc688877516ca2dbc66b8d3f12ce244c2b24405806e021c01780f3080a225c5d08bab19ae34fc4b389150ac9101601789171222342a1d8c8570b8618fa181c0f31a9a361c5758ba906050e460798b6f16d234fc68783038afa09120f2c5f90e9624e41818b3883970424202402daad6152c1d4854504260a4460b875f03ca25f40e5937109b200b42fa95d71106570a18bc0f3078e0bde5928bed12cd0a260798bab17e2224c4ae8861129909d60798d108203209c177860281330264043803701e61ff4017807d29c1026601b808701e63ffa032c0671c6100de63c80870202210c13a803701325654017814b1f0a0b1c5b28b6f16d22d8c5b385c319ae140c7218cdd1e8a0a246fb80650bb2170c436863118b24f7c09c4289813200dc0438f8516de140c5b28c631f2e0404421802f02960b1c2e182890e8a09d44fb8e9122ee2a8c25384c30bfd040613a80992b2a04044ef82b5852e0ab2157c657039208aa080c09909ee021c01b8f8516ce3d145b18cdd16d2390c5b7850316ca1d1404c802f04ea565432b8dbb027a01c408189ff02020bdc2cc872110da0192080c099005e00dc7c28b6f0a0604f45b18cdd16ca318c61f814b2b2a1e6408082c6851302645ec42758132099e1338c788133026463c424190863e5c63186d9070e116420a87d10b8614d211ec3f51aaa36fc1a282d3072209d20f3c10d0eae147c6e38e131dc6097431e818b0bf2176468f41818dfe060204cc037010e026442182410c0e050204cc037010e279404c8dcd1f0a2d945b78b6916c630fc66b8d3f19ba08f41138289055e144c28c9211269e079c97f873483cf021c7c28b6519ae09dc61f822b16c6337463182b50cc617e40f3801b08c90ad608180871f0a2d9466b8277187e089c1158b6319ba5754465866102d2079a157c2770e8a27948d9855f0e3211dc11a921111aa38b2144c037010e279404c87451f0a2d8c66e851f23662da47218b6f1a7e29e42818b6519ae373413b855f08ee48441578726847b00dc0438099047a0ec44f28dcd19fa143444f8d7b05a6267493d423d9f4a3e1204cc037010e19ec6764037806e31e202ac0551cad00de04c8037005e021c0a5898f0eea2d945b78c3f18c6335c281823d1086432c425850b1bee089c77782c70b26133c38b80b7290908f64e483f91f02488a01bc03718f107c64218c3f1f2e335c054924f0b7a0e1c28581f12c1900f66b888431f02043c516875925ea30fc6318515060d00de04c8087007a210c0588241027a050433880372a320cda01bc03710862b9c5768c3f1f2e335c679822b132e1dd46808fb8807b42b401e40bd82be35e202fcdcd10fe08f402f8e5b06d21ee202fcdcd10fe04bc1b480bd00be0e6c169861e807b0264043828910fe37342a8860523ba00f407e8e5b16624a641b48df9184e0b3c780800f0f3610d42d087ba807b021c04c82890aa221fc6e6860523ba00f415a814319fa1dd45b28c3f19ae089c0fb84c70e16110c50b937102560b44780842f097d00f604380990512)) (q (ReplayFast.packedGroup 6 0x25ca026c0891f1e013403880890e8a0334690929e80e3022403886fb009a4224017404d809a35345b48f85011102c6a06869a811301c463c404d806201c401689cd009a1c0c25c940d1f021a6a026c03100e231e40a1804d1d221d143b98d1716dd013601683ff1f0212d402691390be60d22038c0890e8a38a443080890e8a01c40668d2d016101ce68283dd11863a4a038c08900e601c40188745045a1dc432b8b6f00c6140c7c083468187469c37140b3931a1c3c4c94089811201cc43080b3019a35346c38aeb1752224c44a856f0185033609e945d00ca3922059c0b1175634fc94f40b185ba1bb204dc56f11250226016803100e601c40448a2b1a9a361c6928aeb175221841168893112a168c2b794fd0f7a1f1404d851d021e0eea04dc02d0dfa273c1ee84a91a4e5034460879b1a0a37e41a3809b11864dc41e8408980e600c4038813d0282018c087822d068d01ce038803100e600bc0a5826310c603d427c407380e200c4131802d13a21b3c04482970dfa274425a86f71f6213a469b903b083a23d4a08407180e601c40168031005e052c79d8b65187e3e5c63184fb13a200bc59085bd09b64ff4066407180e201ce0868861027a28ac6c38dc71c262ea477189272a36225444980470d461f0c2e185a31cd501c601680310d0e1bf4026802f00fa05046c38ba9107e13e2026c4b50b9e13e2018c04d00e600c41338c79016219ec7644031805a013403889c100e600c4111855104ce31e413a87031e26210c05980ef145a35346318cd716d21e644b387750ee219d439f86e281df0a1407740b3908610e43b2884116520c7c1b5407181663e1c03840b380e6013401880b300e23e140c08b6e816700b44ed959507da414a039c04d006200b403880b300e627040e580b11f0235345b48775028608da0e5c073005a013493c407380e23e145b785031f0201c47c28b6f0a060134018822300e6210c0a08063047901ce0388f8516de140c5b28c63005a00c402680b308720f1c2ec813d028201cc0e54223a15a01c2059c9db07fe56542bb407198f20136018802d01e601c4026823f215a02cc16282750aa21c0c142822301df04f40a080fd00c61dfca13817908e203ba111c0f3145a35346c38c6316d22ea41e387710c5a1f6a077c2af0e6e4b6a059c04d215a03cc11f8031005a02cc111814309bd01360388031005a1bf4077804c85ef3104a1381f50a8a40ecafd94a081df03cc11f80ef05160b144e1855105c255ac4768c9b19ce138c20c841b1a6e12ec7c942c581e621844498bab0303140c69f8065027a517408192ca81df0434185813d175635343ed94c915d6362c077404d80620b14145802d0dfa03cc11f804d13861d7c2a882e12ad623b464d8ce7135a34a427183cb18ea29c42e487b50d6e17d2026c07100620b14202804d03010b1601686fd00e203cc018810d027a28b46a68d871f2e2bac5d487db1d82225c430885d29fa270c3d2838b0952311a157c285027a050407e806303ea12c4548924b042609fa13ac1432921091633786e2844703cc016877504ea0b1c5b28b6918c6343c21c88930f4620540cbc7bf29f902ce03880f3006200b44f380730e06152c8d682850e92445c2cf8b6516d2216c42a8c631a1e10e4144889680e7050c3ba82c716de140c69f813d0282344c05993de80e300bc038807d00e60b14605407380e600c4038802f00fa05f4151802d1fe2277437e80f329c205046c38ba90fb61934429819705be0b842558ecf2ad5065e017807d028228b46318f97145603cc0869181070e0e2c1e380b9063218a44ff8189141501ce0188071005e01f40be82a3005a3fc40798861107e2e845d58b9f1f2e318c2818cdd00ca04ec8059181070e2d7454f83c70b8618bc1b284c5236101c60798031005a01c411f89c5005e0f941b78d530aed01c601684b501e600c443080670dfa0a8c4ee8d3706de043c22987db055a2e845d58f970a0604ec0318da9071611ac9b34067805e03cc0a5837a806f2d6454f4031806200dc03892c900ce4c347c08a2d1a9a000c57585650cf631e2033c02d006e019c4e0803100e201cc790843d145a2b9cae581410aca228418f879e80e700dc63c4067806201c401b8c791ef24cbc7c287450a2614646af8b6516de195c38c8c3f0a0601cc0338ac5044e501c09e4071806200dc133403d98c60f1a018c071005e152c01684b90e0600dc0cb89c1118e4d74693803d07d247b458b80311fc1065e016803700e200bc9428c7880e301c401b8197021e4bd463c8515100e357a0cbc02d006e49e4038803718f24cbc7c287450a322d946af8c3f055d01c601680372b2a01c44218c79032e155490c4197896a06ec29f83c3078a2cf41e7837680e300b401b8c790aaa1dd45b28c3f18c6335c21c90cb04563bbc30c89670b26466c80f4037805a03cc1118071006e091401782f7112653240cb83a5027a5174032810312d50e960798a2d1a9a30fc66b8aeb0456530c5c9432d8e262532122c0f300fa05045168d8718c62ea41e38893259227144328543087a18b41ef8b870cae0a5a01bc07101e600b401b802f048a0bde0798ba1175630fc6318cd71a7e08ac11383c712c615842b28d01016e133c38b85a0806f088c03880f3005a00dc122c893048a225a01bc0f3047e2e845d58ba9187e) (q (ReplayFast.packedGroup 6 0x1d6005802f00ea13dc248802d0dba2004040805f1e564f5c51782e505ce33a454b8e372326075c8d0833102a6179416686a3189501d611b83f900be0a5c4ef83ad005e00b400580810a7e13dc27c8e8509ca13c4221845f08c2117405280fd027201d443f8ede814b07bc2f583d080eb00b430d84910dba20040408a2d145e0aa461f8cd71c6e10441138ef526f208d2005c05f046e00b4005805f005a009411b89df052e1a9407b82ac80bf00b403a808100be042c052812f01b600ba097c02d00ea2004040805f0c9e28bc54b8d9721f238dc6748a2d187e28ac08586dd0922082c79983d503b2179c98b858327e205cc6c18a3713d61764aa640a580be00b403a80810216029406dc51b1c09029602f8075005a0204400864f145e2a5c87c8e3719d228ac085802f0dba12441058f330bce054c1ea81d90662160c21382cd14f627ac6998abd0bb20d641048a1480eb017c11b802d00ea47844c7407580be405c6a68aeb1dd2017c01680db202e28bc6748a2b08a608dc085802f07fe01d403f86dd055e464c8728575200e13d422180a517d204ba052c02d00fe00d42d9818914160b8c1be834906860b64052412fa02e505451640db80be4c3411b805f08a60fd40179161055e13e204bcf0705f501d6151942480bf036c0178275046e017c0d68c0480bf00b418f805e80d3161c21c405f81b600bc08692f501b608dc03481ad021a01d409c8d4d15d628b46318f9710fe0a7401783e90a1a144402f8843246a0e1c550834d25a2396c09780ad10460d9202fc87f00be025c25e407581b608dc03481ad021a0a74017802d00c601d402f875923d604f45f88d4d15d60ebc91a8a810b7505de2d685e680bf0fa402f8c830a9a05dc2568f411bda016c913432587d234646bd4069805a01a418fc0db005e3614850406981b600bc13a823707d201a44e99223035b036c7bc802e80d308dc03481ac826f10f4683406981b600bc28f802d0c3604343ab90d103f604dc15f847700d204e45168a2b18c633748d98284826f00b409b8db4820f00b42c18587158a4ac41928bda80d300bc23b851f005a01a403a8dd512e1036e06d8491005a200436e807f020e05049eb8a2f19d22a5c71b907d03b2075c19893cd1d8e062421382fd206628e4544430b87da150443f857f1b5213cc27b846108ba36844d7882909c1041e06d8491005a200436e807f020e05049eb8a2f1a9a33a471b8aeb23263114778410781b61244016807f046e0fb4758810d027228ac51785031b8e384c6749223005a1b748d0807f232604343ab836b0a4a427206dc107046e036c4c74107846e0c7c4e98395020e0c2c73e4395846e0c7c4e98e7d005a01fc08681391456371c3ab8ca307290e660fd825c872b00b403f810d0272140c5158dc71c2628bc674836b0dba1d5c6d38e37145a30fc1ca93792a190e5611b831f005a01fc4e9810d027235343fa891307b220ac42985fc86d700b436e810d00fe1d5c6d39193158a59348d083d5217a2cfc84e81f90bb201744bf8ad8863f08dc0d68237055e0b14185c02d0a3e17b2162ceb106dd0abe01686dd00fe043409c8a2d145e30fc6318ce91c6e16f439491931dea41fc142ce951c463ae4390844e84eb48ac01640b391ae02cc6a1426785221d7c4de871d136626d476286b90cd5093e4de875f05220a041ca81a91e6e49f2122c213075108fe4538e94846f0cfc01642238ff603cc58a4181805a04f407f932680ab09fc02a8a7081df32dc76540cd918234a2061c4ff194e107203ec51b1b6901c663186c30bb21192028c6fd009a401c700849f11de506c85f404d92a230348bf403187be4112016c02d0062013402880710e063edc03e8f81145a353461f8b6909de31e480887710eea1cfc061407d805a00c4026807100a21c0c7db84c3005e08f463c89b910fe151c7658a450e6e1dc45b785031a7e03342b294c3140501c60288c79028648640188051005a01344dc887f28b24b245224051809a00c401682230e06014411f84db01a901460168031009a088c11e807d00a201c44dc80ef0aa20604206822d10a608da11ec7031f7d08de26d8ecb1f8a1cdc1a685f10ee108b626d80f5108a21e439f87390489088e03e92c900a1060638180d589da3eda03ec031005a01344dc807d09724d74aec407d809a00c4016807d09de1bac60c407d80e2050c1e08051805e01c413a8031005a013425a805080e300b4018804d01aa01f403886fd137203bc148875f030250447c088ed1a9a34dc5758fbf08e230a42b141cb89de3eda0c0c6fd13720a443af8551282223b464d899b136903be787810d1a9a361c5758ba90732213cb3e94c325ea144404d40d580fa4b24038409b9c463a543c98d8b013501f6038802f00fa00b4018804d0dfa05046c38ba9109e59f406a8689047e20bc26d85a5109a3ec45528db101de060414b875f228e504460689511935060603e81411456384c432810f00ba34945168c3f0bde1d4c59f957d03f6093c0fc83631a110356017802d0dfa00c4026826309f20354077c521228d0356038807d0282361c5d4967d109e28bc6748a2d18c63e5c61f80d50113136c41185bd078e10e458e884d1e3a17643378afb21b214d42c940718062013401686fd1832254420c8071047e136c27640719372320c6488c9b193a) (ReplayFast.packedGroup 6 0xb4017807f004a0fb4087813b07fe28b47cb8767145e2a5c05b84851fee0ae40af859707020c9c4238f94816f0094005803313a2011436783ed021e00b4017807f006221cc04686af07fe04ec5158d251d863c2c5168f970ece35347118bb70cce22dc4154045801600cc07f800b004a00cc4e88031005a00bc03f8453016e04343ab81391456371c0228ca30e7901164e88706804b002c01989d1006200b402286cf2b12009407b84fa808b00cc005804501ff31ec8a94045805a00c4017807f0282361c5d484db195e00b40228031005e01fc0a08a2d1f2e00cc00583e5096a136c1b89006815726d4476956b14b100ce016802f00fe05f400580ab00660a8c81c85730e6102ae016802f00fe05f40058237006600c4421802d005e01fc05580b7021e21cc09d86af011a28b45158a2f1f2e349471b87670db240bc7618ac51c462cfc32485830da616c42f040b787da4112055c00b13b60dbc22986a4806700c4421802d005e01fc07b816701fe070c0a0960b145a28bc61f8f9718c633a41158227070e1b641e38161016e132c38a8033131e232c107847914ba1b34513819116b900ce01880f7108600b4017807f02ce03fc0e18141145a318c21c8581015630fc115815b1f2e0e2c15b8033070e0f1c40e82270e2a132c05b81f702c21d9c5178e371456384c0e68297041e150c3af8a5d14c609fc5b6823526e10736018884301ee00bc0b380ff038600b403f8141145a3e5c1c38c63078e30fc1138715099602dc11581610db21d9c5178e371456384cb058d1d021a0aa40e6847904e90aa640e8715099602dc86c8053239a0bbc50841c380162714018802d096a3a8c01281bb07fe263c73e887b021a1e1c397857f056e14f44924167801603fc4ed80ff006200bc421802d00fe059c0a0960b145a28bc61f8f9718c62a5c3b382270db20e1c1e380b709961c5440e873d1196083c52e8b6d16ba1fb4175416781fe00c407b802d004a114c0e140ff806200bc421802d00fe002c0a08a2d1b0e30fc66b8ba9172900c6016802f0062050c814403180162774018829720da059c1fc403189ee00bc01680ff0062511c5178a2d18c630fc03f84f90e5207342de8479090a3a541428a810fda0ba42d883d6839b00b4a238a2f19d201fcb268e371456384c5168c63187e042c2de81cd2cbe09d601687291c460a1411ac7ed10e21a0a0e6c18b05ca41f494d86c7233100c600589dd006208d40e684f9038700b4017807f021a04e45168c3f1dde070a11ac02f01fe08d42428479001600c4016807f1e5628b45178d87187e318c54b8ba909f200b43ff872901e616f41e3843911223a547118587102a2a043c987cb299508d6005803113ba00b4017807f02ce043409c8a2f19d259340e681c309f107364ee9450838700b4017807f021a04e45168c630e5217f4429945882cf03fc01784f9005a3cac6c38ba9101503fe00589dd096a03fc15a84531cfe21f400589dd09ee03fc15a816709f200b4017807f021604e45158d25145a30fc00582bf0b7a0734293844710ca0eea0b3c0ff0016277425a84f7005e114c73f84f910fa00b403f810b0272361c5d48a2b1b8e28b46318c3f01e6059c1e384390d8e175c448882d238e070c81840ff801613dc27c80ff057e09bc11a8a2d187e16f491d81cc846b002c4ee9063005a00bc03f813901fa15a41e241cd957a2b3c24a40ff801609bc4ee84f7005e00b407f81bb24f24694429879d0f6d03fe00584b5039a1af4348802f005a073436386d301e6002c07f8a2d1b0e30fc6318cd7175220cc1e384390bae185c446885b1fa6028c2d68bb312ba407c8e340ff805e00b40e686c701e601fc86d813901fe008c8cc83a714d62c9421c41cd81e600b4017807f1b1a059e016807f145a28bc61f8c6319d216f41e381d92c9a075c0af818b0312063407840b98b1600b2005c237005a497c0054075a486179202fc73b0399012652587208017002c024848d017201d40168801010205045168a2f1a9a3e5c54b8aeb02ce43e49a88d97065e156c3c1850f0b2e4242024c02f046a13ec017800b092200b436e804900be150c14b875f00ea20040408141145e34e42b893d719d2075c0c386a31e36130ca9642358016124401686dd0172012403a88010102210c087813b145a28bc7cb8a971c6e3d1481782348173002c11b805f00ea012413a875f10fe271c2a889b5005e0a5c1f6830b1bc6433423090068093002c03a802d1002020405c8049091a147408788731d1a49045158a2f1a4a2a5c0b39014809300bc02484fb001600bc24880b900ea00b44008081021e21cc09d86af145a28bc1868a971e6501260058491005a1b7405c80751002020402f8141145e353469c857127ae33a402482e5088246840eb93170d463cd478d89470a46080c51141ad8b0e178a05cc00b005a020491480b9001601d40168801010200bc36e849109f6401c0a08443145a28bc69c857127ae33a454b8e370b6216cc2d784412342059c77896210c06490c4a283550b2e4a1a05cc0751086002c01680810c3605045168a2f0a063e5c6318cd71c6e46041c383c7233e142c97f80b91276436419e81ad020108d61988b75065d06b6016880101021b142d785e4825f0a2c37a8179013a525a06dd03b294101d6005827500e9029643f855104cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca41158d4d15d6494c5178a970032156c286850f14e209fc0d28131015a04fc213816906620c9c77d87ed05ce1664313413f805a1ca40878019050a232c4388711248d02760058237003204d41488701013a50b409780af207604ae682897d14e24dc41099390813b002c09a8701046e276409f802d005202040a08a2d187e002c09a870100320a4411b89d91b9a089c0fb81d90ebe21fc21685511fde09fc4da81a5034e04ac475830f0c222adc04e84b12b550766012802d010205045168c3f0456353457580190ac215942228513057e4a7c0e6ca61038f01c40e1c5870b064ac2055c0190516002c4ec875f10fe15440554135804a4b2401440e996f600b2057c4b1204100a600c8025001600b40ed80af052212e47fe8fdb046e276401481af286a4e92014c019015e002c11b8025005a076c01481c2815f0064012800b005a08dc05780e9035e3a02057c00b046e0fd4012802d00fe00640ed81351022071c08781af1d1a28ac7f58d2510a602bc28e8f091fea0eea0e3c00b13b20fd400c8025005a44546bd82d3068a053c4614033804a00b403f81411b0e2ea46a68aeb072e4c2401985130902071a074c025005a00640ed800b13b203a20e3c025005a2fd474a8fd3112622542b79112827321fc4d78951224a3eda00cd0ad0031029e82f80a70f1504364e78107a0be323c2518caa8033006480b8d4d15d63ba401240cf9a6e01f647589248033002c00c89cf019e1c040838139038e1c9414e878b2d0a01f482f80a7a17e22fc8c8892c80fb043403e802d010205046a68aeb145e38dc5158dc7145a3e5c012851f0e7a3b8c2ad825d082608140c38471099607cc8078381014e0aec19080351b1239a490741c7801600644e781070272071c06781cd08e202da0e6c02d01023bac01241c7821a01f40168081028228ac6e380250a3e1cf43ab8398827301f4083802d010205046c38ba90217136c65741078016033c3808019097202c405b807d004a243c01640b1939e02c2067c025005a033c2459308819f00b403e80251e5635345758a2b1b8e28b47cb80190016042c0838a4507d2099428f8757021a156c12e84710272130c265841d019e0e0209cc0250a3e00b403e8f2b1456371c086875704ba3b8c0e3818d0312062c6a68aeb2af228bc71b8a2d18c601fc0058ebf03ce10545628b8f0b6229743d3820d0cce17642c1878d1006179a085c02d004a3cac5158dc7145a30fc00c800b020e2914771818b031a5432083c02d00fa0ccc0124019804a4c3400c807d005a02040a0800b027235345758025039a156c238810b138628b461f8c6310863e5c1c583870db211cc5b9807d0b7a041a0e6c01900fa00b40408141004a210c5168f970db2318c288951d03032a8409ec387078e208c10b4107820e20d200cc00b021612e4380807d108600b40e682bf030227641f48eb5021a0b8c3ac813d056e28b4515834b187e3e5c6318063070e04e45b982350456089c4118449003249bc02941818216009403e800b005a243c4e18b7303e228b457381812a3a15820e6c00b021612e4012807d108607344ec83e9021a1d6409e82b7145a35341a58c3f18c62bac031855b0272144428b830716e50736085802500fa002c016890f0aca270c57381f116e5042e012807d1086002c016807f05ae3cac5168a2b145e35347cb8dc71c6e2bac0e6810b0a3640bc6da95791d7e11d42458313038e1b4c363825f190a095a0e6c1cd004a01f4421802d1e5628b47cb838b1a9a2bac5178ce91456384c03f848b0db2460415e855b0a22145ca8e8abd082a44f451b8bad17ba09042c182752066073c0ec8189031a094c2e588270c7909d6016807f027201f47958a2d19ae318c61f8843015209d4411894c84eb002c7ec822a846b16f418341cd80fa002c016802505ae01fc93c8139a4ee009203ec07d046a07340058237027259dc13a847109b908d611a81cd001608dc09c9677004a00b40408f130cf63b4a11ac1cd001601f411a80d4852f00b43948285212245c211ac025027209d423f847308e208d4005807d0e0200b40408d8d145a318c61f8d87039a08dcb3b8b731a6e16f44688729050a1fb417488710b621f4a13ac025046a146c09c802d01023d3a03ec0250272122c0168081021a01f411ac1cd046e002c6e6887f027259dc44f41cd827200941d0802c827f4e6488a940d1af504e6016858b001604e425c823713b21c0409f8995038504fe11b800b13b204e425c87011a6e234408680250a3e114c3ab800b13b20fd444f83f510a635ec4c982d317fe0c0c1a54139805a162c016807f021a08dc00583f5004a276409c81c30a3604fc5158d25113e00941fa88531a560eec16982e31dee0d0a0e1c00b13b23c4a09cc00b046e2764229802d00fe08dc00583f5027244544298d7b11861e741698ca50bfa0d14336846e82730434016807f027228ac11b800b07ea007c90880250a3e1d5c0868dc704be3374709800b005a26443218993127605f62d8947282cf273488a40ff952234da06ac70101a902de38089c31f1224cc2ca404596da3ae454f8e9506c6062c0fc8256806700b42d187f129c100c61ee899d06850096016802f00fe260c005803313a2009402282970d9e226c27d80310a861d7c63d89b511da5042018c00b0066274402286cf0062) (ReplayFast.packedGroup 6 0xee01085130a3200a407987fb01d221844468ba1173e2e8c61f8c6319ae384c71b8f451f3e467c13b92eb12ce258c3938cbd17623c5c8e688a7122a260477a85df168a00ec2c385d281d303cc01080db9ade00a206ac00b0ca901260109195009102c624780af828633da024c00b009227a2055c5f91461012601082230051008627b800b00420fdc0558293009241b44ed80f300160fdc149906d13b600bc1d1837a8093002c0558021005e0e8c057865521422da45b18b671c86398466e8f45009202c4105802d017a1d14686831a817b1c64a2d40b98aae4de40e286c88163002c0248021005e02ac057865521422d9466b827716c633745b48e4316de295c61f83a30fd21d14439937d016216643908eb9149602e405e88d70a5238b205ece950e32057ca6040b990e633741c68557045614a40c8815d02be0c6a058cb770e4e064c2ab40498016008401780ab015e19548508b671e8a2da47308b6f14ae2d9466b83a3016202e424880830d9224842f286cd11ae234c02381a300921c9a05cc00b0a7e04a414982ad11322dfa058c00b0a7e04a41fb880107260f0a057c00b01560a4c010802f074603cc4f087750cbe0ab45b38937127212443fe937e815700844c780f311e5008627b800b004227a2052c6c72a0100860178021005200cc046c7fb0dba03cc430807f911a2e845cf8ba319ae38dc7a2827712ce258c9758f9f233e24ecb1e8efd239a11f466685e5038a155a010c0f3005e01fc010802910c614b404687ff010657ac7038ba1175630fc54e8af510f2089c115858701790236005807f00520fdc15589dd170e00842968863005e03cc25a8e8509ca13c43ab811d0886118c2338081111a2e845d58b9f1a1e335c53c8e1319ba07944b3825f26ee0a94a5a8cc90b6251cc4598b548103269c69b83430de610fa03fc00b005e194c43080f30dba1fec4468ba1173e2e8c6318cd71c2638dc7a2827712c64bac7cf8d0d041624ec3f0902b2c7901960059085006a189a019c00b05560fdc4ee906c805b11f485c40298016194a012cba1175630fc6318a57078e41f4078402180160aac7f8400b8172002a00cc41920d5002e00c800b00660a4438080a5004210b43d7956b035202bc92591070839008605280190066002c11b89d9005a01fc04080250052008428e8e8d021e21cc5168a2b145e1abc0468f971a4a384c71b87891e164a849d383b907763c1c1a9835125521ecc39290250e6e40ec77c816f0cda05e472588270f3a00442d34021801608dc00c80a513b200cc3808065204a008405840658016006405280330e020a443bb956b035202bc0954021814a002c11b89d900fe00cc3808019052200a40169025207605e403282f701f60874136802080cb0064005823713b200cc812903b0cda1cdc0148843005a01fc0408471152232dc81f84c309aa02ac06a8aab155e2a5c6c3813b2016019407e92a9064e0b8c1e8889b07b50356014884300fe0e2c36c8e2301aa219c436879281ab00b403f80810052035495481090b66371206ac02d00fe020401487d102063be2055c03300162a44261807f005a00a44218025010211c481f840f0a3215745738aeb1f2e335c6a683872302402c0328d8918a62ecc55188b926de0d92052c02d00fe020400580330e0200641488141145a30fc055875f085a08ac0ad80a5282218349ac8df0814b0094014802d00fe02040a08d4d15d602949298a2d187e089c6318f9710861b648179183027d0296014802d00fe02040a08a2d187e002c00c80330156089c66b8c631f2e08dc4ec855110fe02944d98843126a0e1c21c89650996160c3968037027902ae0128029005a01fc04081411a9a2bac5158d25145e02ac28e810f1e1621ccaee94790d5e02346ed93a7262e388c423816b0ccd02ae019801900fe002c0ec802d010205045168c3f052202ac3bb8c9d045606a40ad8fef19b612c468240ab846e00cc00c807f001607644ec9025207650d403f80330032002c11b81d913b2409481d88bf12a62a42010c02128f901fe0148025005a00640ed80f7001600cc25c8701046e03543054059857e26444c9893b08961262019c025259202ac02c8019004a002c016803300fe06bc086407f80b200640058033051600a4012802d05ae1912019c0ab003200b401480251e5635345758a2f1c6e28ac692807f0a3a55e40198bf50c421b4c30e40ab804a4b2405540b1a07622fc6478d2708c234a2055c059005a02c419f80aa8163002c63d803301aa0164005869f0161035600c8025029e00b204ec843106e1e0c3f681e080b30094014802d1e563534575801901ee51ec0ed4029846e002c4ec81350e02006414880d51d02009402c82db013a21cc28e812f0faa50b4057810f005203a45168a2b1a9a318c66b8d2515d64a841dc855d25fe11c414b8ce31c31016600c800b026a1c0414880d5046e276409787d5285a02bc016924b1d9e328406d887b00b2171206ac00b026a04c406a81350032002c014809d004a00b404081411a9a2bac9298a2d187e08dc087870105221474784887328f211c40468ddb016a08840ad81e6826300a404e8025005a02040a08d4d15d628b461f8019046e002c09a870105223e0c115875f02b604c423881e79be24c3c0fa4131804a00b40408141145a30fc11381f718c6)) (q (ReplayFast.packedGroup 6 0x1782013c027004200ec02b80491f0a2dbc69f8395072e006428e855f08ea12043a28b6319ba11c45b48e4316ca30fc0d7834905c60ddc0f280d5045605740e081c90636046c93740278076015c01080491f0a2dbc69f8395072e006428e855f090211d45b18cdd16d2390c5b28c3f0e8a038c18f822b006a057418d4019835e0e8468282cf0032064c01343a1825206bc1ac83a1046e0da40ac8e5a874304a40d7801905364a621ccc5b123cd0e5e01d80570092050c8e28020872b00ec02b8021009203cc0a1865f0eea2da4687889312fe35d2160c99307761f3ca394049809203a2098ccf10fb5040e14c812b01fa0a84168905c80930124081802080c359840fc8c52809303a414b803b00ae00840798049052a04a4014806101c604ac4308063072a122c3ff883117422eac5cf8ba319ae2a7469f8e37065e4de4171855d0a1a146413a83d1069a37e42b688850f7a258c49c813102a60b041cb42ed9d8e0bb41cbc6d3265904c62d6813101450e56094865d0129002e0058c0e8727002c71e437b80162d821bbc00b12b10dc60059034810b002c042424d801609321b5c00b0b390d86005886e86b3002c1c9433f80162df219ec00b0d150cce0058dca864b002c5dc40438016010a18fc00b2109015e0058056861b002c5c2430b80163572181c00b08f50bde00595f085df002cb0a42eb801651da16dc00b0af10b66005939a85af002c44e42b58016428a0a3c00b028d0abe00593d0855b002c83342ab80164e02154c00b20850a9e005910a824f002c09342a380160a9a092c00b02490a860058dd6852b002c14a429f80160a8206ec00b01b90a760058cc481c7002c071429980160fca14bc00b07c10a4e00583fc8117002c045409f8016027a050c00b01410a460058d98851b002c6544149801605220a8c00b02a10556005815482af002c0ab428b80160a32143c00b1c9d09d60058f688483002c65a42378016348a111c00b07cd08760058400842f002c1fb420d80160aaa102c00b052507ae005890283cf002c14c41e580160a1a0f1c00b053d076e00583ee83b3002c88741af80160fea0d1c00b0805064e0058ae28323002c1f54129801604a20c1c00b1c7d05be0058cac82d7002c0f54159801638ca0a7c00b1c5d05360058dce828b002c66141238016048a090c00b02410506005814c8277002c0a240d38016034a08fc00b023d024e00580928257002c0ac410f801630b2030c00b005200ec02b802100c2122c7e8883080c3002c010803b01e6012402b8861052a00a4094806100c6348c05680950a1a341420f84af0876043c23a812b111a2e845cf8ba31a1e30fc66b8cdd1c6e07944b19379127646dc996412b801603cc01d805700421f943f8813f12c62f9466e898d11a224bc3c2892a821f002c010803b00ae03cc2af8ae715d22bac66b8ce91a1e259c975964d1cbe223204ac00b1a460da41f083d1066a30b2030c00b1c7a4214180806115c502062578d048093002c079803b00ae008428f8049054200a43ab8861021e122c23a848101f6018c040888d173e2e8c66e8e3702762642040c00b00420124071803b00ae0a84014810f091603ec0a48d2306d20254240847110c21d5c07983e10fca1fc4018833507a23554275846701021e143c0892f1142060c12181f70256257c09fc9371276413a095c00b0076015c010851f17e22f9453c8cdd04b6264c4c8893b28e5043e43080210a3e2b0400588610eae00ec02b80210a3e03cc07d8d23015a157c5728aeb1b8e337468789932686264444695f5222624e449d87e514c22f04106825b0316552207dc00b01c60f840ac890305a22674b0a4049801600ec02b80210a3e03cc014804910c2043c23a8481027e03ec09580ad1a4504fe430875701e622345d08bab1746335c53c8e3712c646ac49d8ac5025e04ee9bc932d026b160c098c6d30bcd04be03c806d18a504ae0058471004200ec02b80f30a3e01241f080fb06920d2c05683011031043e0058861004200ec02b851f01e6157c5738aeb187e335c68792eb12ce223488987f11766043680f822a8213160c45c40fb801600ec02b8021090211d407980fb17ee335c9758963222634ea07dc00b0fe21f9401d80570042120423a851f01e603ec3a7875502123afc49d81fb131a258c8918bf102c229bc1124109978a1e4c4738e8a81f71f94010851f25ce0d82024c48b0ffe4a4201dc021007603ec06a90a116de34fc7c1800b0076008402480fb01aa42845b78d3f021233f42af8471091a32d4727908506020dda084c00b009204a401d802101f603548508b671e8a2d9466b86d707f6143428c8513021a043c084848d03c6393c1929084821302f413b8bb102122482087c00b025220041c98e4e821b00ec96c8020821331342cc8cbc820703cc82840fb807603c607996268077002c4f4802100761474079886300521fec4478ba117562e7c66b8d3f24aa0e3465e403b801600ec0718049052a0f84094802913d2056403187fb01e621844468b9f175634fc5d08cd7004203c400587fb01e621844468ba31e8a38dc5d58a57173e038c02480210a1a214424786dd017234340eb8baf1d5d03de3fd95c08077002c4f4803b004200a407987fb10c222345d08bab173e335c69f80f1871a157c23b8cbc807700ec074c00b13d1) (ReplayFast.packedGroup 6 0x2e8c7a28ba118c63e5c26d85131762028a05cc0e70ccd028e09e8439078e2a7c2c185f9144d00de10689d70afe126c803402189f2143411182af0a3e0a5404a83590725007600e80370a3a4cbc0104093813e11c4246870303ea07cc0ba81a505420a44095840701a900fe3f48eb8804300dc010884301262bac687803e812700747c18036811b210c8c086d922ca10e462a8e26807f37d40744037803a00dc01f932e81030a2c14e809304220c2c940827e807f00742898519004200fc01b808116ca3e12040c8431f2e318c36c8059a9ee04f201fc0370e8a0234010801d1086088c01f82410102028c25c805905160a1c84d834906960a446df8c27056e00ac580830d1fc21dc40c381a916ca2dbc5b18887187e3e5c6318cd71a7e24bc11582270712208c3cc884b0e52157c35e8d010cf202d4a5991cd08962b2a02cc081014600fc01b8745011a008400e88430ee22d945b78b6318c6335c53c8d3f19ba258c2af893b057e016424c886d0892097c08c8626814700dc3a2808d0042210c36b876b16ca2d8c6318cd719ba258c4b38df72366229439380a30aae066c3134081807e0904111801d00421434157851f0a320dc414580b9010212e484d834906960a446df8c2700560c340078fe1035203044438e5b113224aa040c0370e8a023401088430dae1dac5b28b6319ae32f43498557030e1d8a01fc0370e8a0234010801d1086050c3b8865f16ca2dbc5b38937127224ec6318cd71a7e3d144b3810d023e06ec0108843003a023401b81430cbe24dc49c87450ee22d9466b8b671e8a04345b48e4316de295c6318f97187e24ec111850d0a3225fc0e081e5007e11c415f8a8701023a5411b8aa104220cfc1b28dbf2af60e0a01fc1431086212c16387290b0e160c2ec8659004601b401f41c190863bbc11582270e5219640af8d4483770084421801d011a00dc0a1865f126e24e43a2877116ca335c5b38f45021a259c5b78d3f18c624ec28f811f8abe0afc75f8bb70213212c3948108821b050c67e848f0a32468c3f48726806f00dc07440e78a32039a01bc10d011a047c0468021108632bc5d08cd718c63e5c3ff88611fee1bc4285883310f20e1c41189670bb224ec2c18365006e22e208fc0211086007434a8cae821b02e407440f19b7e0f42063c241050e031c14840818252088c421839305221ecc1c38301056e0d341a0808107a102e6046886100421f6c5d08cd71086258c49d803b90861f6c5d08cd712ce318c7cb883310f21ecc09e8587085200ea046c08d01a902ae4218967021a1864425408d81e200a2033d2cd0fb5008e514811e803b0084421802f003a008c3a2814b0ed62d945b48c3f1f2e318c7218e6100ce263c102808d034621cc05c80830156054c4ed860f230236a477786df0cb21fb408d86b08173019c06a408d8046019c4c782050e8a00bc0a5876b16ca335c6318c3f0042210c06a81290a7e02ac4ed808d055102ae0118745005e052c3b58b671e8a2da47308b6519ae2d8c00e8021108620040e0406780ce008a046cf9f0a16259c49d807e80eb161415e8764804703a400e802f0042210c43087db17422eac5d18f9719ae2a7471b8023230600a43ff808315ea04cc4b1808326f2210c49d932d28c21b4ca37402390c2007401087db174638dc5d58a9d1742335c631802f1086008c01487ff010604cc9bc807513ba0b6c28584710c120bb41974075805e0074041886100421f6c5d18e370ffe4de47a288430dba00b45f34023803a218401087db17423e5c421918103222e8c71b8b9f1c26335c6318c3f005e1d5c54380290ffe020c9bc8023208a02ac285822b1066259c33c960e804700bc00e80830ffe218401087db17463d1471b88430dba00b403a8ce4803b00bc0108843052600743a2814b0ed62d945b48b6318c6335c7218cdd0046263c10280d5011a259c45080b9096a06ec4ed89f11256340c3b440b98042210c4b388a710e61d14010884310961ca42c385831e321964294811b0635023600e8745005e052c3b58b690046263c10280d51cc22d9466b8c63187e2d9c5b18021108604a429f8f9f12c6259c49b893b00fe3f3c4ed8df7114a3bf48e68f450042210c04687e91a1a02e435a408d8e4e1824313818f159901fe865822b044e0f1c21581f70bb2232c107844314ba36b450b402380ce0076074807f10e6008c017802110861f6c5d08f9718c6335c014808d096a27741999001071621e44b38833083e00742c182cb2c9222e203fc023005e09bc014808d01d1008e149802f0042210c0118043058a411401488610dba1fec03f41c1817200b465e413f82261902011c02301d20474296887300421d5c42187db1bde53e45d08455187e3e5c63182350715008e0748021108600bc0118757041a0a4c4308029011a12d44ee857f0a1a3f7c2998ce1083e10ec49b893b027e30fc6318cd7249e08ac865883312ce19e480f91cd1a3a2eb45da89eb157a34cc578812f02321b1c47086a705ea012a09fcba117ee22344c988d1134d01262c38c5280770b2c53f8a9e804f0a4c87b8da88043008401d8057004e122c2058048804f0e5c1ca803b00ae01240a180210e8a3e145b78b6916c634fc7308cdd0032147443989310b82157c9be8ebf178a009c03180a1027e1f041cc413f88ea04fc47385850d42))) (q (q (ReplayFast.packedGroup 6 0x15c01b802110c614b411a80f781ee00a2107c56f1286083a11ad11728be44745b1890d17e5039e26d82fe81671d5c01b80210a5a412400e80b3139e008401b80e708e208d44688caa846b218c29689931a822ffa073c0370042218c296856315ca371c66e80b1257a08d419580370042039c296856315d6343c5748ce901661f0401487f11bea20bc2d28eb9178204bc629815d2342073c363818b11cd08d608891a881cf050c0b240b3806e008424781170166039c3a480288167218c2968cbb15d6343c0ac8ae519ba559c5738f97187e007426d888f070e1f8c1a98eb917be02cca8641178ff60caa000c3b9022e206c2668001000a53fa073c021006e218c2968cbb15d6343c5728cdd1a4a371c2478ef301624af44c888d701cd05662d19504822f0eec1dc82fb1036587a073c02110c600dc296832b105e1fbc3c98a01154a0bec1dd83b5022213341b14037803a0a4c01b82ed01d100de11a802110c600dc3a4884500b102c608b9508812b00142494037852600744eb803700b236f4010805909b600bc431852d003a1d5c08e889329f22b0c6f78bab173e234c46b8a791426337412f9553096e26440c4894b05f62a2c5ee4021803a088c010809505da099405881291a0a039c1208183051605647ba81ef2652406a0acc095044602c409480e70516007401082ed04ca34143a2877116ca30fc11381f704f1039e00e80950446008417682650162056468281290e8a050c3b98b6f16c634fc66e80e703ca08ec1e882751662214c6218d7b13222d4449a827f03de1acc3958cbb285509d611182ed04ca3414094823b07a207940ac827518862d4413cc27f03de1acc6b1423b83ca34140948dbf083a084c13c40e780420074111809505da1d140a1877316c633745b78d3f04ca02c40ac80e70abe33f423889cd05920f62073c74502861dcc5b28c63104630fc113965f16d2390c28c851301ce2b14530807101aa16143c9886d0b6218ec2ec85f911950566682812904464a640ac88c3046e0f441c7829a81630074058823b06ca12e41a34365812a02c411d80d5003a088c01082ed0a3e1d1436b877316de34fc2af8471068f09041118372847700741118021012a0bb428f87450f922dbc5b18d3f19ba08ec4e6855f08e23fac164c8531af6264c4688c8a847700843e48b6f1a7e0074111809505da147c65d40b1816200741118021012a0bb428f87450ee22d945b78b63187e3e5c6318a791a7e33742de822b249e157c211823b059212642258e2d0637214c7f542c98456108c41191b308ee388c74a8793154216a41b28307071108ee1158423219611d411d909c8163007404a822300420bb413280b102b3088c069812306d2396427689291e8d02c601080950e8a007411182ed0a3e1dc45b78159016234fc9c38b8a82b3088c7f581591af608dc16442ed931e0b1610291f084df19cc5d44235803a13ea04ac095004221843a28844827f0c1c1c540958042025400e82230c2a02844f14095812a04b600e8e80812b0164010801d012a1d143b88b6319ba2da46878b6f1a7e29e4430851f19fa38b48d995670abe235c4868483111a168c2b785a5025a29240fd8c2b1875047e2fc8d4e80b3007427c4021804203a2024ccf1107d008600e8059009220fc5d58d3f00421582063c5d9027d0126074801d0092025627f80948093031c00e8861046a273c02b805900421d5c2b0953d15ca337427f899313223a04468811f08e211d42408d370d7a012211ac01d09fe08d212dce23158a2f14097937911cd01263f287f10092239c5dd8abf128a2d02024c7e50fe221843ab80cb044616bc0c6826f098607ec4a28f5f04b657d40318a751c86398415285e102320122137c18d0b5e032c74a8ac51d7204bc2e1863b165a2cd461f8a5714f2074412f815d047704644b8419b8b5e1b1c0c68acc823f1d5c430855f15ce2b945748aeb187e371c7098cdd19d238dc687899313221d5c43080cb023e2234137819b0b6218ec32185f9023208ea0cdc56f0b4621843ab80cb0b4a2d040978bbb2c9a239c59f840f0826066a137d37911be04bc2d2411f8eae21843f887e5023e5934268811904de46840eb818d223509be34c85d104c218ea11ac01d044602847d540c7803a13fc00e8e810052007404a80590042031c1bd855e841f2b1420a8b3f17ba160c6a78458818f1d5c43080cb018e1fec00e8ae715ca2bac61f8dc719ba0e346878ef31326264444688d70b4615bc5b68eb917ba02a44a58bc7082207ecaa78e1f0449031e3fd8861091e1b742af80c715d22bac4698ce91c6e343c8d08d0d111a314c2d241c182ea0c920ddcfc9063e0a1a0cdc5f903fa1d5c065812f2aa6096c08c947318a616c42c38d9d0c75032e2ec91ab0226032a08fc5d5025e18ec086c5c32be9031e5e58920812b04a46828095068d0166111820d13ae00dc65b8408804303a4286801d044600dc28f85130a32008441f8ba1173e2e8c61f8f9718c638dc02c89cf1c26218426d8029021a031c392849d0e6e40ec543866d10c2136c051813d104620cc33285af0d8e2a7c55186d52c0a04bc3f28ec7168904361c580a3027a10e41e38665154633d42ec888880b3007401082230a1a00dc41f8ba118c63e5c26d85130a3204342418058821b0074111850d006e00a43fd8021107e) (ReplayFast.packedGroup 6 0x8c000932e803b16bc35f85e48003008c3a280590042000400e850d0a3a0abc020885310ce218443681db1cb60d340b3877116ca2dbc7cb8d3f237a5942020c0590a26146401187450092000405c804101021dc45b28b6f187e34fc115929f0aca298423f81c6810301241458059055e14340118021003a3dd404081ef265203fa020c05900461d140208000817302e40118745108a035207fd3a903e502e602c80230e8a008400080570083050c9384023809201640108001003a273c074886100521ffc44a8ba1175630fc7cb8d3f00461cdc3a58751008202e402b902509b61c942ae83871fee21e423980b5296608a205cc04100020164074886100521ffc44a8bab1a7e4612020c0230e6e012414a8059004200740b780410e0206a4a0840418296008c3a8874b00020164074886100521ffc44a8ba31c6e122c7cd8083026a0ae405c40238002016400e802101d2218401487ff112a2e8c71b8b9f19ba384c5d58d3f1742318c4e78023132626444688101230a1c040d6804117c22f0c11d80ff023d08ee31d85b10c26239a0d6c0e910c2000401487ff112a2e7c66e802313262e8c71b8e130b5e1a6446f863b28de20842ec85c30b0e16147264101804203a4430800100b200a43ff889500462eac69f918500ad008e000805900920084074886100521ffc44a8ba31c6e2e7c7098bab1a7e2e846318f970a3a1464289814b09b60404011929f008303a401487ff16a6010403785b328de178c2c186e0808303a426d86b50051008e71b85af0c8618ec2ec8041004601ec0d640418b8616bc71b806f28de01042f186990b0a2d1c36a41018ffe22545d18e37173e384c5d58a9d09163e6c0418135065e0aec15e82b926f2040474a86410c762a3402085b105f9052e02c8001004203a443080290ffe22545d58d3f28f6015a024c059232a03a402c80210296015c28f804881ff130c07f414b81d20164000848b0a3e2184ad887ff00510166010801d005e274402c836b10c208ec0a580f504b7081410b906c8477007401089d100b20dac0008263005e00cc26d883f00522e845d58ba301061ffc117cf9718c62a7471b937915ea04cc09a902f0f322b1a02cc02f00b2052c4c7823b045e010a11dc059131e00bc0a5801d00422744154822f90c21d5c3b98b691c86031c5b18cdd1a1e2dbc53c8a57004200044798cd105ba213c2b7884d16822eec244807728d9016600e802104320474296887300861d5c0178059158600a406580e90002047429688730eae008426d87ff2bd653e46f78ba117460b941748f971c6e3fdc12d421983224014048c20d13a21ea201bc3530b2e0e1a010c001006e024469e8020806f00dc06a420f81c60ad20f0c1ed029e0a72059c3570bd2207a048c03701d1017e36896231245011e26d8d6e806f00841418000805b15bc227402582be22ea010c01d09f6008401b898f005e052c0008491003a02444008083214200945b28b6f16d22d9c52b8e611e8a468436684410bca054c5d88923005a24840238f350f9a017a048c0d5006f00bc02c8021029600043fe84db0432225a010c02101d100961598a672cbd008600087fd005e124402c84db003a00841318863111e2e8c7a286c917562a747998e371742318c7cb902f1fee00a404186dd04164d840f08af5262e083c0594021803a13ec02c84db00021ff401784910052020c36e8caf1a7202445d08bab187e295c2de8441012a0092000c01d000200dc0748745043a0b149608020822f09040f28471028a07cc0ba91f305421aa41b8822f055503de0ad8144800300dc010801d01ee08ec9618021003a00dc07b823b000209ac41f4001803a3a0407b8057006e007401480210476147443180010e961d442b08ae715d630fc687826f1dde2f1a000c021003a00dc07b823b0a3a218c2b095c115ca2bac3f287f11a4a33746878931105e09bc3c98bdf178228041398413099a045c000427390c614744c98931003a09cc4a5840f0cca239a139c0570a3a218c00e8931132609cc5728aeb1a4a384c6878df5105e225413785a30fca2f7c74a8b6d023e115454f924d0c8109ce431851d132624c400e856317ea3afc74a8be3178a047c1378b9f1c2619dc31d426f905e586211dc293054d08d62508c8e822f0ed408d82fa81ef008443180f709b6224c5d58d3f006e00747c1811682cb160c43c4117805e0a4c102827b02ca275a07bc021022e00bc28e932f0042045c07b802e822f008402c851d022e33f4014417d8cb600ba0b2c4db04de224a096c28b048206a413995b28167173440f4037804200dc059812d02fa00840598235023a1d5c4398037025a14b4074814302ca1dcc2408b6f16c629e45098cdd240e50dc1604235806e008405982350eae03a436b932282fb007474e80e8825b007474080b302fa03a43a48057006e0084439812c82fb08d400e80b3006e008411d874902861dcc5b78b6916c629e47218cdd04ea273400f8873023a508c90385c11262190c267817c84eb00dc11d874902861dcc5b78d3f004214b465d423b816603a211ac0b301a904b608e852d003a1dc45b78b6916c629e47218cdd240e4ddcaa982f90c86559c95e899108ae011c0d091af1a9d02ce01088630166136c2b38036816702cc0964117891e045a059c02110c600dc07387570166)) (q (ReplayFast.packedGroup 6 0x305454c8c9d035256cc762952d194e125a114c48d0ff622545d58d3f1d4904960008065006604fc01480d92c521fec44a8bab1a7e284c5d08f97048208a426d838b056e093c07e812520ba5904286826704ea0e72127c0010482093c7b8924a845300cc032813f00520364b148241045204ee0908125054204ecb2142758fb20d12114c001052a1d7c38e812d0cd506c600081290aa208dc1c9829101c60c048ee83d111020de206cc00100ca04fc13a85510ebe0a5409480290ff60a040c3803303620364114427580021d7c14a855102520a0438e943a8453123436e8d948363000409485510362090412741b180021d7c14a855102520a0402384ff025208a40398393083a06c418f413f81d204fc3fe82738bee00ca05dc5d9017504fe0748029027e00cc28d87fb2a7104fe0148065006604fcb14826b991e12841a3413f80521fec0198895175634fc09f9257054504fe01980290ff622545d58d3f24722e846318f97187e0194135821f09b61584288813e843f090410f84ad2b2109ae92b803284a70a9459f421f800208a4641823b03d604ec16888c3043e14e41a0423b8002320c095831f06022efa117ca6b14a6074c124822484530004641823702920da446183d0843f0f241cd41f18002320c0ee81eb05a20d2c1a28dbf097d07761ac812a8303136c82c406580ca060407441ad800201645d18f451c6e2eac54e87fd091a1b740418f9b0416054c5d7903d21f20b3464a91c2830300cc0a5c69500b10196074814b006603cc032810300521fec3748ba117562e8c61f8f9719ae34fc71b8f45230649540b381810aba11c424782412b690606000850d0a1e05bc12081dc82df1fec36e820b1a1a2ebc741416781e6142c43c89670de240bc1c387b319ea229c38980b50451040e00080490fb5019600080f302961d7c01980290ff622345d08bab1746335c69f8f4500ca040c24786dd0aba248428688d1029b421c667410380021892032c0010066052c14a80290ff603cc4468ba31e8a05345d58d3f14262e8466b8c6312ce258c49a856508e2123c484824102ce143492581031bda019417185b1168d059e000875f052a2414186414d80020a543af8551025206ec13f848f0dba248446889b5199e220427189568297002c074412780020f4c4d7836712ad002e019800b005203cc400821e823f03cc4468bab153a2e8463188790e520f1c2c385d9059a314c03783308017002c074405192ce258c4529466801700cc028800b01d102f624786dd0abe2b9c5748c3f18c633a47a285bd012a024605e8920801700a4019809100150406ac88506812303cc3fd888d175634fc5d08c631f2e58b491a8511030101f600081f0801700cc014807d01c6002c04880ff81c60a7c12082f703820c940939602812303cc3fd888d175634fc6228ba31e8a4d0471b8b9f1c26295c36e8d0d175e082c048855e81733a546c48113017102f631388d90d69024628b951d158a362474c80c702e6094c0e9407d81e600cc3fd888d175634fc5d08cd718c630fc4b38963114e02442af84770b7a229c03e40b9854a01745bc40918a22145c03ece2317c6018600080a9005a253202cc0f31bc901467748aeb1a1e1f6a024c43d174100ce000802f041a272c02c80330432014405980830092085c0d187ff09b60182024c00121d20242019c00100b2272c106802f009200cc3af80b910860204074802901061ffc030c89117422eac1178ba2809300bc074802900c2085c0c882930092010a030c00101d203cc0148059139608340179039017a018404187ff112201245d08ba3187e3e5c6318e370b7a4de40514061800208344e58059017a40e401780e901e600a425a83330a1a150429e85371b62047421d843718de01f4448870917422eac5cf8c3f1f2e318c5098e13060e08ac054924f106e10e41dd82a519020bd42d6404981061ffc421889117562a740998af5174230fc5d18b9f009231bc89682272a1a2b142da8060817b00045c39041166d01f6000807d134d016602c84fb000208344e580bd0ebe020402c80b301d200bc01480831002124407f821709b63b345d58a9d207a2bd489640ff8002150c3af89cb041a378c80384e908be54b205ec20d00b202cc0748029005e020c3fd849109f613e480384db088622445d08bab187e295c1ea950c8167000414990e480b300044e5820d005e01643af8543029a03a401480f30ff622345d08bab17462a7471b8f450416343405e8081017212440419341124231cc9bc8ef515ea3e6c46888e9199e2eec53e8935144a2d0400380b3059902e600085430ebe272c106802f0666129c24d84d709b24c4414640818002150c16d8129050210bc22f918680eb0154667405981d200044e5820d005e03cc01486dd0ff622345d18e371e8a343402c804306de12440418ef51b52110c67291c305fa28045e24059805e1fec36e80f3111a2e8c71b8d0d173e384c5d08c6300b2047415286b480b3000401786dd01e61fec4468ba31e8a06442a0857f08e224844688923114e31cc71b8d0d04162e7c7098bab14ae2e8466b8f97187e258c49a8ccf0e6e031c0038c5317762f845418059010641f4a384059800239fc25382cb09860e24054960c8093057442340419c720072011c5a900e900863fc87ed063a459c1da400180b2) (ReplayFast.packedGroup 6 0x32c2b5874d2711041e02e82a50c7e2cfc2fd86d3090d03c655a8b2d0c960ee204bc00b023a00cc003805708ea120428d80f11d9a2e845d58b9f174630fc53c8a131c2638dc1dd805d054a041c065866703f631dc5008257031207141d38096820f1b4c0b08d0d04165002078c001001600cc00380570a3602140788106825b29cc55a8257077221240c4835b2abd041e3f887e5023a11d4240851b1d7e3a543c98a8d0b86041c63187f10fca3afc0168792820f2ad459683bb0b2218fa042c1310065002e00080071386002c0428106821f1c9463d878b217e22fc6014085810a001c0058059030200ca086c387098a0e2c3c782c30f1a54743e8911e82073e5c63188230da902160008007001611c405b803308ea0212065c47509023afc56286670ea64de4065812e81e3130c63d8c1880d311d424084db0fca1fc40788a851d7e07ec2de950314d60b2c592806881e300045e2879311c6208c5948b2314de051ca864085800e002c02c803309b6224c5d08bab187e3e5c6318d3f07160e1c2b084c5060d0166660803b81ce088c08782370695002e014800b006615ec288803a80170004111800b053e03ec11b814906d213f46aa8c8301e1002e01980070052015c079800b00b222345d08c3f249e03cc4468bab1a7e157c28b8c451742335c4b38ba31c6e295c61f8d0f010a01e4036812f1b122b14459815f044a08bc0fe86c7178d021628b80851a02057409d951d0b0a4bca042c2250492073a02cc001000e270c02c8c83095e021202cc00101ce001c01487e5001600cc02b80f30446270c02c8c450abe04b41a58345186a0b8c26c809102062fc45f68a57164a04340028626821b1f940a585db025e043422c414ba17a1b1c30441038a2e1fc43f280f312ce258c4508d2911a204ec09f810300f201b42ed812f1b1257d456285c3127a22cc22c8bc71646051e3a9819a827f00141158bf90c4d040e0818a4f149a30fc63182250492092c93786268277259c6809607203d040eb2690bd0d8e17440818261163e384c31d82550c7d04b6073810f046d016601487f10fca039c02b80f304462b9c5748c3f18c6335c674896712c6228402c834b186a130c08f806d0c4d049609795f4823f593408181d7012a06348cc41038d8e175c130845881230004379953e80b3000411189c3046e052402c400b800211c407380070446270c1a580910015039e00082d105a60b3c0f58c751b1d002e11182370292002a02cc36907a20cec02c40919906021621d805998f6349a005c36907a20cd4087400781d200a4003880104e5001e00080e70ebe0a54003821d0532136c01487fb11222e8c71b8bab1a7e284c5d08c631f2e00cc111800b137a35bc8c19255205e1c740a0949f0f3204b4286924b193a107c38686bd02ca0212005c0e9000204ec08f800b0ebe0a540198029000e01640818407024a50b460a81ed028e078416c956a80b300040198007027601645d58d3f17423e5c079848d023e002c3af8295005215440948297050209fc0c3821123021574048897d03520a74217927c8277047c00580330052001c10e8223053203cc3fd888f17422eac5d18f971a7e38dc7a291830276090425495b48277000492a87fb091e1b74105855d175e143c7118e95158a2f146c4812f0a5e470a08fc0e9005200cc003800b0276200424680f300b22e845d58cd71a7e258c4b3855d0992229c09f840724aa3a545628a81023d04fe000843d052d04ee10e8223053203cc3fd888f17422eac61f8f9719ae34fc92a8166801700cc01480070016123409d81af03b6210c28d855d15ce2b947cb817b1a4a4604600413b8066052c00540e78066001c10e822301ce0a62005c033000e0a6410e867f0445001e0008033000e26f44e380f300521fec4468bab1a7e39bc0054125800242940ba82a0820712343fd80f3111a2eac69f8a9d17423e5c0d6808323062bd4608850f0ab9024600087fb01e622345d18f45091a4d0471b8bab14ae1b740418baf19ca0754763844d02e645f48e1400b800200a40058295000e271c4de80330122040c092824102760a843c08785048a0baa09dc00104821d7c1b882ab0f0a0912092c7fb01e622345d18f451c6e2eac69f8ba11f2e123c092918324aa1574287816e824b123c3fd80f3111a2e8c7a28e37175634fc07192550aba143c0b780ad046e04ec09541038002001c4e38033012200a43fd89bd01e622345d58d3f1742335c7cb8c3f00161d7c14a925502ce1e146b7824102760dc4081831f249612b4583410384820dc4140827f01a7034c16b40918002001c4e380290ff626f4079888d17463d1471b8ba118c6002c01981030376123c36e8d0d0121002e0008007137a002c4e340d98002038c0958063053a0cbc1b482e30b360f42003c00701d10196000901c800f0004032813f052a1d7c014803301b20494392870d0d7a305400087fb112a2e8c7a28e3717562a74247820b1a1a30cc490800701063e6c57a832f02a63b1c09a91c308522cec45d40078ff622545d58d3f1d4a000474084db11a21fec44a8b9f1c262eac69f8ba11f2e26d4667894f073a1ef43ca87d9191e140492a855d23060df4287800718a6117c5dd8ac5050223a445688ab01fa1a7430041258066019409f80292c5204941148001052a1d7c38e949f0292)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5457383290ab60af415c85111ccd01560fe84350f31002e01480550016001c432821910ba020c245947b19d62b9c5748aeb187e33a4687964d195e16940548b3e80cf2b9c5d08b9d112e1fc43c940558016001c432821900b2217442b802909b600cc5738ba10aca01a444b403389b630fc7cb8c630b7a20cc36a400b8002270c003885310ca002c019820d0a8206442bf8c0d09b213547e240338002215c079947b15ce2bac61f8cd71a1e259c4b1884f1b162f7c5d9901f044a07f4212400b8002001c43289c30016150425a833280170004003885d10ae03cc4e1802918f6015439b90bf0cda002c033856515ca2bac6e38d0f0066049444b406780da01e42408475039235e409f8e9b1b125472019c1f9022604fc0df825880172174079800b0aca2b9c5748aeb187e318c66b8ce91a1e259c4b188971d4222c4208811e8017000442e885710ca03cc4298471090211d4019889717422e8c66b8e3712c64de4005894128d217e461f8c6319ae089422c8585027501560008c7b000e2194014885d10ae270c429800101e6015444b87f10f262e745738cd712ce258c45089351a4e3b2c2a38c3480ab00040798ba11756335c69f896311fe1582019c00101e6444c9db8d271d2a23bc68a400b80024de409a800b0b5a178c31486330c6e11645948b2514de29e45f68db928d2258a005d37902ed001e0748001001600cc003805500ae136c033870100521ffc4488bab1a7e2e84631875f052a10e42c1808528221a4c0d480a50c1231f401a87bd0b8902160008f9709b63fdc66b843d24a6259c8178abd175a1cb2033c0e90002001c02a87010546270c03380850e4a029a042c001000e015402b84db0066224c5d58d3f1742335c033857b0aca143423880cb0002001c38082a300ae270c019878b0eb642fc60d8179118a054497b4067800e015402b84db001600cc04280290ffe22445d08bab187e3e5c6318a1323024c640338091193a16f434980a281230004019800b000e015402b84db1386021401487ff11222eac5098ba11f2e4c648c0806718c61e647fb8b9f1c2634fc61f870105461e2c85f866d117e349c2388a910ab6130c28b8339158a046412940858002136c44982ff0091019e28d8c0080ab00cc005848b0302000404280330016019c00389c3012231ec4d589a3135210c402a409180020214019800b00ce001c4e1809100aa156422d80c30976267c066405580020152048c00718f50216019800b00ce001c04285590121029644894030d6902460008c7b1386024485f88bf180e34a2048c00118f6270c061894f012200044da8d29117a230445f879b083a19ac3eb845f0d7502460008c96810b001c0008c7b00ab13b48bf400b81d200040058295000e015425c8701085a0904abf40558002002c14a800701221914003800b0122021426d88931742335c02a80a4819755ac4b1893519350156000875f052a270c61a8549042601540a640a5800e002c0488c7b00020a544e18b8d05c1024604280330016001c05280cb00021d7c14a8c3512a2152404880f08197001c0058085006602940658001138632aa065c0010ebe0a544768c7b2821029600084db0af6224c5d08c3f087a597c28a8fec810b002c00380cb010a58e400080e3014a0a6414a875f13860ddc04582370292084413f8b112496153c16780cf0dce06e2065ccc1019503c664d94108197000407880cb014a0a644e18a4681e300043af89c3129e13fc9258c07199d032e000875f13860b4c167879b24963e644758cce810b000400389c300160a543af80f3010a224c2868ba1187e335c4b18935199e435402a40a580020a643af82951386154409481dd046e0f2c61a8ae0808b00044408246801703a400380450016025e000829f138612e4065400b808a00cc005851b012e15ec3928007053e00a4052811d09b6156c5738ae515d22bac7cb8d251c2633a46879183096e017444895f50fca1fc4328812f02c61e4a052c001008a0a7c00389c308e20294065c7010482509c85f8ba4814b025c019800b0052146c240847501963e5c26d902f09b6146c240847501963e5c8c1811d1d7e3a54562812f006e444c76680a5173e2e8c7098e3700ba04d433340cb823a136c55a8ba1096612dc7818890812f002c02280330a3604c47404045808a00cc26d82ff0015011600080330016146c0038085008a1bf46124045800e002c01980970a3601142ad810715cd01160658057023a146c2ad8ae715ca2ba461f8dc71a4a384c67483b90776017415280450b620bccb36863e808b15bc2d185a5008a2d0459f840f15121b4c04a82fa8197047402b851b0196104c20881fb0ab62b945748aeb1b8e34947098ce91a1e095c1dc805d054a22440c483f10fca46842dc40cb8a36032cad78ecc8197015c0788c630a36156c3f8811d15ca2ba46928e1319d20ee402e82a507e2468406587e129fd032e08e80ca81e3146c65c40cb87620d742ea90bc812f00cc003805708ea1204005851b010a025c2d1856f01e23a5488980ca81e311d428d81fb01e2041e61f85bc81e304745398ab516162cb40968257077631dc02e82a5031207141d38f068197000408e80570902146c75f8be3176e1e4c4a488b70b6203c424084751d2a2a84562811d0a36041c59a8b2f1c86284c71b882b0772) (ReplayFast.packedGroup 6 0x3164aba812f0bcd00a600081e3207100960038025028600c44c7877516ca335c0144031800e050c7364029800212d44e280f3116a00045c4402581ce0094b1c8030804b001c00080e70532050c0128541131e271425a80f31d0a197c47780991f8e370449a8ccf0d6606da012c00124f2001c15880e705321854050819324ca04aa003c00701d1002e03b9168800f001c4328001004a002c00388530aa2011c0148266808f000400580250ebe0a8c2a8812904fe1dfc4be821104261bd414e842f0a7500a6000805b008e00a402486e880b70004012875f0aa2002c151812904fe001c42989c30e0226cc2718a91147d011e00080250ebe002c151855102520a0413f8007052e42ac14e82d6804b001c4328024802b0cbc1948015059900960058025008e016c03c80290dd22e847cb826b2632016c005802f000e00940238079005209ac24686e9175634fc5d08f9709b6362c2ae8ff72a3901e6005802f00b6009426d800700fa12345038ba11756335c69f8078810b362c042407d804a002c017805b09b60a8c00380290dd22e845d58cd71a7e01f403cc55d00f2021203ec02f0dd22e8466b8471090611dc03484c31d2a01e66fb8d8a80d309041118101005d016e023800b00b6464403c405b808e002c04b8029000e217442b802f004a042c5d08bab1f2e34fc02d855d2632019e75c86d92a39016e01284db0016011c04b802902162e847cb8ba31c6e335c3ff800710ba215c98c81ab005e11cc23f918118b22bc475c8bad1d2a014c2d9946f0bc619bc72a405398a60d541c340478052002c0178047004a136c00386e917422eac7cb8c631a7e158491a810d1b15011e0148001008e002c38089c3004a00bc26d82a3000e214c3ff806710ae217403c847109622a442528c8312a226bc47584d51f8a05040ab83db05c60c3c034803500b630fc7cb81ed23020e1c0ad8053044101e6000800b016d019e03e8ba10215011e000800b0e020094151802f0972090401481f502b602dc26d807d04562b9c5d08a6b0aca15845568420804b0094740800b00ae00bc14b802501fe123415180290ff6001c4058bab153a03640f5814900ce1af4023406782ea0a8ca4b404790162e8c7a28bab1a7e123403c855c804b0004003800b10ba215c02b80290ff600bc012848d008e019c2d185a516822db45788eb917762f745d6808115ce2b945748c63152e38dc7a2808f0d8a1b4459f86030e9a07f456b894908261044474940e811f2bc45d6946f1246023c45d85830bbe18a4232408f881e10a4b10832881030ebca8e856280cf32bc5d58d3f005e39bc02b40479cde33bc4054025852e002c151821f01e600040058241005e001c14b885d10ae015c15180290ff6214c012847109423d34256854706ce08ec41d80fd03d6309c00884d90c461df43c289b711a2240434986b903da056c09f80470da2019c451827718d6246a033cc590c06314c59f85b30e9a07f431e81b50449011e3fd892117922f4c66b8d3f011e157a012c24101ce0eaa005c001000e002c14a875f004a272c4328080804b001c432800100161d7c00388530aa20094247804700521fec36e806709b61ba45d08ba319ae3d1449088d1136a26dc84389bc80cf00043af8129052a1544140800710a60a5c59884691aa9011e0058025008e136c06d40478002002c3af82950aa204a413f800710a60a5c85593011cb50096000875f052a1544094828104fe001c42989c3136626d427188ed1cae31ec335800d05c2086c38f400b8002001c4298025053e002c4e58865000215040c8857f09ee36a4273845d08c2261a005c0290016011c0058029000e217403385a51add019e005848f00ce27b2047c08504ee362a042d0832a39019e01280e3001600a436e87fb000e217442b848f053e33a471b8f451a1a082c4908c5302261764042855f00ce2b9c0fb820718c63fec7408243268231cc0ad8c2f03a5021601480071d0201e66398baf0471019e2af8ae51b8e095c12e818d0e9a18cc2d685de804b0004005800710a60094033820d139621942a081910afe10bc260841b08ba1184846808f135e20a41bc812709f1019e003800b004a217442b88650ffa51ec5738ae515d22bac61f8dc719d22a5c687884f037a362c033965f2a39019e248806700f2314c0fc91ab2afa462203cc07702ba0cbcaa8962080cf124408c806b031211041ea90d304bd0096000800b000e214c4328223004a019c4e585410666129c24d84d91bbe135431187dd2119019e26d885d10ae2194247856515ce2bac61f8f971a1e0e1cad0817e804b00040038865004a08344e5915a804b001c4328067004a01b605080e711860bba012c00b0dba1fec033848f000e217403685a30b4a362c2b28bb315ce2ba461f8ce91c6e3d148d08d0d1866314c0fc805f004a0882036cd6f0015019e0058007005203cc24787fb0dba31b445188a71b16547405e400b8002001c4e1800b10ca00a4154806700da4b34085406d8002019c4e1800b000e219415480291d0203cc7f140678002270c005800710ca0aa4014885d10ae0a7c429806d021e000426d806719ae318c4b1807906be2eac69f8b9d0ac22f8c3c985110b0a0c5c4a6407989b6019c66b896318c63e5c3f88b6d153e0e1c266813c80db000411180fb046e052427e83bc80d3)) (q (ReplayFast.packedGroup 6 0x335c69f95270aca4aac75f8bb7008501160038019004a1cfc39c8044808f001c0a1802d89b639ea012c0070002050c00c801f004a00b406a877316ca2dbc6318cd71a7e549c2b2856108e211d42878abd175a010c82f80328087210c0848966805b001c00f81430eda2d9461f822b2cbe2da47308e4316de34fc7cb8019004a005c13e85650ac211d4287841514ba035403883130bf633d4af08380804b001c26d95c8803f001c0a180250e721cfc023877516ca2dbc61f8d3f0002270400c801f005a128c0218d54805b00040164043803211c461a855f098614547118042808f001c012873f0e72006400b8045000e07940718615014258e41bb4045800e050c6ba87750a1e2d945b78c3f1a7e159475f804380ee08aa012c001004a0064021802d918e05240164043800e050c1ba402d8002270414c80170866231c1a1808b046e05440aa88a91a6e24ac340866b26a61ab458880c90735009600380010286006443295c701e626e43b98b691a1e390c5b78d3f0b4633445b28299002e15942b08471090211d4286850f1d2a105404d826f14ba1ef43e186f706c218ec9a9879b0bf617644a786c310bd00660038001002e009439b803102861ce439f80190eea2d9461f8c6319ae3bbc59f8bb5015600b452240318002088c094855103ca09fc1088213036100b600384db028603d431682c6804b001c01281431ed5006600380010446005c09485510032039c02283590c2a02841a584d3186a58e4a998072804b001c238814300761dcc5b28b6918c6343c01284db06be0124ae387bf10ae0a2421c4025800249e200bc007002e263c012874725ad00960038025005a1d1c00b898f0916146c0574025800e005c0a181d9000e009402180311086005c10e8feb0b2e00b408e8747131e146c5b78b6914f2390c73080b121da011a021c01701a900c6003802d0e8e00c2019c001043a2704731892a8063001c08e8017131e146c0a1876d16ca2dbc6318a79016243b435a402d8002005c4e08001002e21fc0ed889e802f009400b800709b60a3a00bc0070066009426d81431a6a001c018802d03c600cc01280b30e362d9466b8043009237dc000800700661c6c5b48d0f004a136c446814316ca318c3cc884b10ba215c5b38f45169e307c57d8e990cc2163400b8592809318540034043800e00cc018802d03c602cc38d8b6f14ae2d9466b8c63004a136c0a187fb0fde1f8c021819d15f6467c163884b0c06164c0c6801700360742021c0070e362d946318823004900b60038033004a050c01687fd0b6d00b60008007004a136c01981430eea2d946318439187e16f4b2f8b671e8a2da46878b6f14f20b1c01880430e8e00b42ec8049111a18c40308017213a08541e6892308a21eb41df4061800e000401880430286009426d8033058e1dd45b48d0f16ca318c01685d900922234318885d0e8e10e461f85bd2cbe2dbc53c8a57217a369c10a8e23213a163c3c94049800e009426d803302861dd45b28c63087230fc2de965f16de295c3f787e3033a3ae457d8e9508fa062c85e81d3002e4f92021c0070002009426d803302861dd45b28c63087230fc2de965f16ce3d145b48d0f16de295c66b80310ff6161c6db861710a6093428580a9249e25345ee841516ba11f404a40338062012402180070092009401984db02862194637806b0eda2dbc5b48a571a1e2244030835106a62c7442682311e3901de0b0866680d71d1c0034061800e0094637814314ae2ac4509838506320c8419183b7022242f2024c00100622714154802509b601245b28c63187e16f45b48d0f1f2e00cc01680611122217498c802509b61b52030c00100622714154802509b601245b28c63078e17640168b6f14ae3e5c61f806100661f9c3f9808904622c72030c03301061ffc003802509b6050c3a386df0ed900ce003802500620a4c01484db02861dd45b28c3f18c6335c2de8033014258d414791390a1602ac030805d97aa2eb2019c007004a00c4149802909b6050c3ba8b6518c610e42c18833058e1d1c147802d0f3217648e6805d0fca00ca02ec0070286479c6db812f169d00c6018848f1ace1f24003403180624b4c0244031800e017401287ab09b6050c018806b000e1d1cae388650d3e088c050837280d7001c26d877516ca2da466b8d0f12ce1d0c44987a1032d0176003802500b3136c0a18d1080931c6c0034031800e009426d81430e8e1f244aa8cd4804b00c427c8007004a050c018898f01e61dd45b28b6f16d22d9c6318a571a1e3d1402484910ffa41c44908059111a1f1c6c58bc100ba01dc358405d800e0004248814301890126018821700910166003814300d658fa024c0070052263c0a1877516d2343c5b28cd7187e03cc3914031800e07a4012c031004a13e2018c031004a3a04003802500b2123c0a182b10eea2dbc5b48d3f1a1e012402e87fb1eb234440408869112a15bc3e38eb880bb000402dc9bb1e250126050829909fe07c2012c05b004a01240214025800e016c0128079131e21940008007131e050c3ba8b691a1e390c5b78a7901e614ac44687e3023a1d1c3bc805d26ee3ae45ef894d0cbd01e6003851b19f9016e0038025028601244c7800701e634443fd9159067901260038d6b0049011e00380010286214c695805d0c86031c3ce83a70b62) (ReplayFast.packedGroup 6 0x3a040038017009200640268047009e2eac5d48d3f19e60c12027c007002e219400c81bd02b2225437287e316de34fc1d792552556026a023c00b0002001c04f855102520ad414b8047009e0ab405f87fd0e6e447410d885320c9013600b8045009200bc5b78d3f009a3ba4036404d802e39bc00c4045808a013402940158e721cfc00a40538016012404f801d0209013600b8019072200ba022c00b000e005c024809f0032011402687710dca1cdc027808723a5013e000800b0516154409482b5052e0ab40698280809b005c079804900322dbc5b48d3f1a1e39bca6f80478016000414c828b013e154409481dc808b03cc0178b691a1e011c022888c808f005c00c80f3005e2d9466b8967114e09dc5b78d3f187e217442b80850f26157c23b85bd1c45011600b801901e600bc5b28cd712ce229c13b8b6f1a7e318c3f189130abe311428b82848087002c00e814f053a079c7ba8235191900ce7a6821314e1007600581790039009600093628033002c00b80490e06027c012801903ce015c26d8043005e00cc02288650126224c5d08bab1f2e318c66b8d3f12ce494c2ae850f0119011600580010e06027c0f38551025201143bf876102f2509c0f68a91034a09b414894830d0a13542fa80010b8e220c3ef83da8067002c0f38f75006600740f640458002002c0f385510252324a021c00b002e00040248703013e009400c81e700ae136c5b28b6f16d23e5c66b8d3f1a1e224c9fd967d10ca215c6c58add00861544094877f0cda00cca13847115223a842ae84c30365010e00580010e06015c0e5801700ce158201ec291006a1ad2019c00b02f219a40f38f750e560782017ce1b000d00b6003946f0ed61cfc35a4025802e002c003801903ce015c26d82410972509c024870303ea00743a3802510ca047428d86ee804b002c0f382230382426c148401d801600040ba9353054252ba00cc00b000e015c26d8019003a08b4012835f0d1e2e84316803c804b005c0058001000e015c3d58019003a08b4432855110ae2174429870309b61fcc4268025137208f47db8ecb09861cdc0818d1a804b000400b80df087a2b9c2b0856508e60c8471184c72a050076003800b09b61ffc085868f0b6e2e8439c873f0d9630fc7cb866704560e2c5208f228033005c00080070016015c3d5828b048212e400c855104461854381822d03ea07cc583885323da42cc0c2868d03524f7200cc00b00ae136c432889317422eac61f8d3f02f9005e017800b800e000400b80250a8608140a18033001627240d1857f09f636a4273846100321dac39b836d199e21dc4ab4019800e00b40198025001613ec27b884300320354400808302861b7a005c033004a13ec003801d005a050c00c84910ffa010c26d889717463d144918bab153a002c5d48cf31742318c83888a50ed61cfc41e401d800e00040168143003212443fe804309b6225c5d18f4512422eac54e800b1c6e2e847cb8083003a3bd4686832f026611544748bbb1786014c55f40438066010a00ac667167e2a145e1916d0029010e01284f68067001c0008143002e00942a18033034608144e4857f003200b421784c108c2117c03287370eda2da47308b6f14ae110c24880d50106200400e8ef51a1a1b341e68f0511d100ce003802d0032050c3fe877516d2343c7288007009200b40a1801909221ff43ba8b671e8a248c0128b691a1e2d946318c3f002e098c0799071114a22345a78afb0872432c2c9402d8002005c01289c504b600cc06a84db005a0aa44328045000e000401289c50066035401682a910ca050c021873709f6001c66987da8087000401289c50086011a022c0d5126a01145fd87da80870004012801704261bac60682de805b001c0008033004a271406a8143002e096c0168042808b0004375804c808700040128017138a096c102812903220b6c3078c0d09ae0112019c001000e009400b89c504b6150c10280190286020c01981a306d615fc4218471181a130c26a84d709b2010c02387370eda2d945b786df1f2e318c52b8a9d0fda0274366818f0c4d011e0008017004a150c1028074808b000400b8025040a150c19f81ef142e002402780f90255010e00080250346005c094887f221100ce0008025002e271412d800700321ffc02c4029873e0e02013c1db2529009600381e9003300040038017003208140598293028600940138029284a03cc0198ba117523e5c66b8cf30ed61cdc39f8043008a0a8400880070002259c13b89630a12229c4528b3f17c22a0c1658383069e5832022c0010526150c102827f042208dc119812a8087006401384f68067000400b8019040a02cc013942501e6537c0124027800e000400b8019040a02cc14985430286009c4e48e7f0afe210c253877509860b1c32f8b650bb2170c2fc8c3f129a089ca448be0804f001c012801700320814059814310ca03cc70140258002006414980170a86081409480250062430c4cc8026804b005c00c8025000204a41498543139221fc16d8e5b09aa129a012c001000e005c00c82050166050c3ba8b6519ae318c61f81290a8603cc32f8967044e1e64267807e803f190c3bc8af68033001c6b580250e6e007c00c8047008a03540218001043a005c4e0826520be492c0198ccf12a230d2021c00702861dd45b28b6f18c6))) (q (q (ReplayFast.packedGroup 6 0x5b40b4803905d23bec75c8201178d00e60038015045600ac0b68019005e0024001800d0572008c5b28eb7152a01040108329064e1fb42ee8eb924362f1a015c017004600240108ae70ab6143c0208019005e000c00690910055008e00c802f0012000c0068023002900ae00b8007001600ac01c800900422b9c2ad850f003200bc001800d24a62b1474c822b16ca3adc54a80450d964ac4791807b064d011600b800b000e00040018a9112a2089c004802115ce156c2878019005e00349298b65156a270490d876d2baa02d439b811501de214c1db4039801600bc145803880830054411904b006d00ae00b800b0012008400a8ae70ab6143c00c802f000600349298a9500c60a740568c110fda00ac5358b25155a208ca058319005100ae00b800100160a74090850d0516089c0fb83e31f26077c878400d801612e40064021801600bc14584710056008461f80398456056c1844021802e0064017800308e20354004800d002a2ad401c850f069e00841158a6914d6211c5928aad10460e048de831507660ed408a8cd88073001c00b8019005e00240018471001a11fc2398ac516ca03aa010c017000e002c5b28eb7003200bc004800308e200340d5802b08fe0a2c0ad81f50d7a486ca5980208057005c0058007003200bc004800308e2003423f801500c6027c14e80ad0056143c1a78039187e3e5c631822704560e0410182bb06420c54022876f00823ada022c00700161b2c2c18e2108ca2c4c5098d4a8073002c00b8009002a00ac1a7850f053a02b400c802f000611c40068ab5007229ac5928aad10460e048de82bb062a33fa01cc017000e0004005809f16ca3adc004802b0a1e130c0318019005e000c238800d08fe089c11582032966008435e8fb68043005c0038b6516162ad423f8473002a1db42f385e10c660082015c0170016027c00c802f0012000c238800d08fe11cc5628a61005630fc03881c3045500ae00b8007001600640178009000611c4006847f08e62b14524829d015a027c00a8b651d6e067c015822b14ca29a44238c5305ce046c94d402b80160064017800308e20a2c0ad8df121e1003600b800100160a2c4e08241043a0994a1a8349061a492c9a98b0d034a069c1884003802e001c0058015001200bc00c800315ce2d9495585650ac20afc28a8ac501d60352004c001001600bc00c89c1002a076c43f855102522cc40158039027223bc47585ab061e060c004800d01f100e60008017002a00e409b402b801612e40154039802e000400a8843005e154400c887f03b604a472d834d08e20afc0158473087a0e1c5738aaf0ac229b49678ea680570004005855110fe076c0948e5b04820a1c8ee834b00563e32017c0070016005c00a8019005e009c08e851b0332090425c821d06920b8c01c855b15ca349418d83ba8073001c0058017002a009c0cc84b900320874120834b005e50d40c280390456146c3a3811d21a207ec211831b01c900e600b8007001600540cc82410e8e299461f8dc716ca481c3b6818701c1009e0008019004d00be0038001002a210c70d805516ca30fc6318cd7045616f442588230a16259c68086790c32253402e88b8802b0124740800b002e001c0008019005e00e4024804500ae0354400848d0dae01345738ae915da335c54b8f4519e609dc8398921268200543b5404d802e001c0058019005e00e4024804500ae0a2c06a8801091a007407186d7035e1574929850d0a1e013409580fd05420944029804f0d561c141218d5508c205aa029c017000e200424686d70ed63d4c5b48b671c863d1400f90731d29013e003800100321cdc39c873f16f2248c5e48cd712c224d46678899136d0136005829d0292154a022c00b01c6580402240498016005c003802f0032035402b90a116de34fc2b280070016005c02b828b01aa42845b78d3f00762d9461f8471008a0c7c11581a501ed0116005824105160dda01dce6f002d00e60058001035e21fc2a881291cb60da41b3829d041e086c156402f8016015c00c803b008a0354740800b03ce005c0058007005e2dbc69f9173048229e43a39207030e508c28d811d16d239847218b6519ae09dc2af801f08e200e40a281f3099e08248f989610d264ab2022c03b008a3a02023c00700021b5c5b38f4516d23984a3840458016001c00b800100ae006401d81e701c6035436b887f005e2d9c7a28b691cc2390c5b78d3f16ca335c3a381af008e01140088049091a2004a379073231e311449089230a2e547405c8b9b22de1f1c43a404981ce2674177403b8016001c00b8057005e2da47308e4316de34fc53c8747003200ec08e851b240e4ddc06a855f0073001c00b800b0dae1de424184771d2a2b14524803f003e16142f385df007216bc0d0401f8ef24ed400f403f8fea00fa01dc001005e2dbc69f801900b6005c00580571cde002c000801710fe06bc073803b1e9a12b42a383672a664b4418f40478016005c02b8241053a12340918369278e157a022c29703d604aa00cc017000e011c432804509b6224c5d48cf3175634fc1828018808f00040058017008e0a2c024809f00321544094804d003a1dfc06b86f903ea07b40d2829101da0bda026c0170002001c023804509b600643ae8336808f005c02284db003200bc5b78b691a7e343c16a4045808a) (ReplayFast.packedGroup 6 0x2de492a8ae715d2318c71b802c803f001c00b800f001a0024400848d002a1b5c3b58b6516de2da47cb8a9d1a7e390c73092550aba51bc00d85a9003a0ae49548e95022a007a00ec0290651006e8c192a907060e7c1944011802e001c00686d7001220045b48e6128de00540078b6f1a7e49545b28f971086460ca30400f800e002400686d70026004439b876b000e005c0058001002a004c2a8801910fe076c0948e5b069a00340048801091a1b5c00181e716ce003c7a2884312423dd446881ef19122d42009c007002e0034004848d0dae1d1c7b540118002002c094801910fe076c2a88b311cb6000c0f3801512fa09fc140841716a20694315400f8cfa2d92004c017000e003436b80091cda002c00784c31e9a006410e82410006079c00e8c8d034e3d8420e400f800e005c004801b002a006410e8003001e210c13293c10002002c12081e70021003e00380130e7e003a00dc0010016006410e82410006079c07e811d06e2007414880dd034a3d24646924b1e9a084c1854013800e005c000800b00320874120800303ce003c39b8747002609947ba924b00660c0a009c007002e000400787390e8e002400686d7003600845f88bed17d634fc5928f4524aa004c5bc802312464dac01f8bc08047005c0058007003208741b881210006007400681e7022e3b840d482690e0a090a010c00100a1006e00a800d10d60d4c00d8b7912ce2fc455880368037005c28a877b24a9003e00380170002002c0048019043a090400686d70006079c3b58b6f1a7e3ba400782650023010c7ba924b0e560c0c31c8f92801f005c003800d002a1b5c3b58b6f1a7e49545b48e4316ca335c6fb8967003e08fa004c001000e002c0018019043a21fc011800d0dae003c3b58b671e8a2da47218b6519ae00440f3801500121a4c2d78021004e006c2618f4d00d1009e2e1916f0c75008e000800b0aa20a1c8ee82908043005c0058001003221fc10e82410006079c00a82651906323c27780d11b7e12840e0896f191a11b4644401b800e000400b86650dae259c4b188a7129a2f745ef8415007e11dc2c44009800e005c005800d0dae003c3b58b6f14f22d9463180110482000c0f38013050e0bdc0e080fd0012130c2888f4d04be061c6464013800600f2004c011001e0022008c001003200544218c04801f001c00187370e8e00c2004c00b000e005c00686d70ed62da47218b6f14f22d9466b8003001e00d42d982910c7a0a1c0ca88f10011003e003800d0dae1dac5b28c630d6900360138003001a003c009801100320352009c00b00021a5a008c007002a210c00887390e7e004c7cb8c632306006c08d862f074e116200dc007002e005400887390e7e004c7cb8cd71086259c010896318c6006c287834f127e3904438862d0b5a1162010c00110860bc4459948c8037001c0008017002a210c0098cd712c6004439c801b0aca2b945768d2519e603ac5f08ac52c1a145487a401b802e001c00580151086004c7cb918300221cfc0d5847328c22b142d982e7149203ac0cf804b16dd004e00b800715ce2d9492992ab0aca03ac15f8ac48023001c00b8001002a210c96d8771057e11cc5b28b6f16d23e5c66b8d3f1c86460c4b192ab28c2388c2d9811b17c618f43bc832c801f00040058003003a1ebc01380191382079c12084b9043a509c646834926a606941888b0d052209c41b8400d800e1d1c0138007243e005a001c01901aa001c00b800b000642845b28b6f187e34fc115803b001a3ba492a83af23a61584530850f038d00360038015000642845b28c3f044e335c00684cf0a160022006c007002e000400a800321422d946318823187e08ac1138b671e8a2da47218b6f1a7e1b5c00c800d081e120c0b6842b0abe248c3fa87e9007e2d0462c8add173214c443a824b1049003600380170002002c00c887f03b6005400190a116ca30fc11381f718c6208c1158b671e8a2dbc69f86d7001a157c2868013051604a414391dd1d4e396c13f845101824d4c490800f0cda00fc0088a3d02e1004e00380170016000c8508b6f1a7e00542af8b6518c6208c61f822b16ce3d1428b951d157e00fc5dd805f008e004c958400d802e000400a8c631046335c00184771c462f8c00488430a161e644a640098002006460240038032035400b8007001600540158c3f0456089c6318f970012010400c802f0006003401080230036104c208850f069e080c0ff855b18a23bec5728aed1a4a33cc6a58eb72966119200dc017000e008c00a802b187e08ac7cb8009008200640178003001a008400d840f057205a41c083511df600e45498a9b152e384c6798ae91d6e156caea85f90e72578201cc329064e1fb40378e4c8037005c005802b187e08ac004802f003614540e68ac48037001c00b80090082008c00d8eb910e200640178003001a1fb48488021002a156c5728ae915da349454b8cf31d6e00e419492a1274e0aeca29401b801600ac61f822b005e28f452f80710b06006c0b8402b8032035400b80070012008400a8ae70ab6143c00c802f000600349298b65152a010475b8023005629945358aad00720ae41c08351073e0ca419387ed00de01ec726403980023a5455f90911d722eec3f688710b6223945a2402b800e008c5b28eb70012010400c802f00060034113822b0056)) (q (ReplayFast.packedGroup 3 0xc0108f750052165c2d4800515ca2ba46928a971c6e3d1449089230e66160c2ef85b10c6618d49508024800b002c0038017002a16a42cb8013001e00340048801091a1b5c00181e724aa1574286828114e203f40fb800516262cd45e98921004a21c42d8863f0bf6177a002c017001e00340048801091a005454e801d000a008a00ec017153a2ac4007800d001220042468015003a0dfc05d92a88053009c69f801a804f001c006800910021b5c5898b290059006e00b801500120034246855d001e49544008ab1153a460c00d802380de4d82010c007002e007c39f8739001e00340048801091a005436b884318da) (q (ReplayFast.packedGroup 2 0x4007800d0012200424680150dae000c209850f0aba2ba45768d3f152e38dc7a28cf3004e2484491876b1086165c2d487390e7e1ccc01285832465000e003800b0026000c00f87370e7e00745b780111a7e3dd4002801a803b001c0058001002e007c39f87390e6e004c007800d0012200424680150dae) (ReplayFast.packedGroup 0 0x6406a8017000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697822 : (runProg 6 (evenMask 217) (s697822,get4 s697822 0) p697822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h6 h16 h24 h39 h40 h46 h64 h94 h104 h109 h116 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u103 := (R u39 Z1977 39)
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
  have good : Claims4 f s697822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2648,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z627,Z3328,Z627,Z627⟩,⟨Z1246,Z3893,Z1246,Z1246⟩,Z1880⟩,⟨⟨Z160,Z2828,Z160,Z160⟩,⟨Z775,Z3493,Z775,Z775⟩,Z1406,(R u105 Z2146 105)⟩,⟨⟨Z303,(R Z3049 u121 121),Z303,Z303⟩,⟨Z968,Z3645,Z968,Z968⟩,(R u94 Z1545 94),Z2268⟩,⟨⟨(R Z508 u73 73),Z3227,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R (R Z1116 u6 6) u24 24) u30 30),Z3784,(R (R (R Z1116 u6 6) u24 24) u30 30),(R (R (R Z1116 u6 6) u24 24) u30 30)⟩,Z1712,(R u104 Z2475 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2718 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z3357,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,(R u25 Z1290 25),(R u104 Z1963 104)⟩,⟨⟨Z186,Z2946,Z186,Z186⟩,⟨Z818,Z3522,Z818,Z818⟩,Z1428,(R u41 Z2184 41)⟩,⟨⟨Z328,(R Z3077 u64 64),Z328,Z328⟩,⟨Z1004,Z3672,Z1004,Z1004⟩,Z1567,Z2369⟩,⟨⟨(R Z536 u9 9),Z3251,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1160,Z3827,Z1160,Z1160⟩,Z1754,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2748,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z716 94),Z3420,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u89 Z1324 89),(R (R u39 Z2001 39) u40 40)⟩,⟨⟨(R u65 Z226 65),Z2985,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z898,Z3557,Z898,Z898⟩,Z1444,Z2229⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z3115,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1036,Z3706,Z1036,Z1036⟩,Z1588,Z2388⟩,⟨⟨Z568,Z3295,Z568,Z568⟩,⟨Z1185,Z3855,Z1185,Z1185⟩,Z1799,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z139,(R u39 Z2795 39),Z139,Z139⟩,⟨Z750,Z3447,Z750,Z750⟩,(R u89 Z1371 89),(R u41 Z2085 41)⟩,⟨⟨Z286,Z3018,Z286,Z286⟩,⟨(R Z934 u81 81),Z3612,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1491 89),Z2246⟩,⟨⟨Z472,(R (R (R Z3181 u30 30) u46 46) u64 64),Z472,Z472⟩,⟨(R Z1065 u17 17),Z3756,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2427⟩,⟨⟨Z600,Z3311,Z600,Z600⟩,⟨Z1230,Z3871,Z1230,Z1230⟩,(R Z1840 u40 40),(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2681,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z634,Z3333,Z634,Z634⟩,⟨Z1250,Z3901,Z1250,Z1250⟩,(R Z1896 u33 33)⟩,⟨⟨Z172,(R Z2839 u103 103),Z172,Z172⟩,⟨Z806,Z3500,Z806,Z806⟩,Z1410,(R u105 Z2150 105)⟩,⟨⟨(R u39 Z307 39),Z3056,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z972,Z3652,Z972,Z972⟩,(R u94 Z1549 94),Z2272⟩,⟨⟨Z517,Z3231,Z517,Z517⟩,⟨(R (R Z1120 u6 6) u30 30),Z3792,(R (R Z1120 u6 6) u30 30),(R (R Z1120 u6 6) u30 30)⟩,Z1726,(R u104 Z2481 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2725 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z696 u6 6) u30 30) u46 46),Z3385,(R (R (R Z696 u6 6) u30 30) u46 46),(R (R (R Z696 u6 6) u30 30) u46 46)⟩,(R u25 Z1297 25),(R u39 Z1989 39)⟩,⟨⟨Z192,Z2960,Z192,Z192⟩,⟨Z822,Z3528,Z822,Z822⟩,Z1432,(R u105 Z2197 105)⟩,⟨⟨Z334,(R Z3099 u116 116),Z334,Z334⟩,⟨(R Z1011 u24 24),Z3679,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1571,Z2373⟩,⟨⟨Z545,Z3256,Z545,Z545⟩,⟨Z1164,Z3831,Z1164,Z1164⟩,(R Z1762 u97 97),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2752,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z736,Z3428,Z736,Z736⟩,(R u25 Z1344 25),(R u104 Z2069 104)⟩,⟨⟨(R u65 Z237 65),Z2989,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z905 u17 17),Z3568,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u25 Z1460 25),Z2233⟩,⟨⟨(R u104 Z386 104),(R Z3127 u57 57),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1040 u116 116),Z3716,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1595,Z2392⟩,⟨⟨Z579,Z3299,Z579,Z579⟩,⟨Z1190,Z3859,Z1190,Z1190⟩,Z1818,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z148,Z2802,Z148,Z148⟩,⟨Z761,Z3454,Z761,Z761⟩,(R u89 Z1381 89),(R u105 Z2101 105)⟩,⟨⟨Z290,(R Z3025 u57 57),Z290,Z290⟩,⟨Z943,Z3616,Z943,Z943⟩,(R u94 Z1530 94),Z2256⟩,⟨⟨Z476,Z3187,Z476,Z476⟩,⟨Z1071,Z3761,Z1071,Z1071⟩,(R u94 Z1635 94),Z2435⟩,⟨⟨Z608,Z3316,Z608,Z608⟩,⟨Z1234,Z3875,Z1234,Z1234⟩,(R u104 Z1845 104),Z2636⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2688 49),Z35,Z35⟩,⟨Z646,Z3338,Z646,Z646⟩,⟨(R u25 Z1257 25),Z3907,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1930⟩,⟨⟨Z177,(R (R Z2863 u24 24) u40 40),Z177,Z177⟩,⟨Z810,Z3506,Z810,Z810⟩,Z1414,Z2169⟩,⟨⟨Z314,Z3066,Z314,Z314⟩,⟨(R Z988 u81 81),Z3658,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1556,(R u41 Z2289 41)⟩,⟨⟨Z521,(R Z3235 u64 64),Z521,Z521⟩,⟨(R u94 Z1126 94),Z3801,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1732,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z703 94),Z3395,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u89 Z1316 89),(R u39 Z1993 39)⟩,⟨⟨(R u1 Z206 1),Z2964,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z826,Z3534,Z826,Z826⟩,Z1436,(R u105 Z2208 105)⟩,⟨⟨(R Z349 u103 103),(R Z3103 u116 116),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1015 u24 24),Z3684,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1579,(R Z2378 u109 109)⟩,⟨⟨Z555,Z3260,Z555,Z555⟩,⟨Z1168,Z3845,Z1168,Z1168⟩,(R u39 Z1771 39),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z741,Z3434,Z741,Z741⟩,(R u25 Z1354 25),(R u104 Z2073 104)⟩,⟨⟨Z275,Z2999,Z275,Z275⟩,⟨Z921,Z3582,Z921,Z921⟩,(R Z1471 u30 30),Z2237⟩,⟨⟨(R u104 Z392 104),Z3135,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1045,Z3726,Z1045,Z1045⟩,Z1599,(R u39 Z2399 39)⟩,⟨⟨(R Z587 u16 16),Z3303,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1195,Z3863,Z1195,Z1195⟩,Z1826,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z152,(R u39 Z2806 39),Z152,Z152⟩,⟨Z767,Z3460,Z767,Z767⟩,Z1394,(R u41 Z2120 41)⟩,⟨⟨Z294,Z3033,Z294,Z294⟩,⟨Z953,Z3620,Z953,Z953⟩,(R u94 Z1537 94),Z2260⟩,⟨⟨(R Z483 u9 9),(R u94 Z3200 94),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1082,Z3765,Z1082,Z1082⟩,Z1642,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z615,Z3320,Z615,Z615⟩,⟨Z1238,Z3879,Z1238,Z1238⟩,(R u104 Z1857 104),Z2640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u49 Z2698 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3343,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,⟨(R u89 Z1273 89),Z3914,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R (R (R Z1948 u6 6) u40 40) u46 46)⟩,⟨⟨Z182,(R u104 Z2874 104),Z182,Z182⟩,⟨Z814,Z3512,Z814,Z814⟩,Z1418,(R u41 Z2173 41)⟩,⟨⟨(R u39 Z318 39),(R Z3073 u64 64),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z993,Z3666,Z993,Z993⟩,Z1560,(R Z2300 u46 46)⟩,⟨⟨Z531,Z3245,Z531,Z531⟩,⟨(R u94 Z1138 94),Z3820,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1750,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2744,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z711 94),Z3413,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u94 (R u89 Z1320 89) 94),(R u39 Z1997 39)⟩,⟨⟨(R u1 Z213 1),(R Z2970 u57 57),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z894,Z3542,Z894,Z894⟩,Z1440,(R u105 Z2212 105)⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z3108,(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨Z1021,Z3699,Z1021,Z1021⟩,Z1584,(R u39 Z2384 39)⟩,⟨⟨(R Z562 u73 73),Z3291,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R Z1172 u24 24),Z3850,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1775,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2791,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z746 u16 16),Z3441,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1366,(R u104 (R Z2077 u103 103) 104)⟩,⟨⟨Z282,Z3007,Z282,Z282⟩,⟨Z925,Z3594,Z925,Z925⟩,(R u94 (R u89 Z1480 89) 94),Z2241⟩,⟨⟨Z400,(R (R Z3157 u109 109) u121 121),Z400,Z400⟩,⟨Z1056,Z3735,Z1056,Z1056⟩,Z1606,Z2405⟩,⟨⟨(R Z591 u16 16),Z3307,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1199,Z3867,Z1199,Z1199⟩,Z1833,(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z156,Z2817,Z156,Z156⟩,⟨Z771,Z3467,Z771,Z771⟩,Z1402,(R u41 Z2127 41)⟩,⟨⟨Z298,Z3043,Z298,Z298⟩,⟨(R Z958 u17 17),Z3637,(R Z958 u17 17),(R Z958 u17 17)⟩,(R u94 Z1541 94),Z2264⟩,⟨⟨Z498,Z3223,Z498,Z498⟩,⟨(R Z1093 u81 81),Z3773,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u94 Z1646 94),(R u104 Z2466 104)⟩,⟨⟨Z620,Z3324,Z620,Z620⟩,⟨Z1242,Z3883,Z1242,Z1242⟩,(R u39 Z1873 39),Z2644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2650,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z628,Z3330,Z628,Z628⟩,⟨Z1247,Z3896,Z1247,Z1247⟩,Z1881⟩,⟨⟨Z161,Z2831,Z161,Z161⟩,⟨Z776,Z3495,Z776,Z776⟩,Z1407,(R u105 Z2147 105)⟩,⟨⟨(R u39 Z304 39),(R Z3051 u121 121),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z969,Z3647,Z969,Z969⟩,(R u94 Z1546 94),Z2269⟩,⟨⟨(R Z509 u73 73),Z3228,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1117 u24 24) u30 30),Z3787,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,Z1723,(R u104 Z2476 104)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2719 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z693 u6 6) u16 16) u46 46),Z3361,(R (R (R Z693 u6 6) u16 16) u46 46),(R (R (R Z693 u6 6) u16 16) u46 46)⟩,(R u25 Z1291 25),Z1968⟩,⟨⟨Z187,Z2957,Z187,Z187⟩,⟨Z819,Z3524,Z819,Z819⟩,Z1429,(R u41 Z2185 41)⟩,⟨⟨Z329,(R Z3078 u64 64),Z329,Z329⟩,⟨Z1005,Z3674,Z1005,Z1005⟩,Z1568,Z2370⟩,⟨⟨(R Z538 u9 9),Z3253,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1161,Z3828,Z1161,Z1161⟩,Z1757,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z719,Z3424,Z719,Z719⟩,Z1341,(R (R u39 Z2002 39) u40 40)⟩,⟨⟨(R u65 Z231 65),Z2986,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z901,Z3559,Z901,Z901⟩,Z1447,Z2230⟩,⟨⟨Z380,Z3119,Z380,Z380⟩,⟨(R Z1037 u116 116),Z3708,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1589,Z2389⟩,⟨⟨Z569,Z3296,Z569,Z569⟩,⟨Z1186,Z3856,Z1186,Z1186⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z141,Z2796,Z141,Z141⟩,⟨Z755,Z3449,Z755,Z755⟩,(R u89 Z1378 89),(R u41 Z2086 41)⟩,⟨⟨Z287,(R Z3021 u57 57),Z287,Z287⟩,⟨Z936,Z3613,Z936,Z936⟩,(R u89 Z1492 89),Z2247⟩,⟨⟨Z473,(R (R (R Z3182 u30 30) u46 46) u64 64),Z473,Z473⟩,⟨(R Z1067 u17 17),Z3758,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z2429 u103 103) u109 109)⟩,⟨⟨Z601,Z3312,Z601,Z601⟩,⟨Z1231,Z3872,Z1231,Z1231⟩,(R Z1841 u40 40),Z2633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2682 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z638,Z3334,Z638,Z638⟩,⟨Z1251,Z3902,Z1251,Z1251⟩,(R (R (R Z1918 u97 97) u103 103) u109 109)⟩,⟨⟨Z173,Z2840,Z173,Z173⟩,⟨Z807,Z3501,Z807,Z807⟩,Z1411,(R u105 Z2151 105)⟩,⟨⟨Z308,Z3060,Z308,Z308⟩,⟨Z980,Z3653,Z980,Z980⟩,(R u94 Z1551 94),Z2274⟩,⟨⟨Z518,(R Z3232 u64 64),Z518,Z518⟩,⟨(R (R (R Z1121 u6 6) u24 24) u30 30),Z3793,(R (R (R Z1121 u6 6) u24 24) u30 30),(R (R (R Z1121 u6 6) u24 24) u30 30)⟩,Z1727,Z2484⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2726 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46),Z3392,(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46)⟩,(R u25 Z1298 25),(R u39 Z1990 39)⟩,⟨⟨Z193,Z2961,Z193,Z193⟩,⟨Z823,Z3530,Z823,Z823⟩,Z1433,(R u105 Z2199 105)⟩,⟨⟨Z340,(R Z3100 u116 116),Z340,Z340⟩,⟨(R Z1012 u24 24),Z3680,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1572,Z2374⟩,⟨⟨Z546,Z3257,Z546,Z546⟩,⟨Z1165,Z3832,Z1165,Z1165⟩,(R Z1763 u97 97),(R u49 Z2529 49)⟩⟩,⟨⟨⟨Z113,Z2753,Z113,Z113⟩,⟨Z738,Z3430,Z738,Z738⟩,(R u25 Z1345 25),(R u104 Z2070 104)⟩,⟨⟨(R u65 Z238 65),(R Z2994 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z907 u17 17),Z3575,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1464 25),Z2234⟩,⟨⟨(R u104 Z388 104),(R Z3130 u57 57),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1041 u116 116),Z3719,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1596,(R u39 Z2396 39)⟩,⟨⟨Z580,Z3300,Z580,Z580⟩,⟨Z1191,Z3860,Z1191,Z1191⟩,Z1820,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z149,(R u39 Z2803 39),Z149,Z149⟩,⟨Z762,Z3455,Z762,Z762⟩,(R u89 Z1382 89),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z291,Z3030,Z291,Z291⟩,⟨Z944,Z3617,Z944,Z944⟩,(R u94 Z1534 94),Z2257⟩,⟨⟨Z477,Z3190,Z477,Z477⟩,⟨Z1072,Z3762,Z1072,Z1072⟩,(R u94 Z1636 94),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨Z1235,Z3876,Z1235,Z1235⟩,(R u104 Z1849 104),Z2637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2692 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z647,Z3339,Z647,Z647⟩,⟨(R u25 Z1261 25),Z3908,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R (R Z1945 u40 40) u46 46)⟩,⟨⟨Z178,(R (R (R Z2864 u24 24) u40 40) u64 64),Z178,Z178⟩,⟨Z811,Z3508,Z811,Z811⟩,Z1415,Z2170⟩,⟨⟨(R u39 Z315 39),Z3067,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z989,Z3660,Z989,Z989⟩,Z1557,(R u41 Z2293 41)⟩,⟨⟨Z522,(R Z3236 u64 64),Z522,Z522⟩,⟨Z1127,Z3803,Z1127,Z1127⟩,(R Z1736 u33 33),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z87,Z2738,Z87,Z87⟩,⟨(R u94 Z705 94),Z3397,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u89 Z1317 89),(R u39 Z1994 39)⟩,⟨⟨(R u1 Z207 1),Z2965,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z827,Z3536,Z827,Z827⟩,Z1437,(R u105 Z2209 105)⟩,⟨⟨(R Z352 u103 103),(R Z3104 u116 116),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1017,Z3686,Z1017,Z1017⟩,Z1581,(R Z2379 u109 109)⟩,⟨⟨Z556,Z3261,Z556,Z556⟩,⟨(R Z1169 u24 24),Z3847,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u39 Z1772 39),Z2548⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z743,Z3436,Z743,Z743⟩,(R u25 Z1355 25),(R u104 Z2074 104)⟩,⟨⟨Z276,Z3004,Z276,Z276⟩,⟨Z922,Z3586,Z922,Z922⟩,(R u94 (R u89 Z1474 89) 94),Z2238⟩,⟨⟨(R u104 Z394 104),Z3140,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1046,Z3730,Z1046,Z1046⟩,Z1601,(R u39 Z2400 39)⟩,⟨⟨(R Z588 u16 16),Z3304,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1196,Z3864,Z1196,Z1196⟩,Z1827,Z2600⟩⟩,⟨⟨⟨Z153,(R u39 Z2807 39),Z153,Z153⟩,⟨Z768,Z3462,Z768,Z768⟩,Z1399,(R u41 Z2121 41)⟩,⟨⟨Z295,Z3034,Z295,Z295⟩,⟨Z955,Z3632,Z955,Z955⟩,(R u94 Z1538 94),Z2261⟩,⟨⟨(R Z484 u9 9),(R Z3205 u118 118),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1083,Z3767,Z1083,Z1083⟩,(R u94 Z1643 94),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨Z1239,Z3880,Z1239,Z1239⟩,(R u104 Z1862 104),Z2641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u49 Z2699 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3349,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨(R u89 Z1277 89),Z3915,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R (R (R Z1950 u6 6) u40 40) u46 46)⟩,⟨⟨Z183,(R u104 Z2876 104),Z183,Z183⟩,⟨Z815,Z3514,Z815,Z815⟩,Z1425,(R u41 Z2174 41)⟩,⟨⟨(R u39 Z319 39),(R Z3074 u64 64),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z997,Z3668,Z997,Z997⟩,Z1561,Z2366⟩,⟨⟨Z532,Z3248,Z532,Z532⟩,⟨(R Z1144 u118 118),Z3822,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1751,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z713 94),Z3415,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u94 (R u89 Z1321 89) 94),(R (R u39 Z1998 39) u40 40)⟩,⟨⟨(R Z218 u6 6),(R Z2971 u57 57),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z895,Z3543,Z895,Z895⟩,Z1441,Z2221⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3109,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1023,Z3701,Z1023,Z1023⟩,Z1585,Z2385⟩,⟨⟨(R Z564 u73 73),Z3292,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R Z1173 u24 24),Z3852,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u39 Z1782 39),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2792,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z747 u16 16),Z3443,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1368 89),(R u104 (R Z2078 u103 103) 104)⟩,⟨⟨Z283,Z3008,Z283,Z283⟩,⟨Z928,Z3608,Z928,Z928⟩,(R u89 Z1485 89),Z2242⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨Z1057,Z3738,Z1057,Z1057⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2414⟩,⟨⟨Z593,Z3308,Z593,Z593⟩,⟨Z1200,Z3868,Z1200,Z1200⟩,Z1834,(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z157,Z2818,Z157,Z157⟩,⟨Z772,Z3488,Z772,Z772⟩,Z1403,(R Z2143 u46 46)⟩,⟨⟨Z299,Z3044,Z299,Z299⟩,⟨(R Z960 u17 17),Z3639,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u94 Z1542 94),Z2265⟩,⟨⟨Z499,Z3224,Z499,Z499⟩,⟨(R Z1094 u81 81),Z3774,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u94 Z1647 94),Z2467⟩,⟨⟨Z621,Z3325,Z621,Z621⟩,⟨Z1243,Z3884,Z1243,Z1243⟩,(R u39 Z1874 39),Z2645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z632,Z3331,Z632,Z632⟩,⟨Z1248,Z3897,Z1248,Z1248⟩,(R u39 Z1886 39)⟩,⟨⟨Z162,(R Z2834 u103 103),Z162,Z162⟩,⟨Z804,Z3496,Z804,Z804⟩,Z1408,(R u105 Z2148 105)⟩,⟨⟨Z305,Z3052,Z305,Z305⟩,⟨Z970,Z3649,Z970,Z970⟩,(R u94 Z1547 94),Z2270⟩,⟨⟨(R Z510 u73 73),Z3229,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1118 u6 6) u24 24),Z3789,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,Z1724,(R u104 Z2478 104)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2720 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3363,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,(R u25 Z1292 25),(R Z1975 u118 118)⟩,⟨⟨Z189,Z2958,Z189,Z189⟩,⟨Z820,Z3525,Z820,Z820⟩,Z1430,(R u41 Z2186 41)⟩,⟨⟨Z331,Z3082,Z331,Z331⟩,⟨Z1009,Z3675,Z1009,Z1009⟩,Z1569,Z2371⟩,⟨⟨Z543,Z3254,Z543,Z543⟩,⟨Z1162,Z3829,Z1162,Z1162⟩,(R Z1760 u97 97),(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2750,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z724,Z3425,Z724,Z724⟩,(R u25 Z1342 25),(R u104 Z2067 104)⟩,⟨⟨(R u65 Z232 65),Z2987,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z902,Z3560,Z902,Z902⟩,(R u25 Z1458 25),Z2231⟩,⟨⟨(R u104 Z383 104),Z3120,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1038 u116 116),Z3710,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1593,(R u39 Z2390 39)⟩,⟨⟨Z573,Z3297,Z573,Z573⟩,⟨Z1187,Z3857,Z1187,Z1187⟩,(R (R Z1814 u97 97) u103 103),(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z146,(R u39 Z2797 39),Z146,Z146⟩,⟨Z756,Z3451,Z756,Z756⟩,(R u89 Z1379 89),(R u41 Z2090 41)⟩,⟨⟨Z288,(R Z3022 u57 57),Z288,Z288⟩,⟨Z941,Z3614,Z941,Z941⟩,(R u94 Z1528 94),Z2254⟩,⟨⟨Z474,(R (R Z3183 u30 30) u46 46),Z474,Z474⟩,⟨(R Z1068 u17 17),Z3759,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z2430 u103 103) u109 109)⟩,⟨⟨Z603,Z3313,Z603,Z603⟩,⟨Z1232,Z3873,Z1232,Z1232⟩,(R Z1843 u40 40),Z2634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2686 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z643 u9 9),Z3335,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1253,Z3903,Z1253,Z1253⟩,(R (R (R Z1923 u97 97) u103 103) u109 109)⟩,⟨⟨Z175,(R (R Z2861 u40 40) u64 64),Z175,Z175⟩,⟨Z808,Z3503,Z808,Z808⟩,Z1412,(R u105 Z2152 105)⟩,⟨⟨(R u39 Z309 39),Z3061,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z985 u81 81),Z3654,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1553,(R u41 Z2287 41)⟩,⟨⟨Z519,(R Z3233 u64 64),Z519,Z519⟩,⟨(R u94 Z1123 94),Z3794,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1728,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2731 u118 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z699,Z3393,Z699,Z699⟩,(R Z1314 u30 30),(R u39 Z1991 39)⟩,⟨⟨Z194,Z2962,Z194,Z194⟩,⟨Z824,Z3531,Z824,Z824⟩,Z1434,(R u105 Z2200 105)⟩,⟨⟨Z343,Z3101,Z343,Z343⟩,⟨Z1013,Z3682,Z1013,Z1013⟩,Z1573,Z2375⟩,⟨⟨Z547,Z3258,Z547,Z547⟩,⟨Z1166,Z3842,Z1166,Z1166⟩,Z1765,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z739,Z3432,Z739,Z739⟩,(R u25 Z1352 25),(R u104 Z2071 104)⟩,⟨⟨(R u65 Z239 65),(R Z2995 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z908 u17 17),Z3577,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1465 25),Z2235⟩,⟨⟨(R u104 Z389 104),(R Z3131 u57 57),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1042,Z3724,Z1042,Z1042⟩,Z1597,(R u39 Z2397 39)⟩,⟨⟨Z585,Z3301,Z585,Z585⟩,⟨Z1192,Z3861,Z1192,Z1192⟩,Z1821,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z150,(R u39 Z2804 39),Z150,Z150⟩,⟨Z763,Z3456,Z763,Z763⟩,(R u89 Z1383 89),Z2117⟩,⟨⟨Z292,Z3031,Z292,Z292⟩,⟨Z945,Z3618,Z945,Z945⟩,(R u94 Z1535 94),Z2258⟩,⟨⟨Z478,(R u94 Z3191 94),Z478,Z478⟩,⟨Z1076,Z3763,Z1076,Z1076⟩,Z1637,(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨Z1236,Z3877,Z1236,Z1236⟩,(R u104 Z1851 104),Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2693 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z652,Z3340,Z652,Z652⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3910,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R (R Z1946 u6 6) u40 40) u46 46)⟩,⟨⟨Z179,(R (R (R Z2865 u24 24) u40 40) u64 64),Z179,Z179⟩,⟨Z812,Z3509,Z812,Z812⟩,Z1416,(R u41 Z2171 41)⟩,⟨⟨(R u39 Z316 39),Z3068,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z991,Z3663,Z991,Z991⟩,Z1558,(R u41 Z2294 41)⟩,⟨⟨Z529,Z3242,Z529,Z529⟩,⟨(R u94 Z1129 94),Z3806,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R Z1737 u33 33),(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z88,Z2742,Z88,Z88⟩,⟨(R u94 Z707 94),Z3399,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u89 Z1318 89),(R u39 Z1995 39)⟩,⟨⟨(R u1 Z211 1),Z2966,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z829,Z3538,Z829,Z829⟩,Z1438,(R u105 Z2210 105)⟩,⟨⟨Z353,Z3105,Z353,Z353⟩,⟨Z1018,Z3688,Z1018,Z1018⟩,Z1582,(R Z2380 u109 109)⟩,⟨⟨Z557,Z3262,Z557,Z557⟩,⟨(R Z1170 u24 24),Z3848,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1773,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2789,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z744,Z3437,Z744,Z744⟩,(R u25 Z1356 25),(R u104 Z2075 104)⟩,⟨⟨Z277,Z3005,Z277,Z277⟩,⟨Z923,Z3587,Z923,Z923⟩,(R u94 (R u89 Z1478 89) 94),Z2239⟩,⟨⟨(R u104 Z397 104),Z3146,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1050,Z3732,Z1050,Z1050⟩,Z1602,Z2401⟩,⟨⟨Z589,Z3305,Z589,Z589⟩,⟨Z1197,Z3865,Z1197,Z1197⟩,Z1828,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z154,Z2809,Z154,Z154⟩,⟨Z769,Z3464,Z769,Z769⟩,Z1400,(R u41 Z2125 41)⟩,⟨⟨Z296,Z3035,Z296,Z296⟩,⟨Z956,Z3633,Z956,Z956⟩,(R u94 Z1539 94),Z2262⟩,⟨⟨Z496,Z3211,Z496,Z496⟩,⟨Z1084,Z3769,Z1084,Z1084⟩,(R u94 Z1644 94),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z617,Z3322,Z617,Z617⟩,⟨Z1240,Z3881,Z1240,Z1240⟩,(R Z1868 u116 116),Z2642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u49 Z2700 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3351,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3916,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R u104 Z1951 104)⟩,⟨⟨Z184,(R u104 Z2886 104),Z184,Z184⟩,⟨Z816,Z3515,Z816,Z816⟩,Z1426,(R u41 Z2182 41)⟩,⟨⟨(R u39 Z320 39),(R Z3075 u64 64),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z998,Z3670,Z998,Z998⟩,Z1562,Z2367⟩,⟨⟨(R Z533 u9 9),Z3249,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1148,Z3823,Z1148,Z1148⟩,Z1752,Z2522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z714 94),Z3417,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u89 Z1322 89),(R (R u39 Z1999 39) u40 40)⟩,⟨⟨(R u65 Z221 65),Z2983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z896,Z3553,Z896,Z896⟩,Z1442,Z2223⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z3113,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1026,Z3703,Z1026,Z1026⟩,Z1586,Z2386⟩,⟨⟨Z565,Z3293,Z565,Z565⟩,⟨Z1174,Z3853,Z1174,Z1174⟩,(R u39 Z1784 39),Z2575⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u39 Z2793 39),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z748 u16 16),Z3445,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u89 Z1369 89),(R u104 (R Z2079 u103 103) 104)⟩,⟨⟨Z284,Z3009,Z284,Z284⟩,⟨(R Z931 u81 81),Z3610,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u89 Z1486 89),Z2243⟩,⟨⟨Z470,(R (R Z3179 u46 46) u64 64),Z470,Z470⟩,⟨Z1058,Z3741,Z1058,Z1058⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2415⟩,⟨⟨Z594,Z3309,Z594,Z594⟩,⟨Z1228,Z3869,Z1228,Z1228⟩,Z1838,(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z158,Z2820,Z158,Z158⟩,⟨Z773,Z3489,Z773,Z773⟩,Z1404,(R u105 Z2144 105)⟩,⟨⟨Z300,Z3045,Z300,Z300⟩,⟨(R Z962 u17 17),Z3641,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u94 Z1543 94),Z2266⟩,⟨⟨Z500,Z3225,Z500,Z500⟩,⟨Z1095,Z3776,Z1095,Z1095⟩,(R u94 Z1648 94),(R u104 Z2469 104)⟩,⟨⟨Z622,Z3326,Z622,Z622⟩,⟨Z1244,Z3885,Z1244,Z1244⟩,(R u39 Z1875 39),Z2646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2652,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z633,Z3332,Z633,Z633⟩,⟨Z1249,Z3898,Z1249,Z1249⟩,Z1891⟩,⟨⟨Z165,(R Z2836 u103 103),Z165,Z165⟩,⟨Z805,Z3498,Z805,Z805⟩,Z1409,(R u105 Z2149 105)⟩,⟨⟨Z306,Z3054,Z306,Z306⟩,⟨Z971,Z3651,Z971,Z971⟩,(R u94 Z1548 94),Z2271⟩,⟨⟨Z512,Z3230,Z512,Z512⟩,⟨(R (R (R Z1119 u6 6) u24 24) u30 30),Z3791,(R (R (R Z1119 u6 6) u24 24) u30 30),(R (R (R Z1119 u6 6) u24 24) u30 30)⟩,Z1725,(R u104 Z2479 104)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2724 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),Z3370,(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46)⟩,(R u25 Z1296 25),(R u39 Z1988 39)⟩,⟨⟨Z190,Z2959,Z190,Z190⟩,⟨Z821,Z3527,Z821,Z821⟩,Z1431,Z2195⟩,⟨⟨Z332,Z3094,Z332,Z332⟩,⟨(R Z1010 u24 24),Z3677,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1570,Z2372⟩,⟨⟨Z544,Z3255,Z544,Z544⟩,⟨Z1163,Z3830,Z1163,Z1163⟩,(R Z1761 u97 97),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2751,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z735,Z3427,Z735,Z735⟩,(R u25 Z1343 25),(R u104 Z2068 104)⟩,⟨⟨(R u65 Z233 65),Z2988,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z903,Z3561,Z903,Z903⟩,(R u25 Z1459 25),Z2232⟩,⟨⟨Z385,Z3121,Z385,Z385⟩,⟨(R Z1039 u116 116),Z3712,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1594,(R u39 Z2391 39)⟩,⟨⟨Z575,Z3298,Z575,Z575⟩,⟨Z1189,Z3858,Z1189,Z1189⟩,(R (R Z1817 u97 97) u103 103),(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z147,(R u39 Z2801 39),Z147,Z147⟩,⟨Z759,Z3452,Z759,Z759⟩,(R u89 Z1380 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z289,(R Z3023 u57 57),Z289,Z289⟩,⟨Z942,Z3615,Z942,Z942⟩,(R u94 Z1529 94),Z2255⟩,⟨⟨Z475,(R (R (R Z3184 u30 30) u46 46) u64 64),Z475,Z475⟩,⟨Z1070,Z3760,Z1070,Z1070⟩,(R u94 Z1634 94),(R (R Z2434 u103 103) u109 109)⟩,⟨⟨Z606,Z3314,Z606,Z606⟩,⟨Z1233,Z3874,Z1233,Z1233⟩,(R Z1844 u40 40),Z2635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2687 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z644 u9 9),Z3337,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1256 25),Z3904,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1924⟩,⟨⟨Z176,(R (R Z2862 u24 24) u64 64),Z176,Z176⟩,⟨Z809,Z3505,Z809,Z809⟩,Z1413,(R u105 Z2153 105)⟩,⟨⟨(R u39 Z310 39),Z3062,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z986 u81 81),Z3656,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1555,(R u41 Z2288 41)⟩,⟨⟨Z520,(R Z3234 u64 64),Z520,Z520⟩,⟨Z1124,Z3800,Z1124,Z1124⟩,Z1731,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2736,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z702,Z3394,Z702,Z702⟩,(R u94 (R u89 Z1315 89) 94),(R u39 Z1992 39)⟩,⟨⟨(R u1 Z205 1),Z2963,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z825,Z3533,Z825,Z825⟩,Z1435,(R u105 Z2207 105)⟩,⟨⟨(R Z348 u103 103),(R Z3102 u116 116),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1014 u24 24),Z3683,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1575,(R Z2377 u109 109)⟩,⟨⟨Z548,Z3259,Z548,Z548⟩,⟨Z1167,Z3843,Z1167,Z1167⟩,(R u39 Z1770 39),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z740,Z3433,Z740,Z740⟩,(R u25 Z1353 25),(R u104 Z2072 104)⟩,⟨⟨Z244,(R Z2997 u121 121),Z244,Z244⟩,⟨Z920,Z3581,Z920,Z920⟩,(R u25 Z1466 25),Z2236⟩,⟨⟨Z391,Z3133,Z391,Z391⟩,⟨Z1044,Z3725,Z1044,Z1044⟩,Z1598,Z2398⟩,⟨⟨(R Z586 u16 16),Z3302,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1193,Z3862,Z1193,Z1193⟩,Z1822,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z151,Z2805,Z151,Z151⟩,⟨Z766,Z3458,Z766,Z766⟩,Z1392,(R u41 Z2119 41)⟩,⟨⟨Z293,Z3032,Z293,Z293⟩,⟨Z946,Z3619,Z946,Z946⟩,(R u94 Z1536 94),Z2259⟩,⟨⟨Z479,(R u94 Z3194 94),Z479,Z479⟩,⟨Z1078,Z3764,Z1078,Z1078⟩,Z1641,(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨Z614,Z3319,Z614,Z614⟩,⟨Z1237,Z3878,Z1237,Z1237⟩,(R u104 Z1855 104),Z2639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2694 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z658,Z3341,Z658,Z658⟩,⟨(R u89 Z1272 89),Z3911,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R (R Z1947 u6 6) u40 40)⟩,⟨⟨Z181,(R (R (R Z2866 u24 24) u40 40) u64 64),Z181,Z181⟩,⟨Z813,Z3510,Z813,Z813⟩,Z1417,(R u41 Z2172 41)⟩,⟨⟨Z317,Z3072,Z317,Z317⟩,⟨Z992,Z3665,Z992,Z992⟩,Z1559,(R u41 Z2295 41)⟩,⟨⟨Z530,Z3244,Z530,Z530⟩,⟨(R u94 Z1135 94),Z3813,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1749,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2743,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z709 94),Z3412,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u94 (R u89 Z1319 89) 94),(R u39 Z1996 39)⟩,⟨⟨(R u1 Z212 1),(R Z2968 u57 57),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z883,Z3540,Z883,Z883⟩,Z1439,(R u105 Z2211 105)⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z3107,(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1020,Z3697,Z1020,Z1020⟩,Z1583,Z2382⟩,⟨⟨(R Z560 u73 73),Z3263,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R Z1171 u24 24),Z3849,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1774,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u39 Z2790 39),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z745 u16 16),Z3439,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1357 25),(R u104 Z2076 104)⟩,⟨⟨Z281,Z3006,Z281,Z281⟩,⟨Z924,Z3591,Z924,Z924⟩,(R u94 (R u89 Z1479 89) 94),Z2240⟩,⟨⟨(R u104 Z398 104),(R (R Z3156 u109 109) u121 121),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1052,Z3733,Z1052,Z1052⟩,Z1605,(R u39 Z2402 39)⟩,⟨⟨(R Z590 u16 16),Z3306,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1198,Z3866,Z1198,Z1198⟩,Z1832,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z155,Z2815,Z155,Z155⟩,⟨Z770,Z3465,Z770,Z770⟩,Z1401,(R u41 Z2126 41)⟩,⟨⟨Z297,Z3042,Z297,Z297⟩,⟨(R Z957 u17 17),Z3635,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u94 Z1540 94),Z2263⟩,⟨⟨Z497,Z3222,Z497,Z497⟩,⟨(R Z1089 u81 81),Z3771,(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u94 Z1645 94),(R u104 Z2463 104)⟩,⟨⟨Z618,Z3323,Z618,Z618⟩,⟨Z1241,Z3882,Z1241,Z1241⟩,Z1871,Z2643⟩⟩⟩,⟨⟨⟨⟨(R Z61 u6 6),Z2705,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨Z671,Z3355,Z671,Z671⟩,Z1288,(R u104 Z1954 104)⟩,⟨⟨Z185,(R (R Z2888 u116 116) u118 118),Z185,Z185⟩,⟨Z817,Z3521,Z817,Z817⟩,Z1427,(R u41 Z2183 41)⟩,⟨⟨Z321,Z3076,Z321,Z321⟩,⟨Z1003,Z3671,Z1003,Z1003⟩,Z1563,Z2368⟩,⟨⟨(R Z535 u9 9),Z3250,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1159,Z3826,Z1159,Z1159⟩,Z1753,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2747,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z715,Z3418,Z715,Z715⟩,(R u89 Z1323 89),(R (R u39 Z2000 39) u40 40)⟩,⟨⟨(R u65 Z225 65),Z2984,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z897,Z3555,Z897,Z897⟩,Z1443,Z2228⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3114,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1029,Z3704,Z1029,Z1029⟩,Z1587,(R u39 Z2387 39)⟩,⟨⟨Z567,Z3294,Z567,Z567⟩,⟨Z1180,Z3854,Z1180,Z1180⟩,(R Z1789 u33 33),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z749 u16 16),Z3446,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u89 Z1370 89),(R u104 (R Z2081 u103 103) 104)⟩,⟨⟨Z285,Z3016,Z285,Z285⟩,⟨(R Z933 u81 81),Z3611,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1490 89),Z2245⟩,⟨⟨Z471,(R (R Z3180 u30 30) u64 64),Z471,Z471⟩,⟨(R Z1063 u17 17),Z3752,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2418⟩,⟨⟨Z599,Z3310,Z599,Z599⟩,⟨Z1229,Z3870,Z1229,Z1229⟩,(R Z1839 u40 40),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z159,Z2822,Z159,Z159⟩,⟨Z774,Z3491,Z774,Z774⟩,Z1405,(R u105 Z2145 105)⟩,⟨⟨Z302,(R Z3046 u121 121),Z302,Z302⟩,⟨Z967,Z3644,Z967,Z967⟩,(R u94 Z1544 94),Z2267⟩,⟨⟨Z501,Z3226,Z501,Z501⟩,⟨Z1102,Z3778,Z1102,Z1102⟩,Z1657,(R u104 Z2470 104)⟩,⟨⟨Z626,Z3327,Z626,Z626⟩,⟨Z1245,Z3886,Z1245,Z1245⟩,Z1879,Z2647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697822 ok697822)
