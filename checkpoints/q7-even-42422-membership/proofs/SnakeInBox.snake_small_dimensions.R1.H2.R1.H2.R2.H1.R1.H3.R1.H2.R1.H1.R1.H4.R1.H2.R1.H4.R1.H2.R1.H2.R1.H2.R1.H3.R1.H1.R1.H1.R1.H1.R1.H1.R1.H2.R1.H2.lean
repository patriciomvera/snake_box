import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255283307) (lf 57349) (lf 57349)) (node (lf 1812111373) (lf 3358987) (lf 1812111373) (lf 1812111373)) (lf 7986405399) (lf 14027415695)) (node (node (lf 40134926016521) (lf 202317723713644) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026915284316102788) (lf 3260715) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12685107371) (lf 14295802005)) (node (node (lf 95117487743115) (lf 69827377979451) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578930204810) (lf 3391821) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 106115691307167) (lf 6510321755)) (node (node (lf 5704458261) (lf 140204578889951) (lf 5704458261) (lf 5704458261)) (node (lf 106114751783085) (lf 3309943) (lf 106114751783085) (lf 106114751783085)) (lf 1468229559387750471) (lf 140752589668560))) (node (node (node (lf 4630683653) (lf 1126030764498567338) (lf 4630683653) (lf 4630683653)) (node (lf 17044242358287) (lf 3195157) (lf 17044242358287) (lf 17044242358287)) (lf 66524816023607) (lf 999913480043151502)) (node (node (lf 92919001391241) (lf 68727329300533) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 3195187) (lf 100617059377319) (lf 100617059377319)) (lf 8389107771) (lf 14967038103)) (node (node (lf 25839664226311) (lf 1144052860663316666) (lf 25839664226311) (lf 25839664226311)) (node (lf 103915728511147) (lf 3473755) (lf 103915728511147) (lf 103915728511147)) (lf 1441187619047702584) (lf 139103053766861)) (node (node (lf 47830836371463) (lf 141304358969569) (lf 47830836371463) (lf 47830836371463)) (node (lf 132504104607913) (lf 3391869) (lf 132504104607913) (lf 132504104607913)) (lf 13490512069) (lf 6778560549))) (node (node (node (lf 1543577607) (lf 68726792233005) (lf 1543577607) (lf 1543577607)) (node (lf 122606218076311) (lf 3162395) (lf 122606218076311) (lf 122606218076311)) (lf 106115288719529) (lf 132505178579145)) (node (node (lf 2885902347) (lf 69827109511223) (lf 2885902347) (lf 2885902347)) (node (lf 92919941079177) (lf 3309881) (lf 92919941079177) (lf 92919941079177)) (lf 139101174472877) (lf 8120868889)) (node (node (lf 10671480971) (lf 114852565098911132447113276) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810471) (lf 3228003) (lf 61026049810471) (lf 61026049810471)) (lf 1153027620231151800) (lf 69825364451359)) (node (node (lf 1677910037) (lf 9482770506747171700928) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 1376296) (lf 1482805) (lf 1482805)) (lf 14698520779) (lf 2023655))) (node (node (node (lf 13355901063) (lf 132507192058031) (lf 13355901063) (lf 13355901063)) (node (lf 55528894308389) (lf 3490079) (lf 55528894308389) (lf 55528894308389)) (lf 7084382990303170461848) (lf 1794263)) (node (node (lf 1140957195) (lf 2039929) (lf 1140957195) (lf 1140957195)) (node (lf 32438613270539) (lf 3178821) (lf 32438613270539) (lf 32438613270539)) (lf 69823350956063) (lf 8255135771)) (node (node (lf 114908697059469) (lf 69827243728959) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015240155279) (lf 3408241) (lf 105015240155279) (lf 105015240155279)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 12685058197) (lf 12249124496039062568972) (lf 16175112361)))) (node (node (node (node (lf 1106053) (lf 7449960523) (lf 1106053) (lf 1106053)) (node (lf 6241624091) (lf 3293453) (lf 6241624091) (lf 6241624091)) (lf 12416639127) (lf 16040730767)) (node (node (lf 84122371432583) (lf 16175194321) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239724216359) (lf 3391789) (lf 30239724216359) (lf 30239724216359)) (lf 12819325083) (lf 778327)) (node (node (lf 112709673787525) (lf 13946297033705294348346) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964965) (lf 3162451) (lf 59926403964965) (lf 59926403964965)) (lf 140200551866543) (lf 53332555767885)) (node (node (lf 10182981059645284720644) (lf 140204310257855) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318524493969) (lf 3449251) (lf 97318524493969) (lf 97318524493969)) (lf 14430052551) (lf 876647))) (node (node (node (lf 10000343173) (lf 68726792478797) (lf 10000343173) (lf 10000343173)) (node (lf 52228882915343) (lf 3326229) (lf 52228882915343) (lf 52228882915343)) (lf 35737953542185) (lf 1071978770662473870)) (node (node (lf 6198790635083801870468) (lf 139104933028069) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427527) (lf 3326259) (lf 127005338427527) (lf 127005338427527)) (lf 4362575917) (lf 1108007568553853078)) (node (node (lf 9961376916589078724614) (lf 68727732084845) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915460059277) (lf 3293535) (lf 103915460059277) (lf 103915460059277)) (lf 175926223028280) (lf 139103053717709)) (node (node (lf 87421443301511) (lf 141304358772929) (lf 87421443301511) (lf 87421443301511)) (node (lf 8855301943827497320616) (lf 3506557) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14027399365) (lf 1876133))) (node (node (node (lf 2617434119) (lf 62129856929839) (lf 2617434119) (lf 2617434119)) (node (lf 122608365592727) (lf 3293467) (lf 122608365592727) (lf 122608365592727)) (lf 136901614297257) (lf 132505178579089)) (node (node (lf 9597722763) (lf 13798732086666477748310) (lf 9597722763) (lf 9597722763)) (node (lf 12416524455) (lf 3522875) (lf 12416524455) (lf 12416524455)) (lf 1135012671898730668) (lf 8120770585)) (node (node (lf 11745222791) (lf 139105067245757) (lf 11745222791) (lf 11745222791)) (node (lf 34637770711055) (lf 3391845) (lf 34637770711055) (lf 34637770711055)) (lf 1613893) (lf 12913288357382577635358)) (node (node (lf 3825410069) (lf 9482761497348356702400) (lf 3825410069) (lf 3825410069)) (node (lf 7852204085) (lf 1638472) (lf 7852204085) (lf 7852204085)) (lf 120410282221707) (lf 16040911047))) (node (node (node (lf 13745036271623) (lf 17114718443) (lf 13745036271623) (lf 13745036271623)) (node (lf 10773132750418941878276) (lf 3260709) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 4228358203) (lf 696389)) (node (node (lf 5167489035) (lf 8121131065) (lf 5167489035) (lf 5167489035)) (node (lf 10994736881380318601226) (lf 3211591) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 34638307647519) (lf 16846135515)) (node (node (lf 97316510998665) (lf 69826975096895) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384971431) (lf 3506545) (lf 131403384971431) (lf 131403384971431)) (lf 125908377247941) (lf 17114587295)) (node (node (lf 3959644171) (lf 3449251) (lf 3959644171) (lf 3959644171)) (lf 16443154581) (lf 121509793849541) (lf 16712081609)))) (node (node (node (node (lf 1089541) (lf 7181262891) (lf 1089541) (lf 1089541)) (node (lf 6241624077) (lf 3326223) (lf 6241624077) (lf 6241624077)) (lf 16577454263) (lf 16040845515)) (node (node (lf 110511187370119) (lf 17248952497) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628540153895) (lf 3522861) (lf 56628540153895) (lf 56628540153895)) (lf 16845856923) (lf 6376054807)) (node (node (lf 918813498284261508) (lf 140204713140411) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59927477723149) (lf 3293523) (lf 59927477723149) (lf 59927477723149)) (lf 140200551833759) (lf 6510321741)) (node (node (lf 98966248267908) (lf 9445881521099197104318) (lf 98966248267908) (lf 98966248267908)) (node (lf 132503030849681) (lf 3162491) (lf 132503030849681) (lf 132503030849681)) (lf 14430036103) (lf 1925351))) (node (node (node (lf 11074117765) (lf 62129722662989) (lf 11074117765) (lf 11074117765)) (node (lf 52231030431759) (lf 3293463) (lf 52231030431759) (lf 52231030431759)) (lf 66524279119913) (lf 14027432081)) (node (node (lf 7379454317793767399556) (lf 139104664461493) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 3359031) (lf 22542605918217) (lf 22542605918217)) (lf 68723570810925) (lf 8120885321)) (node (node (lf 9731956875) (lf 68727329366109) (lf 9731956875) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 3408225) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 106115691389105) (lf 1135028616763703500)) (node (node (lf 118207768879239) (lf 141304224686305) (lf 118207768879239) (lf 118207768879239)) (node (lf 450613) (lf 3408255) (lf 450613) (lf 450613)) (lf 1663051) (lf 1892455))) (node (node (node (lf 9597689991) (lf 69826438324271) (lf 9597689991) (lf 9597689991)) (node (lf 999903581552459918) (lf 3440925) (lf 999903581552459918) (lf 999903581552459918)) (lf 136902151184565) (lf 132506252353681)) (node (node (lf 10403045515) (lf 140204444672215) (lf 10403045515) (lf 10403045515)) (node (lf 11342749833) (lf 3350935) (lf 11342749833) (lf 11342749833)) (lf 35738356244527) (lf 6241869899)) (node (node (lf 9346855575561) (lf 1153060609606975708) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 3424615) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 55531042086981) (lf 15101321431)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (node (lf 7852171301) (lf 2031736) (lf 7852171301) (lf 7852171301)) (lf 1053962173263995018) (lf 16712081639))) (node (node (node (lf 40134925950983) (lf 140203773452463) (lf 40134925950983) (lf 40134925950983)) (node (lf 10773348927599370608644) (lf 3260711) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4228341803) (lf 7852499029)) (node (node (lf 3020038157) (lf 17249018103) (lf 3020038157) (lf 3020038157)) (node (lf 102815948431499) (lf 3424585) (lf 102815948431499) (lf 102815948431499)) (lf 96114251527134608856891438) (lf 14967070875)) (node (node (lf 936828446616682632) (lf 14093884496544902398014) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131404458746023) (lf 3277173) (lf 131404458746023) (lf 131404458746023)) (lf 1026937276964864197) (lf 193520556818524)) (node (node (lf 50029859659787) (lf 3547567) (lf 50029859659787) (lf 50029859659787)) (lf 3825655847) (lf 990906280989769924) (lf 1117024664420122824)))) (node (node (node (node (lf 1409392645) (lf 16040943787) (lf 1409392645) (lf 1409392645)) (node (lf 1279072875734843404) (lf 3457297) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 9076653869361651826838) (lf 14966907023)) (node (node (lf 110510650499205) (lf 68727597867109) (lf 110510650499205) (lf 110510650499205)) (node (lf 56628003266567) (lf 3457327) (lf 56628003266567) (lf 56628003266567)) (lf 4362575931) (lf 7986667591)) (node (node (lf 1171471) (lf 140204578791643) (lf 1171471) (lf 1171471)) (node (lf 11068532865973856059404) (lf 3277145) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 9371810785588751548574) (lf 8389369941)) (node (node (lf 30238650343447) (lf 141304359002353) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766673) (lf 3277179) (lf 106114751766673) (lf 106114751766673)) (lf 4899528773) (lf 7315693637))) (node (node (node (lf 13221798021) (lf 62129722466349) (lf 13221798021) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 3424537) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 66524816023577) (lf 16175079633)) (node (node (lf 2885787659) (lf 1135041811574325428) (lf 2885787659) (lf 2885787659)) (node (lf 1333088032240467976) (lf 3522871) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 139101174472891) (lf 8120967253)) (node (node (lf 96217938927759) (lf 14020088513050675347548) (lf 96217938927759) (lf 96217938927759)) (node (lf 846771849111306380) (lf 3514795) (lf 846771849111306380) (lf 846771849111306380)) (lf 141300197728433) (lf 53332690034719)) (node (node (lf 963870386017198214) (lf 141303956250817) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499317) (lf 3539327) (lf 1499317) (lf 1499317)) (lf 1486246157188956235) (lf 7986798631))) (node (node (node (lf 10134610055) (lf 16175194347) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 3359007) (lf 29140078370853) (lf 29140078370853)) (lf 106115288604825) (lf 745559)) (node (node (lf 13624369291) (lf 140204310323383) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 3473729) (lf 1400875) (lf 1400875)) (lf 35738356211743) (lf 8255168603)) (node (node (lf 149534722342924) (lf 1139548161054572732) (lf 149534722342924) (lf 149534722342924)) (node (lf 11142328850567594819598) (lf 3260781) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 11953868503918762827780) (lf 15101321375)) (node (node (lf 101165338640532) (lf 3285391) (lf 101165338640532) (lf 101165338640532)) (lf 12416622757) (lf 59929625469003) (lf 16711999657))) (node (node (node (lf 22541666164741) (lf 1974385) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517413499013) (lf 3457321) (lf 99517413499013) (lf 99517413499013)) (lf 8254873643) (lf 14832804037)) (node (node (lf 5167489029) (lf 1153058410315284664) (lf 5167489029) (lf 5167489029)) (node (lf 129205167055019) (lf 3244363) (lf 129205167055019) (lf 129205167055019)) (lf 140200686117051) (lf 9224371956933029609626)) (node (node (lf 936845489248239752) (lf 141304358985951) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8781505959783715651726) (lf 3211639) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1630279) (lf 1153045214564942032)) (node (node (lf 120407194820747) (lf 3457287) (lf 120407194820747) (lf 120407194820747)) (lf 4228309015) (lf 990904631520952460) (lf 1117024664419893416))))) (node (node (node (node (node (lf 90117) (lf 7315742795) (lf 90117) (lf 90117)) (node (lf 6241345557) (lf 3457291) (lf 6241345557) (lf 6241345557)) (lf 93696104730989123407757334) (lf 16040730823)) (node (node (lf 40134926082057) (lf 24696987758) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026919682362613892) (lf 3309867) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12685107355) (lf 16443416725)) (node (node (lf 112709673787531) (lf 68727731871803) (lf 112709673787531) (lf 112709673787531)) (node (lf 1053944579064422538) (lf 3457357) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 140200686117039) (lf 68725718605901)) (node (node (lf 3556941829) (lf 140204578889919) (lf 3556941829) (lf 3556941829)) (node (lf 97318524526737) (lf 3375481) (lf 97318524526737) (lf 97318524526737)) (lf 1468220762355195910) (lf 140752589652176))) (node (node (node (lf 4630814725) (lf 68727060930667) (lf 4630814725) (lf 4630814725)) (node (lf 34636696870935) (lf 3227925) (lf 34636696870935) (lf 34636696870935)) (lf 31339772715033) (lf 1071971074081079438)) (node (node (lf 110511187435657) (lf 68727329169461) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218610196615) (lf 3227955) (lf 96218610196615) (lf 96218610196615)) (lf 35738221977645) (lf 16577650887)) (node (node (lf 25840603766799) (lf 1135045110511911098) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292621) (lf 3539291) (lf 97318390292621) (lf 97318390292621)) (lf 1441187619047702584) (lf 123709890928845)) (node (node (lf 47832447049751) (lf 141304358969537) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030800529) (lf 3416479) (lf 132503030800529) (lf 132503030800529)) (lf 110514274869385) (lf 13134604257418382180388))) (node (node (node (lf 1543626759) (lf 110016824868412175078228012) (lf 1543626759) (lf 1543626759)) (node (lf 122606218076303) (lf 3195163) (lf 122606218076303) (lf 122606218076303)) (lf 106115288719513) (lf 114912724066449)) (node (node (lf 5033385995) (lf 66528440148023) (lf 5033385995) (lf 5033385995)) (node (lf 11342766245) (lf 3359035) (lf 11342766245) (lf 11342766245)) (lf 139100905971885) (lf 8120967241)) (node (node (lf 11745222795) (lf 14020088509751603462204) (lf 11745222795) (lf 11745222795)) (node (lf 34637770743823) (lf 3260771) (lf 34637770743823) (lf 34637770743823)) (lf 1153027620231151792) (lf 69825364418591)) (node (node (lf 1677910025) (lf 9482770506747171569856) (lf 1677910025) (lf 1677910025)) (node (lf 4094107701) (lf 1409068) (lf 4094107701) (lf 4094107701)) (lf 15772262603) (lf 1892551))) (node (node (node (lf 13356032135) (lf 17114734831) (lf 13356032135) (lf 13356032135)) (node (lf 55528088969221) (lf 3522847) (lf 55528088969221) (lf 55528088969221)) (lf 9150449853405433594024) (lf 14631485652)) (node (node (lf 24740152582155) (lf 8121147509) (lf 24740152582155) (lf 24740152582155)) (node (lf 58827831877675) (lf 3260741) (lf 58827831877675) (lf 58827831877675)) (lf 34638576082975) (lf 104576584825608357357895706)) (node (node (lf 97316511015049) (lf 69827243663455) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 3441009) (lf 131404458762415) (lf 131404458762415)) (lf 112713432342661) (lf 17114587351)) (node (node (lf 2080595979) (lf 3391749) (lf 2080595979) (lf 2080595979)) (lf 16443220149) (lf 12249124504285601153036) (lf 16711983305)))) (node (node (node (node (lf 1138821) (lf 7449960491) (lf 1138821) (lf 1138821)) (node (lf 4093812749) (lf 3211535) (lf 4093812749) (lf 4093812749)) (lf 16577405111) (lf 14966939847)) (node (node (lf 92918464454791) (lf 16175194289) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841275035655) (lf 3440941) (lf 25841275035655) (lf 25841275035655)) (lf 16845889723) (lf 712775)) (node (node (lf 112711552868493) (lf 13946306040904549089338) (lf 112711552868493) (lf 112711552868493)) (node (lf 59927477723179) (lf 3195219) (lf 59927477723179) (lf 59927477723179)) (lf 140200551866527) (lf 68725987057749)) (node (node (lf 99516071190661) (lf 9445881521099734106334) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849705) (lf 3473785) (lf 132503030849705) (lf 132503030849705)) (lf 15503794375) (lf 194620672491620))) (node (node (node (lf 11074084997) (lf 68726792478765) (lf 11074084997) (lf 11074084997)) (node (lf 52231030431771) (lf 3162391) (lf 52231030431771) (lf 52231030431771)) (lf 35737953542169) (lf 14027432137)) (node (node (lf 7379382255801213173892) (lf 139104933028053) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981128999046) (lf 3391797) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 68723839311917) (lf 6510272585)) (node (node (lf 9961448981879698046982) (lf 68727732084829) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 3318163) (lf 97318390243469) (lf 97318390243469)) (lf 175926223011896) (lf 1008927827197329612)) (node (node (lf 100615985504407) (lf 141304224751857) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 3539325) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13490495625) (lf 16443547845))) (node (node (node (lf 4764917767) (lf 69826572574823) (lf 4764917767) (lf 4764917767)) (node (lf 855771350710796430) (lf 3326235) (lf 855771350710796430) (lf 855771350710796430)) (lf 136901614297241) (lf 132506252353737)) (node (node (lf 10403029131) (lf 13798705064517816729654) (lf 10403029131) (lf 10403029131)) (node (lf 11342766217) (lf 3211583) (lf 11342766217) (lf 11342766217)) (lf 1135011022429913260) (lf 12691792315561036808216)) (node (node (lf 11745353871) (lf 139105067049149) (lf 11745353871) (lf 11745353871)) (node (lf 61027123585063) (lf 3424613) (lf 61027123585063) (lf 61027123585063)) (lf 46734412161093) (lf 15101321435)) (node (node (lf 3825410057) (lf 3162371) (lf 3825410057) (lf 3825410057)) (node (lf 4094074917) (lf 1671244) (lf 4094074917) (lf 4094074917)) (lf 129206375243915) (lf 16040911015))) (node (node (node (lf 22541129293831) (lf 140203773485231) (lf 22541129293831) (lf 22541129293831)) (node (lf 10773348927599370633253) (lf 3309861) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 4094124075) (lf 958549)) (node (node (lf 1140957189) (lf 1693419988264583224) (lf 1140957189) (lf 1140957189)) (node (lf 102816082665643) (lf 3260743) (lf 102816082665643) (lf 102816082665643)) (lf 69823216672815) (lf 14832853147)) (node (node (lf 114910844559501) (lf 69826438225983) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015105904783) (lf 3539313) (lf 105015105904783) (lf 105015105904783)) (lf 117111747289221) (lf 9371954918371161194654)) (node (node (lf 6107127819) (lf 3482023) (lf 6107127819) (lf 6107127819)) (lf 9002857885867424645268) (lf 112713566560397) (lf 16712081577)))) (node (node (node (node (lf 1409359877) (lf 109412288176133265261412394) (lf 1409359877) (lf 1409359877)) (node (lf 1279055281267048460) (lf 3375377) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 12282290327) (lf 14966939791)) (node (node (lf 110512261111943) (lf 16174948529) (lf 110512261111943) (lf 110512261111943)) (node (lf 56627600613383) (lf 3359023) (lf 56627600613383) (lf 56627600613383)) (lf 9224227824150619963546) (lf 6376054855)) (node (node (lf 918828891648401546) (lf 139105067163867) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11068316684945203691532) (lf 3342675) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 140200551768223) (lf 8389402717)) (node (node (lf 116560313360516) (lf 9445881518900173848766) (lf 116560313360516) (lf 116560313360516)) (node (lf 106114751766697) (lf 3187075) (lf 106114751766697) (lf 106114751766697)) (lf 15503777927) (lf 15705358564))) (node (node (node (lf 13221601413) (lf 62129722662957) (lf 13221601413) (lf 13221601413)) (node (lf 10551816850382935736334) (lf 3326231) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 66524279119897) (lf 15101206729)) (node (node (lf 1138699) (lf 139104664330421) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 3424567) (lf 31338833174537) (lf 31338833174537)) (lf 8389107765) (lf 5839069209)) (node (node (lf 87420906365063) (lf 68727329366077) (lf 87420906365063) (lf 87420906365063)) (node (lf 846773498580123812) (lf 3440993) (lf 846773498580123812) (lf 846773498580123812)) (lf 141300197744817) (lf 1135030266232471756)) (node (node (lf 118209782161559) (lf 141304224686273) (lf 118209782161559) (lf 118209782161559)) (node (lf 483381) (lf 3441023) (lf 483381) (lf 483381)) (lf 58829979623499) (lf 7986864231))) (node (node (node (lf 10134560903) (lf 69826438291503) (lf 10134560903) (lf 10134560903)) (node (lf 999903581552427150) (lf 3473693) (lf 999903581552427150) (lf 999903581552427150)) (lf 101716973658265) (lf 8855446076609772716176)) (node (node (lf 11476787339) (lf 140204444672183) (lf 11476787339) (lf 11476787339)) (node (lf 12416589993) (lf 3375425) (lf 12416589993) (lf 12416589993)) (lf 35738356244511) (lf 8255152219)) (node (node (lf 1224988445433233416) (lf 1153060609606975676) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594852390) (lf 3506535) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 46734412128261) (lf 140202833862871)) (node (node (lf 101715094462601) (lf 3227907) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852171285) (lf 2064508) (lf 7852171285) (lf 7852171285)) (lf 1679437) (lf 16175128777))) (node (node (node (lf 13745036271621) (lf 16040911023) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517413531813) (lf 3309863) (lf 99517413531813) (lf 99517413531813)) (lf 4228341787) (lf 7852433477)) (node (node (lf 5167521805) (lf 16712130745) (lf 5167521805) (lf 5167521805)) (node (lf 129205167038635) (lf 3457353) (lf 129205167038635) (lf 129205167038635)) (lf 96114251522628260181950494) (lf 16846119115)) (node (node (lf 7674638247921714299016) (lf 14093884496544365527102) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7010555477762724118670) (lf 3309941) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1026932878649892996) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3358983) (lf 50031738740763) (lf 50031738740763)) (lf 3825655831) (lf 8117504253868195217548) (lf 1117024664420122792)))) (node (node (node (node (lf 2483134469) (lf 16846250187) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998019837231116) (lf 3490065) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 1515577) (lf 16040648847)) (node (node (lf 92919001325701) (lf 68727597867093) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628540137479) (lf 3506479) (lf 56628540137479) (lf 56628540137479)) (lf 68723839311931) (lf 7986667543)) (node (node (lf 17043571204107) (lf 140204578791611) (lf 17043571204107) (lf 17043571204107)) (node (lf 90673421238057828838834188) (lf 3342681) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 9371806279240076607646) (lf 8389369933)) (node (node (lf 47830836387863) (lf 141304359002337) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 3309947) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 7315693605))) (node (node (node (lf 7231862348606289805445) (lf 68726792429645) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10551960982613777367054) (lf 3473689) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 66524279021593) (lf 15101206673)) (node (node (lf 1812062219) (lf 2023543) (lf 1812062219) (lf 1812062219)) (node (lf 1333096278779019272) (lf 3178809) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 139100906021037) (lf 6510256153)) (node (node (lf 10671497359) (lf 14020088513050675347516) (lf 10671497359) (lf 10671497359)) (node (lf 846773498580074636) (lf 3539297) (lf 846773498580074636) (lf 846773498580074636)) (lf 141300197695665) (lf 69825498701911)) (node (node (lf 963870386419851398) (lf 141303956119745) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1532085) (lf 1179664) (lf 1532085) (lf 1532085)) (lf 1486246156249423882) (lf 6912794663))) (node (node (node (lf 11208351879) (lf 132507192090799) (lf 11208351879) (lf 11208351879)) (node (lf 24741763391493) (lf 3408159) (lf 24741763391493) (lf 24741763391493)) (lf 136902151184553) (lf 185823505596500)) (node (node (lf 13624500363) (lf 1144050661371723958) (lf 13624500363) (lf 13624500363)) (node (lf 32438747504683) (lf 3506497) (lf 32438747504683) (lf 32438747504683)) (lf 69823350956087) (lf 6376087579)) (node (node (lf 149534722342920) (lf 1153060609204125884) (lf 149534722342920) (lf 149534722342920)) (node (lf 105015240155307) (lf 3244399) (lf 105015240155307) (lf 105015240155307)) (lf 11953940565910847266820) (lf 140202833862815)) (node (node (lf 828746454143238280) (lf 3293443) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622741) (lf 59929625468997) (lf 15503794345))) (node (node (node (lf 40134925950981) (lf 202317723713644) (lf 40134925950981) (lf 40134925950981)) (node (lf 125906229502117) (lf 3506473) (lf 125906229502117) (lf 125906229502117)) (lf 8254873627) (lf 16443482325)) (node (node (lf 42334217674757) (lf 2056315) (lf 42334217674757) (lf 42334217674757)) (node (lf 129204361715851) (lf 3260747) (lf 129204361715851) (lf 129204361715851)) (lf 106115691372719) (lf 1810525)) (node (node (lf 1220629) (lf 141304358953151) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 3228023) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 56630687899719) (lf 123709958095056)) (node (node (lf 120409073901723) (lf 3490055) (lf 120409073901723) (lf 120409073901723)) (lf 7986470967) (lf 990906280989720716) (lf 1117024664285675688))))) (node (node (node (node (node (lf 90119) (lf 7315742763) (lf 90119) (lf 90119)) (node (lf 4093861901) (lf 3490059) (lf 4093861901) (lf 4093861901)) (lf 12819308727) (lf 16040845521)) (node (node (lf 79791760533807327459983364) (lf 24696987756) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1026919682631049348) (lf 3326251) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 16845873339) (lf 1098999269653250196)) (node (node (lf 112711552835723) (lf 69827243499579) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417261) (lf 3490125) (lf 1417261) (lf 1417261)) (lf 140200686117023) (lf 6241869901)) (node (node (lf 5704425477) (lf 140204578824383) (lf 5704425477) (lf 5704425477)) (node (lf 132503030849709) (lf 3408249) (lf 132503030849709) (lf 132503030849709)) (lf 1468229558448218118) (lf 843877))) (node (node (node (lf 78582687194285503361908741) (lf 62129722712141) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 52228882915351) (lf 3277077) (lf 52228882915351) (lf 52228882915351)) (lf 66524279136297) (lf 1071978771065159822)) (node (node (lf 110512261177481) (lf 13724918087123332661300) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338443943) (lf 3277107) (lf 127005338443943) (lf 127005338443943)) (lf 4362575925) (lf 14430036119)) (node (node (lf 25840603750411) (lf 1144052309766652090) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460059301) (lf 3162463) (lf 103915460059301) (lf 103915460059301)) (lf 1441187619047702584) (lf 139103322218709)) (node (node (lf 10256777044238889312262) (lf 141304358904033) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132504104607889) (lf 3441021) (lf 132504104607889) (lf 132504104607889)) (lf 14027399367) (lf 2007269))) (node (node (node (lf 2617368583) (lf 1957999) (lf 2617368583) (lf 2617368583)) (node (lf 105014031999119) (lf 3244315) (lf 105014031999119) (lf 105014031999119)) (lf 136902151184567) (lf 132506252353741)) (node (node (lf 5033517067) (lf 69826975162423) (lf 5033517067) (lf 5033517067)) (node (lf 101716705222823) (lf 3391803) (lf 101716705222823) (lf 101716705222823)) (lf 864795044787683500) (lf 6510157849)) (node (node (lf 96217938911367) (lf 141304224768189) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585067) (lf 3309923) (lf 61027123585067) (lf 61027123585067)) (lf 1153027620231119024) (lf 12913288357932669026390)) (node (node (lf 3825410071) (lf 9482770506746634698944) (lf 3825410071) (lf 3825410071)) (node (lf 3825639461) (lf 1425454) (lf 3825639461) (lf 3825639461)) (lf 13758980235) (lf 1892519))) (node (node (node (lf 7305658333200028598407) (lf 140203907735727) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 55528894341157) (lf 3178789) (lf 55528894341157) (lf 55528894341157)) (lf 9150418326558640242840) (lf 1744981)) (node (node (lf 42332338626571) (lf 66528440393785) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994736874783114616842) (lf 3293509) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 69823216705583) (lf 14967087323)) (node (node (lf 114908697059465) (lf 69827243663423) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015105904807) (lf 3457393) (lf 105015105904807) (lf 105015105904807)) (lf 117111478853765) (lf 14967038111)) (node (node (lf 3959676955) (lf 3416479) (lf 3959676955) (lf 3959676955)) (lf 12148056213) (lf 100344827939107644646129676) (lf 16711983273)))) (node (node (node (node (lf 1138823) (lf 8255266891) (lf 1138823) (lf 1138823)) (node (lf 6241296397) (lf 3244303) (lf 6241296397) (lf 6241296397)) (lf 12819292327) (lf 16040681671)) (node (node (lf 110510650499207) (lf 141303419363505) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628003282983) (lf 3457325) (lf 56628003282983) (lf 56628003282983)) (lf 12550758555) (lf 974935)) (node (node (lf 112711552835717) (lf 140204713140459) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964941) (lf 3227987) (lf 59926403964941) (lf 59926403964941)) (lf 105015642808479) (lf 6510321749)) (node (node (lf 117108257235077) (lf 9445881521099734106302) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783057) (lf 3506553) (lf 106114751783057) (lf 106114751783057)) (lf 13490512007) (lf 1892581))) (node (node (node (lf 13221568645) (lf 59930564993069) (lf 13221568645) (lf 13221568645)) (node (lf 34636696838159) (lf 3211543) (lf 34636696838159) (lf 34636696838159)) (lf 66524816023605) (lf 15101206733)) (node (node (lf 7379454313395251101828) (lf 139104933028021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035927981531652230) (lf 3506485) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8389140541) (lf 8120967255)) (node (node (lf 87420906365067) (lf 68727732084797) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511117) (lf 3342687) (lf 103915728511117) (lf 103915728511117)) (lf 106115691421873) (lf 1135030266232520916)) (node (node (lf 118208171548823) (lf 141304224751841) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497287824) (lf 3359103) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027399305) (lf 16443547813))) (node (node (node (lf 4765048839) (lf 62129856897071) (lf 4765048839) (lf 4765048839)) (node (lf 999886538786652302) (lf 3375389) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115288703145) (lf 123709085524113)) (node (node (lf 11476770955) (lf 13798732086115580952630) (lf 11476770955) (lf 11476770955)) (node (lf 97318121808009) (lf 3244351) (lf 97318121808009) (lf 97318121808009)) (lf 1135012671898681516) (lf 12691900401952093700120)) (node (node (lf 6420178585566483398790) (lf 141304224522429) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 3506533) (lf 61026049777679) (lf 61026049777679)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074901) (lf 1835104) (lf 4094074901) (lf 4094074901)) (lf 15772377291) (lf 16577781959))) (node (node (node (lf 40133315338247) (lf 16040943791) (lf 40133315338247) (lf 40133315338247)) (node (lf 10773348923201055662084) (lf 3326245) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 4094124059) (lf 696341)) (node (node (lf 24740152582149) (lf 16712130805) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218878664843) (lf 3293511) (lf 96218878664843) (lf 96218878664843)) (lf 69823216672799) (lf 14967070923)) (node (node (lf 114910844559497) (lf 14093884496544902529118) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403384971407) (lf 3178869) (lf 131403384971407) (lf 131403384971407)) (lf 125907840311429) (lf 1843297)) (node (node (lf 6107389979) (lf 3490053) (lf 6107389979) (lf 6107389979)) (lf 1499191) (lf 121509793849485) (lf 16174882985)))) (node (node (node (node (lf 2483101701) (lf 16846282987) (lf 2483101701) (lf 2483101701)) (node (lf 1279072873453092876) (lf 3408145) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 16577388711) (lf 16040681615)) (node (node (lf 84122371432581) (lf 1153054011731607728) (lf 84122371432581) (lf 84122371432581)) (node (lf 30239724199943) (lf 3408175) (lf 30239724199943) (lf 30239724199943)) (lf 1548349) (lf 7986733143)) (node (node (lf 918828891447050372) (lf 139105067163835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11068532865973856059428) (lf 3178841) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 7084410014100092207262) (lf 68725718556749)) (node (node (lf 1237015) (lf 9408965512754617893054) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 3219847) (lf 97318390276241) (lf 97318390276241)) (lf 1035945575462789254) (lf 1876069))) (node (node (node (lf 11074183301) (lf 68727060930637) (lf 11074183301) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 3375385) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35737953443865) (lf 16174948553)) (node (node (lf 1006739467) (lf 1135043461982748852) (lf 1006739467) (lf 1006739467)) (node (lf 31338833158153) (lf 3473719) (lf 31338833158153) (lf 31338833158153)) (lf 8389107757) (lf 8120885273)) (node (node (lf 96216999387271) (lf 68727329235005) (lf 96216999387271) (lf 96216999387271)) (node (lf 792728653582860428) (lf 3473761) (lf 792728653582860428) (lf 792728653582860428)) (lf 106115557171377) (lf 1826911)) (node (node (lf 118208171532423) (lf 141304224555201) (lf 118208171532423) (lf 118208171532423)) (node (lf 483383) (lf 3473791) (lf 483383) (lf 483383)) (lf 50032947060747) (lf 7449927751))) (node (node (node (lf 11208302727) (lf 13503584176538450182190) (lf 11208302727) (lf 11208302727)) (node (lf 8191210140077751713934) (lf 3490077) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614280873) (lf 712789)) (node (node (lf 13624270987) (lf 136905775440055) (lf 13624270987) (lf 13624270987)) (node (lf 11879653513) (lf 3408193) (lf 11879653513) (lf 11879653513)) (lf 69823350956091) (lf 6241869851)) (node (node (lf 1224988445433233416) (lf 9445872513900345000124) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328842320922066958) (lf 3391851) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 55530505150469) (lf 123710025162911)) (node (node (lf 828746454143238280) (lf 3252619) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568025198314593222676) (lf 2080894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 51132458688581) (lf 16175128745))) (node (node (node (lf 22541129293829) (lf 17114718383) (lf 22541129293829) (lf 22541129293829)) (node (lf 95119098552453) (lf 3408169) (lf 95119098552453) (lf 95119098552453)) (lf 8254906427) (lf 5704818709)) (node (node (lf 42334217707533) (lf 16712114361) (lf 42334217707533) (lf 42334217707533)) (node (lf 129204227498123) (lf 3539273) (lf 129204227498123) (lf 129204227498123)) (lf 106115691405487) (lf 14698504347)) (node (node (lf 936845489248256140) (lf 14093884494345342271550) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715651750) (lf 3342709) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276696404100) (lf 141302345490653)) (node (node (lf 10404369013426501148682) (lf 3383707) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7986421815) (lf 936861435992506508) (lf 1080990369708572840)))) (node (node (node (node (lf 4630618117) (lf 16846250155) (lf 4630618117) (lf 4630618117)) (node (lf 1279072875734794252) (lf 3522833) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 35737953558569) (lf 16040845455)) (node (node (lf 110511187370117) (lf 68727597867061) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144912192706764806) (lf 3522863) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 4094124077) (lf 14967038151)) (node (node (lf 25839664226315) (lf 140204578660539) (lf 25839664226315) (lf 25839664226315)) (node (lf 11068532865973856010252) (lf 3359067) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1581121) (lf 123709890977997)) (node (node (lf 30238247673863) (lf 141304359002305) (lf 30238247673863) (lf 30238247673863)) (node (lf 132503030833297) (lf 3342715) (lf 132503030833297) (lf 132503030833297)) (lf 4899512329) (lf 7852564549))) (node (node (node (lf 1105927) (lf 68726792429613) (lf 1105927) (lf 1105927)) (node (lf 87421577519247) (lf 3490073) (lf 87421577519247) (lf 87421577519247)) (lf 94300641436780481776877592) (lf 16174948497)) (node (node (lf 2885804043) (lf 69827109511271) (lf 2885804043) (lf 2885804043)) (node (lf 1333096278779002888) (lf 3211577) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 106115557138605) (lf 8120868937)) (node (node (lf 11745239183) (lf 14020088513050675216444) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 3162467) (lf 1433647) (lf 1433647)) (lf 869299194305118384) (lf 53332690001951)) (node (node (lf 1253401) (lf 141303419248833) (lf 1253401) (lf 1253401)) (node (lf 1532087) (lf 1245208) (lf 1532087) (lf 1532087)) (lf 12175328519691929477130) (lf 13208400242012120989734))) (node (node (node (lf 13355835527) (lf 140203907735783) (lf 13355835527) (lf 13355835527)) (node (lf 55528357437477) (lf 3440927) (lf 55528357437477) (lf 55528357437477)) (lf 136902151184537) (lf 1761493)) (node (node (lf 7453250302387237781643) (lf 1117028512710705334) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841543503883) (lf 3522881) (lf 25841543503883) (lf 25841543503883)) (lf 35738356146207) (lf 8255135819)) (node (node (lf 149534722326536) (lf 2089087) (lf 149534722326536) (lf 149534722326536)) (node (lf 97318524510351) (lf 3285391) (lf 97318524510351) (lf 97318524510351)) (lf 11953940565911115702276) (lf 17114587355)) (node (node (lf 101165338640520) (lf 3318163) (lf 101165338640520) (lf 101165338640520)) (lf 16443187381) (lf 12249124504285601153092) (lf 16712081637))) (node (node (node (lf 22541666230281) (lf 202317723713644) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692565637) (lf 3522857) (lf 125905692565637) (lf 125905692565637)) (lf 94905178124558541550600218) (lf 14832803989)) (node (node (lf 5167751181) (lf 69827377979499) (lf 5167751181) (lf 5167751181)) (node (lf 1053944579064430763) (lf 3293515) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691372703) (lf 53332555817037)) (node (node (lf 1677893637) (lf 141304358887647) (lf 1677893637) (lf 1677893637)) (node (lf 8781505959233624260750) (lf 3252619) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 47833655336967) (lf 140752589668572)) (node (node (lf 119857371897994) (lf 3178761) (lf 119857371897994) (lf 119857371897994)) (lf 3691307031) (lf 14966989003) (lf 1925227))))) (node (node (node (node (node (lf 141837671120900) (lf 8255299691) (lf 141837671120900) (lf 141837671120900)) (node (lf 6241345549) (lf 3244301) (lf 6241345549) (lf 6241345549)) (lf 12416639143) (lf 14966988943)) (node (node (lf 79791760605869319544422404) (lf 17248952559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 3375405) (lf 1368103) (lf 1368103)) (lf 12819325099) (lf 1761367)) (node (node (lf 95117487743109) (lf 13946306041455445885018) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 3539277) (lf 24741897609229) (lf 24741897609229)) (lf 105015911243935) (lf 8389369947)) (node (node (lf 5704687637) (lf 140204578693311) (lf 5704687637) (lf 5704687637)) (node (lf 106114751783081) (lf 3424633) (lf 106114751783081) (lf 106114751783081)) (lf 1468229559387742214) (lf 876645))) (node (node (node (lf 9463472261) (lf 62129722712109) (lf 9463472261) (lf 9463472261)) (node (lf 34636696870927) (lf 3293461) (lf 34636696870927) (lf 34636696870927)) (lf 66524279136281) (lf 1071978771065127054)) (node (node (lf 110512261243017) (lf 13724936101521842143284) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360903) (lf 3309875) (lf 100617059360903) (lf 100617059360903)) (lf 68723839311925) (lf 16577650839)) (node (node (lf 25840603750407) (lf 2072701) (lf 25840603750407) (lf 25840603750407)) (node (lf 95119232770189) (lf 3244383) (lf 95119232770189) (lf 95119232770189)) (lf 175926223028284) (lf 139103322218701)) (node (node (lf 10256777044239291965446) (lf 141304358904001) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7084346957107568115856) (lf 3473789) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13490512009) (lf 1876165))) (node (node (node (lf 4764852231) (lf 69826572574827) (lf 4764852231) (lf 4764852231)) (node (lf 122606218043535) (lf 3277083) (lf 122606218043535) (lf 122606218043535)) (lf 101717107875993) (lf 123709085556881)) (node (node (lf 80396297311661228071944203) (lf 69826975031351) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11879653543) (lf 3506491) (lf 11879653543) (lf 11879653543)) (lf 1135012671898730676) (lf 8120967193)) (node (node (lf 10671480967) (lf 139105067245789) (lf 10671480967) (lf 10671480967)) (node (lf 61026049810447) (lf 3342691) (lf 61026049810447) (lf 61026049810447)) (lf 1153027620096901296) (lf 12913153249393756520478)) (node (node (lf 1677893641) (lf 9482770504547611443392) (lf 1677893641) (lf 1677893641)) (node (lf 3825639445) (lf 1572928) (lf 3825639445) (lf 3825639445)) (lf 129207314784459) (lf 16577847527))) (node (node (node (lf 1122313) (lf 16175194287) (lf 1122313) (lf 1122313)) (node (lf 55528357404677) (lf 3227941) (lf 55528357404677) (lf 55528357404677)) (lf 1531963) (lf 761941)) (node (node (lf 3020005387) (lf 8121147449) (lf 3020005387) (lf 3020005387)) (node (lf 10994736881380184383498) (lf 3342661) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 69823216705567) (lf 14832853195)) (node (node (lf 114910844559503) (lf 69827243532351) (lf 114910844559503) (lf 114910844559503)) (node (lf 96218744414351) (lf 3482023) (lf 96218744414351) (lf 96218744414351)) (lf 125907571875973) (lf 140202699579551)) (node (node (lf 6107160603) (lf 3424517) (lf 6107160603) (lf 6107160603)) (lf 16443154597) (lf 12249124504285601103884) (lf 15369576617)))) (node (node (node (node (lf 9262121092) (lf 8255266859) (lf 9262121092) (lf 9262121092)) (node (lf 6241624085) (lf 3293455) (lf 6241624085) (lf 6241624085)) (lf 12819292311) (lf 13624729743)) (node (node (lf 92919001325703) (lf 17248952529) (lf 92919001325703) (lf 92919001325703)) (node (lf 30239321546759) (lf 3506477) (lf 30239321546759) (lf 30239321546759)) (lf 16845856939) (lf 712727)) (node (node (lf 774698310208405636) (lf 140204713140443) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477723173) (lf 3277139) (lf 59927477723173) (lf 59927477723173)) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 117110136316053) (lf 9445881521099733975230) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 3539321) (lf 132504104607919) (lf 132504104607919)) (lf 15503909063) (lf 1925349))) (node (node (node (lf 10000375941) (lf 68727060930661) (lf 10000375941) (lf 10000375941)) (node (lf 52228882882575) (lf 3277079) (lf 52228882882575) (lf 52228882882575)) (lf 31339638497305) (lf 16174948557)) (node (node (lf 7379454317793767399558) (lf 139104664461525) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1384489) (lf 3522869) (lf 1384489) (lf 1384489)) (lf 4094074925) (lf 6510272537)) (node (node (lf 96216999387275) (lf 68727732019261) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915460010125) (lf 3375457) (lf 103915460010125) (lf 103915460010125)) (lf 141300197744829) (lf 1135030266232520908)) (node (node (lf 100615582834823) (lf 141304224751809) (lf 100615582834823) (lf 100615582834823)) (node (lf 8855301943827363070096) (lf 3383707) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 936859236700815496) (lf 15369543845))) (node (node (node (lf 79187223900077411688054791) (lf 69826572574767) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 999903581552459926) (lf 3391773) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115288703129) (lf 132505178546321)) (node (node (lf 13624254603) (lf 140204444672231) (lf 13624254603) (lf 13624254603)) (node (lf 12416524453) (lf 3326271) (lf 12416524453) (lf 12416524453)) (lf 1564735) (lf 1794139)) (node (node (lf 1187857) (lf 139104664395965) (lf 1187857) (lf 1187857)) (node (lf 61027123585039) (lf 3539301) (lf 61027123585039) (lf 61027123585039)) (lf 42336097181701) (lf 123710025195679)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 1966192) (lf 3557072917) (lf 3557072917)) (lf 14698504331) (lf 15503777959))) (node (node (node (lf 22541666164743) (lf 17114718439) (lf 22541666164743) (lf 22541666164743)) (node (lf 10773348927599102173188) (lf 3211559) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254890043) (lf 6241820741)) (node (node (lf 42332338626565) (lf 136905775554745) (lf 42332338626565) (lf 42332338626565)) (node (lf 129204361732267) (lf 3342663) (lf 129204361732267) (lf 129204361732267)) (lf 69823216607263) (lf 16846151899)) (node (node (lf 792713258540826760) (lf 14093884496544902529086) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015105872015) (lf 3228021) (lf 105015105872015) (lf 105015105872015)) (lf 125908377182341) (lf 6510338141)) (node (node (lf 32437673615371) (lf 3514795) (lf 32437673615371) (lf 32437673615371)) (lf 4228325431) (lf 121509793800333) (lf 16711753897)))) (node (node (node (node (lf 4630585349) (lf 16040943819) (lf 4630585349) (lf 4630585349)) (node (lf 1279072875734843412) (lf 3440913) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 16577388695) (lf 16040845511)) (node (node (lf 92918464454789) (lf 2007157) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628540203047) (lf 3440943) (lf 56628540203047) (lf 56628540203047)) (lf 35738222026797) (lf 6376054807)) (node (node (lf 918828891648401540) (lf 139105067032763) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068532857727317475340) (lf 3211609) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 9371810785588751548590) (lf 6241820749)) (node (node (lf 17044108140551) (lf 141304359002361) (lf 17044108140551) (lf 17044108140551)) (node (lf 132503030833321) (lf 3244411) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 7852630117))) (node (node (node (lf 13221666949) (lf 68727060930605) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 3408153) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66524816023593) (lf 14027399313)) (node (node (lf 1812045835) (lf 1117027413064843444) (lf 1812045835) (lf 1812045835)) (node (lf 1333096278779019300) (lf 3506487) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 106115557187757) (lf 6510256201)) (node (node (lf 9731956871) (lf 68726792364093) (lf 9731956871) (lf 9731956871)) (node (lf 846773498580123788) (lf 3490145) (lf 846773498580123788) (lf 846773498580123788)) (lf 141300197728441) (lf 69825498701915)) (node (node (lf 118209782210711) (lf 141303956250849) (lf 118209782210711) (lf 118209782210711)) (node (lf 168229171806260) (lf 3506559) (lf 168229171806260) (lf 168229171806260)) (lf 58829040082955) (lf 7449927719))) (node (node (node (lf 13355786375) (lf 140203907735787) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 3522845) (lf 1351717) (lf 1351717)) (lf 136901614280857) (lf 745557)) (node (node (lf 11476885643) (lf 140204310323415) (lf 11476885643) (lf 11476885643)) (node (lf 6789194545579406164104) (lf 3440961) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356211759) (lf 6376087627)) (node (node (lf 1224988445433233416) (lf 1153060609606779068) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594852366) (lf 3178861) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 11953940565911115726917) (lf 17114603743)) (node (node (lf 84122707067016) (lf 3260675) (lf 84122707067016) (lf 84122707067016)) (lf 12685090997) (lf 59928551710789) (lf 16711999689))) (node (node (node (lf 40133315338245) (lf 9372026984762366017710) (lf 40133315338245) (lf 40133315338245)) (node (lf 125905692598437) (lf 3424553) (lf 125905692598437) (lf 125905692598437)) (lf 3959775259) (lf 7852433429)) (node (node (lf 3020005381) (lf 17249018041) (lf 3020005381) (lf 3020005381)) (node (lf 102816082649227) (lf 3162443) (lf 102816082649227) (lf 102816082649227)) (lf 106115691405471) (lf 16846119067)) (node (node (lf 936845489248256136) (lf 115457101795695841518534718) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781442908838841073806) (lf 3162487) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1026937276964839556) (lf 141302345474257)) (node (node (lf 102815008776331) (lf 3424519) (lf 102815008776331) (lf 102815008776331)) (lf 4228309031) (lf 990906280989769868) (lf 1117019166727536808)))) (node (node (node (node (lf 2483200005) (lf 15772246187) (lf 2483200005) (lf 2483200005)) (node (lf 1302559) (lf 3178773) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 1071978771065159878)) (node (node (lf 110512261111941) (lf 68727329300565) (lf 110512261111941) (lf 110512261111941)) (node (lf 10847144912193109417990) (lf 3162419) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 68723570860077) (lf 16577716439)) (node (node (lf 17043571204103) (lf 1144052860663447770) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318390292645) (lf 3391835) (lf 97318390292645) (lf 97318390292645)) (lf 35738356260921) (lf 139103322218715)) (node (node (lf 30238650327047) (lf 141304358969585) (lf 30238650327047) (lf 30238650327047)) (node (lf 106114751733905) (lf 3375485) (lf 106114751733905) (lf 106114751733905)) (lf 1477220814650114056) (lf 7852564517))) (node (node (node (lf 1006706695) (lf 59930162339885) (lf 1006706695) (lf 1006706695)) (node (lf 105014032031895) (lf 3522841) (lf 105014032031895) (lf 105014032031895)) (lf 94300641405253634983526424) (lf 123709085556937)) (node (node (lf 5033287691) (lf 69827109511255) (lf 5033287691) (lf 5033287691)) (node (lf 101716168335525) (lf 3277113) (lf 101716168335525) (lf 101716168335525)) (lf 139101174472885) (lf 5704851481)) (node (node (lf 96217938911371) (lf 14020088513050138345532) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 3195235) (lf 25841409253391) (lf 25841409253391)) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 13745439023113) (lf 9482770506747171700960) (lf 13745439023113) (lf 13745439023113)) (node (lf 12483739828) (lf 1294366) (lf 12483739828) (lf 12483739828)) (lf 1486246157188947978) (lf 1958119))) (node (node (node (lf 11208417415) (lf 16175194343) (lf 11208417415) (lf 11208417415)) (node (lf 29139809902597) (lf 3473695) (lf 29139809902597) (lf 29139809902597)) (lf 136901614182553) (lf 1794261)) (node (node (lf 1155085) (lf 1144050110474928310) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 3547567) (lf 58827026571307) (lf 58827026571307)) (lf 69823350956079) (lf 6107521051)) (node (node (lf 97316511015053) (lf 69827243728991) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 3375473) (lf 131403519221927) (lf 131403519221927)) (lf 117111747322053) (lf 14967070879)) (node (node (lf 101165338624136) (lf 3326211) (lf 101165338624136) (lf 101165338624136)) (lf 12685058213) (lf 12249052438445024641036) (lf 16175112393))) (node (node (node (lf 40133852274697) (lf 202317723713644) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682631073957) (lf 3244331) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12819341499) (lf 16443416773)) (node (node (lf 81000834017446539126980612) (lf 69827377979483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053937981860438154) (lf 3342667) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 140200686117047) (lf 68725987057755)) (node (node (lf 3556974613) (lf 141304358887615) (lf 3556974613) (lf 3556974613)) (node (lf 97318524526761) (lf 3277175) (lf 97318524526761) (lf 97318524526761)) (lf 56629748359175) (lf 1153045214564942032)) (node (node (lf 119859250946186) (lf 3211529) (lf 119859250946186) (lf 119859250946186)) (lf 7986405415) (lf 16040730827) (lf 7449976939))))))
set_option maxRecDepth 524288 in
private def p700171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65420b840f131e2f546abc73f09c22fbe5f787709aab076465883b9082e32226a6c43717a210745de83c7083605ec6a686630e5a076435381b311f222b41df84671aa70edc6a8ca9f139a287c6a7c66d0311353632e867b1962076420b88f89a9722b4261895298f3130c1414c3797762f1c0bd8c3718f22f426a0cc8f110130de5de8bbb083605ec6a08c369a7721142678990899b34ec0448178899313341dd84c8986f2f1c5e0841d02f6106c5de8bbb19ce0f1c5e680190cda07640ef8189035206ac04a80a3143e288c0078bc9139a275405986ab153e2c2450383b70cb6119c36783bf0cc619ec47c87c111be352c3948bcb01fa2f0c26183eb0f521fd43c9839d121a0bd461b4d4b803205ec39785d301fe0c1426483eb0f520a026a4c2ef1789351e5c98b3c97df2fbc11b4c85811232126a2cce7177904ce099800e998b022c6624d438fca1e4a63cc41b087210dc63c8bbc9a8302840ef4d3f931e26443e38be49a7b2d844424a9395262ebc5af4d3b82ea05e40968c849a730e341d28bc5179e34de427887c9a6b047c6714d3397ce32063e88c809a63121423f898c9a5f056c1ab8cc7142528f659c8a3c9a5b2cac5244c35986a2f3a325c64b1791327e4688d2d193e31ee1eb847f18f5327e3a9898f090a327a696cc8907c623e2695cad31a532ebc52c4d2797820a845e24d2585160d42691c8f912922632690c9d3000d347e0ad8d1d9946148268dc9eb1432056a68cc4f909fe0efa68bcbc104e60cea68ac8671129344e400890a90bf216442f87929a232f3c5e48c19912a216442f8c18949727845254d0f96fa2c32686c2ef1a171f843ea87929a1317042fb4d058d8a1b1c665cd051791217642e8cca9a0f2f0c5e08275067534163f48bd097232e4c5c84cad8ee232b42944d0396722b6a327c64f179134066068bc099ff2a7c1db4cfd944a33ee600800694c327bc53048638ec6218c30f4c158fbe305267cc65b143e2e4c5844cf783ae10240ef4cf597262a7a430c86110b61e4a520cb93148133ce0538bc099e31fa45e44cef9946149a676c52b19d732944424ce9966e27bc56d852a99cf06b40ec4ce58a4e338e651815a99c32b742924cdf8cee24f266ecb3519b72d9c50c4cd98a56328e6518a1899af149c56ec9f115b929e65b38a7899ab32245e84cd3939a2c2432d4cd19072333e4408ccd991e1dc2641c85d1905332e42b8792999327bc59b8770998f2ebc5494cc5812e003a661cadd0ee227c459d4cc1948a2df45514cbf974227945988770997b1dc465dcc8f110932e65b38b64996f218c5e74cb5843e32c2659c3d3128532c60ec81df00a606ea4cfc99f17a132be59b89ef15b6149a656cadb19572ce459b4ca997ae329e2938ca596ca328e5b38ad894732e2451c4ca195aa149a64fc753131e264c40a8922993b2dac15d8a7d93e229f264dcbaf175932664f58b651109325e36181df01462f2264acb6119272e8c5d04c9181322f22647cb6516ce2cd2646c98f17a92fe65fc8ba099171cd409d8250991323e433d87a51171321e0d5844303b1321604a800e9907215c640c7dd0f2531fe4b889730f66232a63ecba117462b5263dc405077d31e60ef8c7781422f0263ac93d127e1e5c4524c73906a2212638c97312e2212c4654c6f94822e4c50f4c6d899e13845df813904a531ae47c87bf0f4a1e4a634c4ad0a4d11861dd83bd08c1319e2a1854709ee13f422883be98cb1e043aa8c5d0f05318e0838109178620e45e54c618eae21d409e863b0c4d317e1988bc298ab211409e83789893234c46888cf077e198c62a87928a1f22ac45688a90cc60efc438875311a2143c4c945098a123122628c90f18a13176392871f0cc5316e3a988d1131d31663ab8c5790ea264262ac3e10f4e1a12629c4a9187a09c454f8b9314c931463a68990837f06540bd81bf189f07545de4c4d90d624344c647d78fae1f645e480811781312e4c589931222312628783be988f22a44ad4c4582fa06046014c438a9e152c601c0071806196a620c7c30b2930fe46886a8987b129424c83b6987704d4097800e845f0edc5508aa313a227545378a7f18760d4c1ab829d045e1ee44ba4c3b85ce1e24407829d12e608bc1ac4c3580fa01fc61a4c398fda2f2261bc333066e254c1f38107050530d65e48c338fda2f02618c7bf0bee17ec40b87a70f2530a66148bc0985f0e8c3ea889510ae1f843c94c2d895214aa615c7e30fae1e4a438c86b10e21e4a614c7eb17a1309e18c8c2594a62a365b38a8c984700ec00745038a062f12610c5e71662307e5d18b00983b04f40b94c1b94aa2ce45d44c198fbe1e4a60bc895179d30563e9879298272d143c54c1197262db2607c863112930363f78bc898171c743314c0982460562603c7970f3e0c72602c00713ba276a5f5cbeb000e300e5878c0196ba275a5ffc8bb17fb262c5ea4bfb888211341df4bf997462cc25fbc85b17892fd65988bf39746293a5f8c8950fc21f5442c879297df29645d78b2e97db171c2fb4beb8e021c3432d46718ce2229a5f4c10105da0cd25f3c5c30bed07ce269873903e608dc11c804303492f9620b81ad11b92f8e34183e9116d0a965e082a517892f8631585630c3e2f7e2e2800e97bb2f045e1827706752f6e2fd86010bf12f6630f862701aa17425ebc8391109) (q (ReplayFast.packedGroup 6 0x32122e3cbcf0b8e2eea63ccd651789171e5de817b01be03f45e1841b03be0e7404a80a1190a2f0421b8bd119021f7417a833518f20cda0eac1db179a2f1c5e985c703a9337e5f38792992f2f9c6154b37827605c22e3c5c717752bc63b886890e7227563368cf891a304e40b745c78032083410580df179a234429389d5177e0f1c5788835106e208c4178bcb178618c45de83ef078e106c0bd84cd0bee17ec1c187a7178a13441db8a9f154a339c4e689d9143e2d0c0c4878b0cca1ec433185c70f252bc64428b6116ca27944f58ba1166a250c49f87710cee1a2436c8cf883ab2f4c5dd8bc7179e082c106801911a2149c4ea81d5177d27561e38d510fdd07565de817b01be07545e580fd13aa2f0a0eac4cf0836192426683a30722222c5e08bc50bee10dc26f8bd117aa32042e5881b190a26440ea824702e127565de839d0c7a13324c7cb8915e123465de83c7083605ec56a8adb13ca27bc5d08b370ee21a243368189143e289c4e689dd16122dcc32d86d9192e31d23f4c7ed0fd22f0421b8bd08fdf0fbc26983b683b707240ed42a186fe0dec1bc82a105d60efa3f5c84511011cce0038d5f15c1076e5e68bc70e66106c0bd8bbd19be27540ed8d6f17a1076e3f58bcf0032037c07880f304162f0c5e587290e42198c5de86fb078e106c0bd87d90fde1f945e4879311a2149c6ac8bbf035a076c047809b05a20b544c7800e91a32b6456d89eb13de2d9459b88830ee221146b487350e6e2f54468890d131535c64688bd493ab006410589d5179a2ef420d817b1adf1b0c5e480a703bd35963ea87e10f260e5c42d82ef06ea0b0c19a49d5979a2f4c15786fb078e27541f78c6915aa2b6c4f289ef17422cdc3b8866d0312287c51489cd13c22dd43448b0918ea1b6432d49d5878e275421f4cf5887e2aee1db8cf515751fae3f58bd10fda1b0c5e44cdf8e662f345e382010032037c079820b01c2337c5e587290e4231c43314d618f0a2152658c02b050531c65e0843717a22ef4343841d029e0f1c20d817b0cda06246588a1f14422efc4e689d1035a272c54f8b0916ee2c5c0ed8007076e196c366803d0b2e02b401687651ac22f3c4828d6517a9241626a8737120a149c6388c9b15a535964688c3f11f2163c45487f49ac3353c6404d3b82b633f666e877099bf337c5e54cf199fa062266fcbcd17a62f0421b8bd1083a1bec1e3841b0cda062450f8a21144e27344e889dd153e2c2458b8b73076e119c66f8cf1179e1dc439a86890d9a196c2cb86cf12061cdc3968c7517aa19ec5d088f90f8227943fa8ad516c21e3c2938883124634ea678c3c708362f346b0872d0d9e35a46784d618cf219ec47c87dd0f821e4c6a7c62f0b8617d26a6cd291425337e24d8b31166e27944f78ba115b6149c23a8cdf18e91cce0e48732986f0efc286837297df1e2c2ae8b3d17262b8252cc3b713c22aa24c7c2f506691cce5e38c3717762ef44c78bc101422efc20d80df0e66296436786e50dd21c845e580fd17860e545f784cf09c213745ea8bc5132221c413b82d706d20cd25f7cbbf078e2f3400c8bef08423582606c2370472010c00389cb139e27344e88a1f145a062432a81a497df30345e04a598e662eec5de898f178202845df841b179a08040bd80df1a9e2f0c1ca8a590e52198c5f78bd11aca13746a68bc49acb10846b24d4d8d86076c5e486a50c8616bc0b9856318752fbe37d8d4d1ab2076c0ca8bee94b32f045e68bbf177a028437d83c70836080400c817b17961cac074865d0cca06240ed8a1f144227344e889cb14562a7c5848abd000e00f40dd83ed087e0edc0f98a5913ea2cbc3b887391589353e5de80a104160f1c20d8201003205ec07e80e717961ca43318d4f17a210846b6c66d1961353e6a68d5903b6149c0ca8adb14c208da62bc6a103b5281e42288828e672eec4c78bc104162f3400c8bd318ae1cbc399872d0d9e281c2108c0d97a20f1c6b48c0c940f2f341e38019140e10fc562c66d0d5a33e2503c01913ab2af44e88a211a9d1cce2e98bbb17822f0c1ca8bbd01422efc1e3841b040200640bd80df0cba19940c481db143e28845118195139a27444ea8a9f16122af450380ff016a02e439983ed0376016431881728e670edc21f84d30466296c4f28ac508fa240c356865a8e5f1ccc32f872e98af2f4c5df820b0df60f1c5e68201003203f40738bcb1ada1cb436786e50dd235bc5e788371ae232c433b894317422e8c56a8c569ae30f1c26c83f30a4e2b4c56a89f513ca29645d0823712861cf433b8cf89adf0e8c3248bf09adb2ef40508bbf078e106c100801902f61974332818903b6287c4e689cb000e00f40dd83ed1961320e64188949ad7119c1df4d698cda359e3558cf999f206226b2c3c71ac1358e1ce8c0e9ac3082c2938ad313ea296410080190cda06246588a1f000a02d44e68a2b0d21357e5c989ca9abb29644fa8d5b965e1dc26acc4cf09c213745ea8bc511a2313447c8c6b128e26326a6c7350e7e2f5446888f9128e262c4348c6a9963062450f89cd139628ac54f8b09000e0edc26981f314b227d46a641f389a632c40f9865a9a9b2b4c2934691846608e434881a499631cf40d08236931f2ef437d841b179a080400c817b1a9a198437286e9131d315e29384cf09c213745ea8c571789263e5df81d91962) (ReplayFast.packedGroup 6 0x17fa055c0ab18710b4626784e109be2efc5e2814110ce3592055cda9137a2f1c7008bbb01e6174c6e081bd0c7226c45e984ad134a2f544db8bd10cba019c2cb80ab1b722f14701852509c22efc0a582d09c07019c7008bbb01e606f42cb85d3015618e432e8ad913d628640aa811905a1380631c83971bff33146fec1011bf704c40ba4df996062d9c5d34df791fa23fc6ba4cc1876e33040fa4df585de0dda68accdf1a2937ce31c8bf09be313742934d159ada345266fc44119bd37be27e8d6c8157009c05581109bdb20ec6f5c54d0bcd37a621c8daa815700340554de78cb62c3c5ae819713ae001a6f2c1e703c6310a6f1c9e51742250a6f0c24704920dea6efcddd0886113c6b68d190a8537762a38545097a34624aac95517a5376e4e68c3c9bb312542934dd7895a375621b852a9ba717ec5e54dd186f62f124e5c9cb000d373e01483e10321353608285c51a993736005800d0159372e03384cf1b5514365e285070a1937262a18bc69b8f112c22b83be9b8b328c0aa4dc382ae28764f88a1c96030ddc31182ef0ba1027e04f8093001d1fb61bb8bc48fab279458042d197e20e5c3f082d10faa1fb44438793066a207c311805718812fc61cb8bf09b8326f44db8bc708722f426dfc6210c4e205c2e84db7943213746db437d86fa2f124e9cb7d13a536f644c89429a9b19142fb4b4393b22d0a058cd4d047102be0588009015d36ee32d8a2d172a2c2a4edc78b13b6001a2ebc7350ef517562eb85d49b7326f44d28bc717aa10e426f8daa9b6f27ac56c85289b6b0f9c1414db3876e069c5508b95145936c64b9897511fa23fc6d7c8bf117a35d26d6c2eb06e536ae681815c9b5318e43c14da789ba08e20efc385179d07660ec81df00a63696013800e9b47106c21b843917822ef40ef8da1811e026c0074d9f83b22ef26cec7590ef535d632d878b1aea2c3a2eac5490baa1a1444b89429b371d6c4c84d9993222f526cbc4ad0a55340e50d8d030a51365619d8bc29b272104258831c9b230a2427583589b1f0b6c27283569b130b741ab4d6d896e12f41df4b019602179a6b4c6610cba12fc3984d339a2a12fc25c83bf17f6337a68ac5470a8613dc5fd4b4396861e2a684c4fd088a15125a0cb410f15339e22783be99bf13f42a24c97897213dc2a04c718faa1f8466f4c3782ea05e40968cc496ef1ca43908662964b1cfc27082389613024404e800e8033072400c4af193ba289a554c83711092a7e2c3800715d22e544e74a2b82f6288e0ef8bbc944318ac68449e18c56325a00cc0191ad9076e040815a814318bc68a40199b122f3405081db039200624e6caa90cb6278458941f3954a0eda053c0070256273c5ca8a0a80332f2c5e383c700322ef40538bbf03e62f04047809b001e02cc106820b15e20fbc673490582b61fbe6a6823283e7019c0f9469196fa288a0f9c41d078e080400c866d0312287c4e689cb14562a7c58487ef076e1a44003811f0bfa07ca348c005016a1a442fecd4d02b5029e5e3801901be17f4078820b17862ef4047809b001e02cc0538bc9055e019c1e3866d0d86062450f8a21139a27444e58abd000e10fc1f78ce50b8a05040908bc506fe0bb419b833501ba120c61b45ff8c5e2f7a2fecbc7029e0f1c100801901be2f0421b841d01e22f0c106820b01c234cc5e785ff075a053c3368189143e27344e58007007a19b40c48a1f139a2a7c1db846716ee052c5ef862b179202b43558d69001600b4367890503fe17e45ea85fd0a2609422ffc3c70cda062450f89cd1396001c01e8bc1083a2a7c1db8a2713ba2dcc51089d1162e2c946998bcf086e2f4410f8067029e05ec2ff815b19ca285450c84d508ea27944f58ba1166a31d43b88bd30d1231c43a486cd0d9e165c33180ad005a35622ffc66d0312287c4e68a9f076e119c01e8b7717a2053c0908bc517be18ac5e480ad0d5635a4016802b0d9e24142fc833b17aa17fc2fe85c30a26264c4c88c491292248a5efc5fb0bee00b45ef4d33978210dc5e8862f1a6536364c78a169907320c5ea4d8b87c61a126c4c0f30141361e4c98bd49b0b1a143314d838b920eda6c0c7391ad135fe5e787e9179130761c48c1c9afb22b413984c307d535ee0fb8492826704b40994d7990da2f12531c9f114c5277e00389e113bd21be4378bd4986f0b041398c368a1b14341df4d77876e1e2c5528d7596ba2d0a6b9c13b0ebe1892608cc11153d2bce4f58af2814307240504d6585da0de26a3c8a50f16351c5b64c018a261da412945c9800e300455245c786f22f120eac417037102860ed8bc703aa171c5dd8bcd0b922f0420d8bbd014235926b7c0a1071223424c6c98d17a92d163188b3693b7276c5958b448b9310745dd83c70b922efc6b68bbd177632140598ce69adb2ef420d8d6582f6077a673c2010032082c6b645c981be05ec20d8bbd086e2f446b28bcb03be05ec20d843717a22ef467382af10f2028c64286310bee17ec2e487a70cc61fd445587c111f135960bd841b177a339c1e381df0ba62ef400c817b012a028c5e485731ab2198c3678d689ab322ac34245738f4e15ca6a8cbe71795171e5e781d51776076c5e380df0b8e2f2c3248d5117820e8c618889495e332bc5784d51978e10dc5e880df0c9217dc5de841b1aa134c66988bd49aa305ec64081df0b96))) (q (q (ReplayFast.packedGroup 6 0xf3c0c44d23897212fc1df88d31a452c3e3938782949f1bbc4924a1b88a211141df49ef913622646d7477f936231743bf49e58236384a4ebc07d01e212d40a989d713bb286c15d89ef14f5276610b81cd149e2e8c51b49d780fa054c50a89e5149e086410e81e703ca06040bf865b161e2c444ec89dd13ae2a9c003828f076d385624a84b51b29384e07081e302a6031c5098baf1401384619a85390671383e146828b13b538362e28620953b21f45d08b6b1b2227c64f88a9c8fb71f9c3ed4e078b861882702c5890c4138060bd81d783ae2ef26ffc8831bfb05646fdcb691beb2ce450d4def8432085c07580e102fe360a6f3cdc111d610cc36089cc974321f45b089e51742377649f8943120223fc6e0c89b113a27326d2c0c91b49302e3918c0a9b7b1e3c3c887f29b5b18fc3c0424b9b16017c1254da982f204240998176939b27341db4d8b8496094435081b89a9b1c3c3b84d1d85d613d41ba47db8fb61e4a679c319063a0b6c16f825904ba35da673c5f10b46188a658c4370a5130e621b8daa97cf33f40ae4b018886339a51fc4cf09ba27ae1258bbe916b12ec3974895890e0efa42dc27307d5150e09f81f70a0e094204cc639013111866d68bc4870b37745fd84b709f2150a168c5471bde1512055c9f1147d02664f58385112a0b445f388b5177a0e1404c8bc90cba02ac62e8b01004e30e464087dd1032216c19983d7191211842634c89888a35b2580c2d117ce0e145808bd119021f7440c8337066a0f5c6584be797ce0b461c282d11bfe2eea5f3c8b5177a0e1404c8bc90156197462e89eb17ce151c2a28d6d097a10446448c398d922f4260cc1e503c6360a607c19b1bcd2f9e4f58385181e27ac1c280ab0cf6197462e8b0117a223e464087dd0fa2237c1dc83bd112a131c40c83370666009c1414b01916a2ef404c8e0693eb2c3c32d49eb916a02644db8d4d17a127a66fb893e916b0b445dd83851bfa321242dc3d9050509361268bbe8eb3093c5df42d18eb20b444d2878085a31d6403380ab0e462f2c079815d143227ac56c8bd50cba02ac62e8bd310b60b443f48bc685a30e1404c80ab0cba31745e987230cbe31a416884df178a219c0a58b01188236fa42dcbbf0fd20de45e347e9937a1e023acc06701561c8c5e580f302ba284c4fa8bad0cba31745e986650e6a1dd43ab8bd50eb22efc3f4884510be219c3ca87dd178a2f442778db08fd322541c2c0ab0e462f2c32e8c5d17a6019c1cd839d070a2f1c5dd8bc5095a03cc0ae8a1913d62b643f485fb0f011fa64d28e0b09be2f522fdc7590eae2efc5ea837989c231a204cc0ab0e462f2c04c8bbb01e6197462e8bd30bf626f43ba8379178e216c44387e890b7019c08c8dc51b2d1fa62d386268bf7019c60c839b070a2f1c5e284ad11161fa42d3852b15b227ac50c81530232048c31384cd8eb22efa1bdc9e503c2293c10c4379936e2f444de8bc71b8210dc1bbccf3177902660468099001e04041ce8dfa867720ec6de433190b637d2177c4cd177d02ae6d489bd178e26dc5e880ab178210dc4d88bd3095a26945ea80670c720cc4177811900a2003c016802b004e00a42fd8bcb06ee26c44de8335067612046c584c686ef0e741c28bbb178a03cc0a984df1a390bbe19886391b5226f45e389b717a202ac5e0843713622f4c25689a517aa1994033837917ce2f144338e011872002401e805500ae0ddc1bd86230c4e0bac17784cf0e6a1d6428c8bbf07720fb4263852515a62b5456b8ad913ea27944f489eb175a293c53b8a191c1a037c08585eb1776381415e82bb116a1e543d28db10d0a1edc70849d193a2383a45ac793116a1ec43428e11853e05ec537821313a20794707c9cf1542001c12f83b69c1b17ec19d8569050538065f38bc510ce0de419886391b5226f45e389b717a202ac5e0843713622f4c256865f00ce2f2c580800f004e38045dd80f31acb14ac56c89eb14320572580c05500ae2c025f3c3791b5226f45e389b117a612b45f38bcb1aca38045dd80f3137a2f1c4d28bd509be019c7054e018c7205d26b2cbe71b5226dc5e88331004e003c0888089011a35367038bbc97cf36a44de8bc7136e2f440558bc1086e26c45e984ad134a2f5426f852315ae27a453b833d06f20cc431c80671872015c5f380df021626f45e389b717a22f0421b89b117a612b44d28bd509be148c56c89eb143218e40338bbb02a6048c6b24be797ce0af412b8335067612041814379912236a2198c6391b5226f45e389b717a202ac5e0843713622f4c25689a517aa197c0338d4d17960cc45e284df0a462b644f58a1906f238041ce8bbb01e636740a98123177d0de608c813106f22eea700c65f1b5226f44d280ab1a9a0cc45e28bcb0c722f040338e010b4e373408081749c0326f45e389b717a210dc4d28bd509be26c45e984ad0a462b644f58a190c72221c31386230eb2033c0ba8bbf1776048c1bcc0f302a50cc6006800b0c720e14433814305da0de41bb840d05561e343c887cf17b2188c3ac80cf0a320eec23f8283066102ae6d489b117a626f45e384ad134a2f5403383971c022eec0558bbd1b4235341688bcb01e6382e677815c9c1328740ae40ab9b5226dc5e880ab1796353404f8e078d922f22702c11b02a5380e3838db983ce08626b2cbbf0eb2221c3134c399b4a) (ReplayFast.packedGroup 6 0x21da438cbd510e22f1245cc927117109fe157830504fd22de47088b698a32f4c5ea8c5117990dd61ba8bc498572f446158bc897b3174c5ec4c4997a231245ea4923924e248a48fc92712ba247a492c95d124926564ca8bd498b72f445ea8c5b179931665ea8bc518b22f32263c9270a3a131a0fec21f03f906460de819098972f4c5ea8c4b178931365e28bd3189a2f5217cc2f917890c06182830085fb0cf418282fc85e70bcc5e14c919a922f0a1b6c36d17890c7e18f8bc286b70d6c5e2435d86ba2f1217ac2f517850bb65e182ed17890bde17b8bc485f70bec5e242f185e22f0a17fc33d060a0bfa181c33d060525664ac8bd292a7254c5e9495192a22f4a1b8c37117890b261648bc086cf0d9c5e2436986d22f121b2c36517890b2e1658bc0857f0afc5e042c185822f02151cbc505462f02155c2af05550b1e1638bc085530aa45e2435f86be2f12156c33d05590a9e1538bc4858b0b145e0451b867a087c4ae851a91bb238446e41bb843e06ea0dcc1bd0371132e4938305099514265ea850917891326493851d060a1322232c8e1055e06f4232446391c20abc28e846289772f4c25d8bc2896f2f0c25b8bc685d72f141758bc289732f4c25c8bc6923b24745ea4917922e2f4a0fdc1fb177d13fe5e384ff17a914c62988bc68a5b14b45e345198a3a257410f851886d70dac5e244f9978e13e45ea436f86de2f121b0c361178913d65e284f5178d13ee5e384fb178909261248bbe92ff25fc5ea4245848a2efa299c533178d145e19e851d12ba145a28ac33d0a3a087c28a451397aa2efc2898bc48a172f542858bbe8a0f2efc2838bc48a0b2f1c5df850517a9140e5e3850317a914065e38bbf0a022f1227ecbc709fa2efa27bcbc709ee2efa630cbcd17aa2eec6308bc48adb15b45e54561979615845e44be197962f845e445698ad22f2a2afcbcb0abe2f222b5c56b179515c62cb85d30ae115962b28bc88ac72f2c2b18bc88acf159c5e445a18b422f224dfc92711c21db44ae8879137d271e47088790eda257428e89c698ab2eec62a8bc491f323e45e841dd83ba2ef229ec53d178d15162a28bc686670ccc5e1433986722f0a4adc95b17a5255e4ab8bd2866f0cdc5e14c4797a2311c5e945478a8e2f1a2a0c541178d14fe29f8bc68ff3165c4708879055e1fe23fdc2af11c2165c43c87fa8ca71db443c85970ba6053c3294335866a2f0a2d1c5a31791024e5e48093178102965e48bbb014a2f020b2c165177502765e4809d1779028e5e48bbb01462ef2633cc91177502565dd80951779026e5e0809b177905a60b48bba859b0b345e0437786ee2f2204bcbc1012e2eea045cbbb01162f020b6c16d177502a615781bd029e02a2057c2af037a053c2cb80ae87570cf443c814f055e0c141d543a9855e147419e830510f20ea2141c2af05050a06157830505011fde4708597055e1fda3f9c2af11c221e43f945e98bd22f2a2f5c5eb1795172e2e58bca8ba3174c2e845c58b8a2f2a056c14f0b2e0abc0564115860a174c08a410f860a053c087414d867a087c0a7814c82df05bc5dd425184a22efa12ac255177d094e1298bbe82e305c45dd417782ee2eea2bbc5d30aed15d62cb8574836b06d45df41b7836e2efa0d6cbbf035a2ef2191c32317850cb61968bc286570cac5e144c197a62f1c2608bc286430c845e1410b97962eec0858bc286530ca45e1439597862f041ca8bba86ff2f145e1837f17810e6e5e18bc707362f3a1cccbc717760e645e1438197862f1c1c08bc4821b2f0c0868bca820f2eec0838bc287072f0c5dd838317890e9e19e851d055e053c18283a6875b0cf4157814f10f214741d6417582ea2eea0b9c173177505e60bc8bba98cb2f445df8c67178d18c65e58631177518b65e5862d179904165e581051785040e5e58103177504265e581091775190e5e48bbb0c862f2a323cbcb179a191c5dd4641979e2f243208bca8c8b2f2c5e78645179919265e78bbb0c922f2a2f6c5ed179517be2f78bca8e4b2f343928bd298bb2f4c62e8bcc8e432f2c3908bd28e3b2f2c38e8bcc8e532f2c3948bd28e472f2c3918bcc8eeb1dd45e647778eee2f32393cbcb179a1c9c5e9472b8ba61db4395472d8eda249c396472f924e1db42e9872e929b25345e947638ec62f523a8c75117991d4e5ea875317991d9e5ea8767177d1d365ea874d17991dce3b98bcc8ed71db44ae821f0ed51d7e3af8bbe8ecb1d945df476997aa1da45df476197aa1d845df4247848e2efa3adcbcd17aa1d6c5df44cd899a2f323aacbbf0eaa2f323a7cbbf0e9e2f323c1c78317991dee3bd8bcc8ef31de45e647818f022f325f4cbc517762fa45e14731924e174c39849c5924e1db428e887912ba27124e0c92711c214744ae88791381270e493895d0a3a1db447089c293772efc5e98c6517990e3e5e28bc7071e2f3a1c3c387178d0e365e38bbb071a2f124d1cbd117aa268c5e34873978e2f444dd8bcc87432f1c5e783a117810e965e78bbb074a2f1a436c86d10e61e4a4c8cb89170d262e4c884111315350e0ae815900fa048c1c3424f849e077412980d116110e1e5e083871789264e4c88993121a233c6a14e2180fe057270fc90d10d2264270ec6330f01386e3198e198f021e0c3a88c5c9c2f385c3ae87630cc5385e313862513261a8c2e086629c27)) (q (ReplayFast.packedGroup 6 0x2efa620c5971881353e5e78d4f179502865e78bc501422f2a6a5cbbb1ae62efa177cbbd05de2eea0eac1bd03a930765e08bbb183a2f125a2cbbd178a2f045dd8d6f177d2cde5dd8b37177d23465dd8bc511a22efa493cbcb17762d145df421f97a2087c4938d55177935166a28bbe9a932f445e98d4b178534e65e38d3917752dde5e58b7717a515ce2e985970ae504ce5dd8133177d320e5e78c8317a134665ea8bcf1776358c5e14cb5996a2ef2431cbcf10c62f52643cbbf177a321c5e34d0d979e2f0c5e28d0d178134165e38d1917a9327e5e8892717aa327c5e64cf799ee2ef2680cd05179d33564938cd498d731ac5e84c6d978a31b45dd4c8b9776322c5df486990d22f52435cbc510d62f525fbcbf7179d216642c8bce90af2f5442b8bce9237246c5ea491992322f52489c91317a5245648a8bd2930b26145ea490d97a624345ea48d791ae2f524c0c98117a9260e4c18bd491b323645ea48d591aa2f42467cbd5119e2f42457c8af17a523b64768bd091df23bc5e848b191622f4a454cbd111522f4a4a4c94917a5251e4a38bd2847b08f45df424184822efa11fc23f177d0dce1b98bc491a72f444698bd4915b2f444568bd2916722cc5e94921924e2574490418d831a2ef20c7c18f1779062e0c58bbc836706cc5de4be5977a2efc4708be483532ef40d48bbe839f073c5de41ab977a06ac5df44479782111c5de458b8b162f22665cd7117a1243e5ea890f17a521d65e2887517a9143e5e88bd5178a2f342878bd2930f261c5ea498993122f52488cbd512222f4a288cbd50a222efa221cbc708862ef222ccbbd178e11645e0444997a211245e0444b97a2112c5de445597a211545e0444f977a113c5e34453977a114c5e0445797a2115c5de445f97a22f0422f8bbc83a7074c5de445197a211445e3444597a211145e341d183a22ef222ecbd1177a11745e34c3198622f2a3f1cbd10fc62f223f3cbc90fce2f023ebc7d717a11f665e887d9178123ce4798bd091eb23d45e847dd979e1f745e847df979e1f7c5e447d1979e1f445e847d3979e1f4c5e4488991122f3a261cbd309862f0a25ecbc3097a2f1a25fcbd3097e2f1a4a5c94b17a5253e4a78bd28a6b14d45e345ab8b562f222d3c5a7179132de6658bce84fb09f45e14277978609dc5e042cf859e2f0213dc27b17850b0e1618bc0864b0c945e1427984f22f0a2d7c5af17911f965e087e517a131de6808bd085af0b5c5e04273978209cc5e14275978609d45e0444d978211345e34441978e11045e04bfb97822fec5e34c33977a31dc5dd445b97a22f0422d8bc68fc32f3c3f08bc0985330a45e74c2f979230cc5e74bdb979e2f545dd8c2f178117d62fa8bca8bf317e45e541af835e2ef20d8c1b1177902365e4808d177502465e480911779023e5de808f178102265de8089177507de0fb8bbe83f307e45df424384862efa097cbc5025e2eea455cbdb179504d65e28135177504de09b8bba826304c45dd414982922f120a1c143178904b65dd812d177d04fe5e2813f177d05165e28145177d051e0a38bbe828305045df4139977e2f1409c8bba898b2f444558bd2860b147418284c48eaf2f343ab8bd48b1316245e445c38b862f2a2c6c58d179104f65e2813d1775318e65b8bd490cf2f3c4338bc482972f140a58bbe82772eec09d8bbe90cb2f545e28865179d059e0b38bba86c70d8c5e242d585aa2f020b1c16317750b4e1698bc087132f145e0838917750e765e18bbb073a2f3a1c9cbc3178e0e4c5e041df9786077c5e2489391262f3a445c88b179d0e2e5e28bcf07162f021d1cbcf17820e8c5dd488d911a2f3a1c8cbc5179e0e445dd439f978e2eec1cf8bc0872f2f0c5e78397178114ee29d8bc68a7314e45e34bed97da2f2a2e0c5c117951d763ae8bd48e971d2c5e645f78bee2f2a2f8c5f1179517ce2f98bca987f2f4461f8bd48efb1df45e6416182c22eea193c32717850cbe1978bc282032f0c0808bba82d705ac5dd415f82be2eea38fcbd30e3e2f322d2c5a5179116a62d48bc88b5b16b45e44637979218dc5dd4633979a18cc5e4462b979618ac5e4463f97962f3431f8bc88c9b2f345e4864d1775192e5e6864b179d18d65e78635179118be5e7862f179518e65e78639179919465e78bcd0ca22eea31dcbcd0c762eea327cbcf0c9e2eea31ecbcf0c7a2eea4bdc97b17a925e64bc8bd491e323c45e8452f8a5e2f1a4a2c94517a5223e4478bce8a6f14dc5e348f791ee2f424bec97d17a9221e4438bce933f2f3c4cf8bd493432f445e689a117a926b65e88bd3135a2f324cdcbd5179a266c5e949b997a22f3c4dc8bc6936f2f3c5e889b7179926ae5e78bd113562f4a4cbcbd517a2265c5e949af97a22f4c4d78bc6933b2f1c5ea899d17a526665e78bd513322f4a4d9cbcf17a626cc5e349a7979e2f544d38bc6934b2f3c5ea89a5179926c65e78bcd13622f4a4dacbc717a626d45e649bd978e2f344de8bce93532f1c5e689a917a922464488bce97c723845f149c991c2249c43c851d0eda27223f8c59711c221e43f84285860a0a1208bc305029e174c08b41118ba6053c0884c3b978a30ec5dd43af860a0abc0a788790a3a0eba089c3050ba6053c08948df98c62eea46dc95d11bd1fd62cb8879055e1fd22cac5970b2921de470895d11b50cf619e887912ba) (ReplayFast.packedGroup 6 0x374c2f884df01be207c61c8d0a9d6712041948eb30bf12eb64ab8e95019a2eb2758c71314321bec3178eb109020ca42fb8eb3903e036c1814eb18f4e3ac408680cd0aea3a5433f89589d6317dc6ca881f01b600e46858e95055e2562757c48106051ebe3d785749d5b354460a4a9996ce2a6250cca19185e1c4c3888a190c5e2fc436189aa986f18bc61b4a198e2628625d6c62f1ba528663888a191332318c3178c1694332eb438884951d1a1bec26f852715b22d9c50c8ead196e3204040815d01be18bc6a84ead892a137c2938ad7171229dc75687df182a251631789449d5b10dc61c808101be0af412b83349d4f170c41049459a22217c2e1894510412eb674686fb06660cdc12b803101be1c4c75282af12b625644d5899911f610dc26f852915a62b5c56c8baf17122d9c5d68a7714323a9c44382bd056e020460a881b02b23aae08c834d0c4a1cd44b94ea98f520a0a753cc390c693a9670c8c289d47051c3124e8d8df61c4c4d984c112b63a8c199833700620abc7464ea38df61c4c26089b312ae256c7468e95001603341578d949d1b1bec75187131366130474689569d471c4c4d984c11d430ccc16785468ddb1bb43114e9d89ea3a7274fc6270c461bb42e84e9d89f60efa74dcbfb0a7d3a662818dd09d2f1fb46e8848706013a5640e848f06053a4e64883369cfb2fec73e83be9d230bac1938bfb05ad36960288da49d1f2fdc40e8374959f2b445674e8d903a342a745c67f0ae93a265fd84fb0a7d3a1e4ae89250de618a2742c65f116d3a0e0828e8185da0cda683c10d1a0d0abe3d682ae9b7736ec0d24e7f9a1a0cda73ec4fb1a4e1efc15080590f82106273dc081196d39e63168e77906a220261cc081187139d6289837c9ce7004c3368cf09ce31f2c1554e6f80fa39b60ae8e6b9bf6220a734c6e912a5399e5958a6a98ab213c62a4c11876e30444534e65908a188a731c83b0f3a250a641c99f1905398614882ba9cbf257c49e4e5d909e220a72dcc630c4d396647f893e9caf1da43134e5596ee2542729c7690c49394626f85269c9f20d441b810a9c9b020c15e88831c9729dc5c48b629c931b1c3628c769c8f2cd45b2cb6716ca220a70fce251c3e39162e18e438b261e4a720c31d1c7f2a245d18d3c9c7b2e8c5444e3b85ba383a71cc9ab182d38de3508c5c9c6306b43ac424f835a093a671cce31961386e70d8e309c6b170c30f4de980ce37a41bb4e319c6230a2719c6c30d8e0dda702c6e51c0938c670c8e2c9c5f1c9c6188c169c5b1f8431c885f182d38ae4588bd09c2f09cc70b4e29982e1f8442f4e278d8626c2712c7350e7e04ec3124e2382f60faa70fc73f0276387639a86269c3726c44d58e198d8630ba70bcc91066538461eb83df05ad383613983329c0f260c4a84e058ec6198a6f9c10718753786176810118bd377e15282d70f7e321409782ed0fd9373e46d88f89b9b32443ed4dc7982e21863ef88609b7f324460a4dbd8b1a189a6afc8bd12e930f60038d5f16d917262e48c3c9b6b209443d88090bc536b64098b6117462d526d4ca5316072d9c5814b87970e2e245d94aa5954a30f26a1c77702ed2f5637881fe97a722f44b64bd192a6256c374892497931b7c6604bc78166003a550cb9515420eda5e2c6230c4a1a746204bc197ea08723fdc49512a51fe63fd878d0ff12efe6e4854709ea2fea436c86d1789262e4c58bd4977b350c5e3424f97922ef41278bbe93272f545e08bd313262f426d0cbd31c3e2f525e6cbcd1c3a2f22691cbd31792386c5e64bcf97a638645e64bcb9796385c5ea4b0f97a62f545e88d23178d293e5e58bd3161e2f324aec95d149d286e5e88a1b178d1dfe5e78bcd0efe2f4a5e1cbc31c222f1a6b4ce0d179530565e78c1517911f6e5e487db178106f60de8dce8ba72f1c2e98d68855f0abc6da4c89978e2f0c6448bd081332f3c5e18099179921865e78861178936765de8dc717a134265e88bbf1a122f1a3f4cbcf178e1fa45e6409f9792027c5e04d33978e2f045e98d33177d175e2eb8bcc9b3738145e44ce79792339c5e5485f90be2f3a685cbcf1a162f026c5c5d31b7d21765ea885d179d07660ec8bbc9afb06f46c58bbe849706f41258bbe8a1b14345df485b9782216c5e14d7b9af62efa68ecbc5178e34745e1446188c22f0a6b6cbc71ada2f0a1c2cbc717aa2f041c28bc29a2b2f0c5e38bbf1a2a2f025f8cbcf17822fc45e14d73979e2f0c5e08df3179935c65df8bcd1b362f52198cbcf17860cc45e24d6f977e37845e24543978a150c5df42d197862f1c1688bbe99bf2f1c5df8cdf17812c265e48b091779325e5e38bd3192e2efa5ddcbbf179636a45dd4b01977a2c045e34d63977a36845e04c0b97862f1c5ea8ddf177923865e68d9d177d22d67038bca8bf717ec5e648799796302c5e6476d8eda174c45a8bc28b2f21e447082af1b79053e1578597029e37326accbcb179a36b45e44d179a2e2f0a6aacbd11ab22f4a150cbc3178a0a845e04cc597822f445e98d7d178532065e78c8117a131e65e78bc118f22f0a600cbd5178a30045df4bdf97be2f2a2ffcbcb0bfe2f3a642cbbb198a2f02638cbbb190a2ef262bcc57177928865e48a21179527865e58bc913c22f4261bcbcf178231c45e5451d97762f0461b8bbe80331db428e80189a7f2f544708bbd1a7e)))) (q (q (ReplayFast.packedGroup 6 0x1e4c13e827b001e0efc0a482a71ba12cae4d08c9e95a30e1c7444a1195a22842514cad1145129b65688a6c950b2b445424a3395a228ca588cb2b16212ca65958b2895fb2cac57e4aed96562bb2572cb2b15c9283e5958a0e94132cac5044a31965628c2591cb5d16b12bee5ae8afa95d72d745754a6996ba29a2540cb5d150129c65ae8a7096432df45a04ab396fa2aca1dbcb7d076d2c7e5be8d20963b2df45bd4adf96fa2dba533cb7d14cd2b1e5ca8ac695632e545584007972a001a521cb9514852b0e5c98ac288fb2b7c23e440395be100a1eacadf07a9295e56f8a56818f2ce4063404f9672013a4f3cb3913cd2c1659c8b0494ab2ce452a49f996ce27e24f9cb6713e52c4e5c48b1295932e245644a05971228124f6cb8913d9273e5c489ce90272e8c40947a397461e8a371cba30dc528065d18a00804b2e8c0124ab5975e2ad2556cbaf1559280e5d78a0293ef2ebc4fb49e3975e278a409cb5510251ef65a987bc96272d443de47a396921e8a586cb4d0f452c2e5a787a295932d2c3d1478b968e1e2a563cb3f0f152b0e59e878a8dc72c7c3714ab996421b8a55bcb230dc52ad658e86e28cb72c4c32d4ab3961a196a558cb0b0cb511f6564847c955f2b1c23e4aad958611f2201cab908052aae55b840295472ad42014a059566100a501cab108050f5655783d494032aac1ea49fb955a0f521dbcaa3076d031e50280c693f3280c06349f79402031a027c9fb009d27ce4fc804e93db27dc02749e393e6013a012c9e30049279e4f68024939f279c0124007939e001a755c2ef020231c478a422f89de08ba1a4c3491d5537e641d8df89327265c4c94b0f932e2c3a673c62b19cd143e4cb850e9c0f265c4ab497b92f6381a64fc661193d39e673c86389e533ca47a74ed1817e3b4278ccf191e293bf61bf8efc9d831b5c7604eb7935e3ada645c73f19151fee25687fa9c2f0dfc70b4e89877a3a2268cc63d1a31377e1c48dde98db137c6364da78246369a562c6c71589314e1e58c529eff26d45e74f7d8c5a3d5a7a8c99d1ea13cce4ce8f32977f0e1c5df4f17872a3c5a784c3951e113bd61c08ef49def0e0477b4ef387023bca739c1c71ce53dee31a8d10870b0e4c1c24f79935a26ea7bbc9b51a4534561c98d149803052c6004f758c82305a68ec3811a3937864d0878298a3266c6284bed8e422fb2198c1df06612f6e4cc8bda998b0e0c6f0445588aa331262dc9a118b52fa61c18be89c27007c70941d58d4e07527b9c5010b8d3dc631186250eca16527b7c2ef020631c2718c7671c613db637789229ed737242a384f716013da60a2800e9ecf06ac1294f658a02052c6e84f638282003a7b0cda50c4524ae49589709ebf17143114f5d8dca198a7adc8e905793d6614482ba9eaf1e0c43c87510f013d5614483509e8b157c331486390c63d127a9c051029a002c0544ed5893a3b527a8cf431e9e12fc6824f339e6612fc25c8d0517f615127a7cdc90a8a12e45804f4d832a08ea7a5c4590a8d3d262d885e293a7001c4e98b969e8f12fc25c83be9e8b187c3ae86629e87151c6e4844f1a093cc62218f309e831b0c5e74f3f8d861e0279ec58903753cee71e8b849e7301e412d8a889e6f086411c8d29149937e62a6833b1bf2179a79ac17d04393cce2a38dc9089a3412798c4ff0a893cbe4338f229e5b31c40bb4f2b82f205d40978c7093af10ec35a89d69e5313ec27a8b01077e12fc2a34af797262bda793c143001d33763b88cdd02b13c9614682891aed3c8e31187ed0b8e163427d82aa9e43140c1ba4ae396ba2b8a78fcd9119e53c76399855a9da3047c76885be9e3701f40ae4edb8e9e3b6a78ac1771e2a05e278cc08d18ce04cc007810102e93c5e28e8f091e2b041c0994f0b9e2231c40bb8f0b02f13c4e083800e9e230404098817496232c4432d4f0f8eae189a786c1011e17041c09b800e9e1305dc0ba810119093c1e1688b01096e13dc6e44f059d6a14f2781c2eb066d3c0636186349deb3bcc58084b71de9399e26681470c4d289e7338a269dff04643114efd97f60a9468e4efb85a232246324ef98f420af277bcef31436322477ac4f51b913bce2a3854509f635b2778c5010a893bbe5f98a14949307d41748a4916562a0a776cd9f196a3bae35388f89dd301f40a94ee7960e2a4656f8a909dcb0c64771ce3d14293b863a1823a9dbf002c2ba4edd851a0aea544ca89063938ee71d83569db71d543314ed98dbe1b5c11a4ed7893e3b5616d83189da709646c94aa7954e0eda768c9df15fd33f667e8ecf81ea0572766cbfd1b0e122c4914ecb8d0632d2764c17f03022292763c02702292a2615e8a89174629d2762c423057533fe5c98cfe837f019c0df49cb9726272a761c5b10df13b0639e8d0f8b7e196c6878af89d7f2e4450f4e3b86b20b7c71d4ebd9b3e064c014c1dd0052367a75dc1410c493ae63a586629d6b13dc75a4eb78a8e342464b84bf077d3ad627e83be9d671cfc277812304713ac64c688ad1a093a3640e848f05f930e615e8ad714ef2e2453b4a198e2228625d6c7910fed28663898a191d1a1bec5d68641185e32dc3ef8c151afe207440c82f5103e305c2fb85f11332037c08683290b42157c2d584df1b56003c4ac862300fa22dc5f1805907ba313a5d6c71314323a3437d8eb11d662eb444789ab1332) (q (ReplayFast.packedGroup 6 0x26dc82d50718d9241c283cc1e30471168e2d1864920de26dc82150778e4e412a837c6490d9241bc0848fef1fa241c283ac7071cb141ce3d390638f4a418a838c08902ed38be4d88e2ea0df05e40ba80951fa141b616e80e7063141ae44d87191285416e82d8c16a0d32b945b950678e2612d410c821d03ce41960f18c44a097254480485f08b47168c324904aa0c725442f8895b0de6411e24289248b47168c3249046a0c3200418c45a38b464166270873f20b1417e0bd8c4ea0bb1c4c25484e10e7e40a456a8ad317e638f46498c9b043a08640f381e503c61b0c36286ab0d6e334c4fa865b143e2db467d8e1303060c7452c8c75107a37dc42988c512e938e671c905b97ee320282cc7130ee22cec82bcadd18d1415619b8c911901414e1dc8518a0a310d4294504f9aa23202826c7a70ae9412e36190499372410e8218c16a08f1b0c822ce3920871f7442f504190a62d0a817cc7102f1168e81786490b4640fe0848fef011a40f67e88176a0770cdc19a83df050540e612d831c8b4719242d185f71ba605d406a8fb102f140de13a83348b9730542e58178a06b137411c823b03ce078c0f289f515020b9c6928351051236ea2e5c08d18ce16ac00785cb0be940ce26e8cb08b47168c0858649206604c47e8813d02f23ec40158d4f1d5f0cd47578d94a067168c324810b02e9407e09d8e528b47168c80f503195ba14aa80fc64918c604ec72985ed02e9168e817901f0c92318c2d18c151fa2158c6a7502f8c92318c60b89a50d86320a403c807127d40ae2e28bc4825f05e40ba812f1909407e37d901f0c92320c06f8fef007a40ac81689a5185e12a421b8dd515aa2b5c5f98a77043208740f381e30d5a1b1c35c865b1452277c7098013057940b660b8857182940ae6318c170d862692814c4a91be1409e12d82bca04b075c2278192a04721e43a98780a0432b8c0f9501f934e192480ecc63182d406e41b8880a0331d4c3a68662a02f26a43c15015810239b2809cafd15054046260895a97a713d423045bd980a16f460988ff17a516f64ef8aff0b79403e7798bbf088235b2806c05b00b21062805cf4711a626746358b0e9f6301447d84ce78c5a339c7c15009898a22a42ba50078e4e18b42e085c312b940162c485aea0072fec29e40c7824a0b740f180c715360d52800c84d1092304a7ffc70d0e02196a7fec62b0ac217c27fdc7a905ad3fe658480cf19cd3fde0a480911feb18ac2c68b889fe70024006810e9fe30024006810f0c6204dc04581769fdf0424081800e9fdb05241518dd09fd7332c3b189af1b0e3efc682894708a223e27f4ca7905793f9e6798fe595222daa7f1c4bf09720efc4698a1b135e3f7c4348c6a9fc3243c3314fdf8972286c25f8d05161d21be43788690f253f765888b8111953f6e18b831501ce12746c14fd9847208ec0f181e50332360a7ebc99d097e12e44a5898b077d3f5603381789fa729dc54b4f99906609747cc4fd1826e04c40074fcf9c8e1dc27e6c62d172a1de24aec7790ea21d5c33184c512a2256c242895c90ab21545908b5a9f971cfc3b84f8d8c5a17dc2e28c31172a027c7c68bae9f9318ac59c861e9f8f18ac5c98b771f8b28843314b938e522e4a7e1c9af0a062c3c29f4fc193ea196c67d8a330236078c0ac8a131a5208e411a84ed03493efe665876317f93ef642488809f7705740ad80e301da047c67d4fb993460e127dbc8731ead3ed63a585c10c413ece09b81310bea3ec6016800e9f5f1b943104fad82ea05e409b81311f57319c0074fa98cf215d27d3c17502f204c46424fa582463e8e4418dfb02b52abe0f284e709422abc52a82129f2f18342c485f1006615842af8f970cc53e862d787bf0f4e1fca7cfc1e70e8223fc10a8f9d94ae2ada7cdc8730ef13d163a886111e890f566e08de716222e3c5538433096605fc1ea4f9990fa2b245b14f978f9216343c9800f102a032c37c4f95902e1f6a7c9c81718553e46075817d02a63bbc10e4f8f90e61e027c5c257006a0af420d8a2296cf3e2c5b38f8d0c3e162443c85f70be20324019800e9f1b2d9c3078be10b5d2d9e02e805916cd3e2e3a886131f131d2c43c86631f0f157c2f84b678c3e17042e185af0f4e157c3c98b670cc53e162738aae9f072e242c6858b0b1221e47c180cf0b82170c2f5800f0cc61e4c01787a50d093e0e43c86251e8b17c43a58f44955f07942508901155d1f663f287d90f253e0658889f51826098c67d422184420732744c5f70c4a34863a88878993f21e4331856b1ba52ebe5ca86270c4a16342c485c5001e21e45d1c5631ba52e563a8874b10f2198c5c9c55f1ba52e263118b7d8bd616ba5bdc105021a003a3d7c0390f5d1f5e3f287d70f252dbe5b785f50bee158c2b0855f0e5a1b94374861f00ba162c007879301a63a9a5b7c5c10b86183c30982a90e5a198c6e9856117c21e4c02c8b678f821aa259cc5c30fb50aa62af85ae854f37442e382a7055235b459c8d9496bb17d42fb86250abe2d66372872c96ab04dc2c6862316a7170c61545a382e6319c046800f0b8a17d42d1862296a315146448dc8969f189c31280570b2201842e08c4f031e198a5a6c45d1346361c29f88d31ad92d2e0a48dd100c6189a5a4cb3d05412d1e41b80f11683057459fcdf516d2221259ec4bd1a2d2ce61758e831922) (ReplayFast.packedGroup 6 0x217c65b87fd185e1c4c25a912b05621394275896110a62594564893d228a22746bb496189d6139425a871301e22e940a98ee900ea01ac89886ad0d72377479d8a4d14a2326c4c889609e771ae43568713096a4514033821d043205ec511841b229636bc6e091011e7623aa8a5c8ff03d624f444e8e72a28f33fc50f8188a26312d438980f117562e7c5648a571522326c45e821d12da23fc8804ba5942a284c50b8c931936264435686b91bba25865d2896111fe24a432d88eb086229625d2c96d11c624f2158c4b50e2603c43fe913110a62b248a28b43182628945d2807500d601f460282dd05620c4c5478a55043207ac356913f8d7227d2158c2b106a22a545f9821d0d72384a5d2c0f102a6285450b8bf31c7a29dc10e86c70d72384c189834105712b2625a871301e22eac5d28a571522287410e821902a63ba403a806b0d7244040f589df15922b9c2ac51018d721ab4562865b04b244044ef5131a28e451489f815300ea38ec54c8bb5226144fe509913f193623fc4b9514797562e7c4f88c9b06ae25cc16c88fb104144ae0788343182a32dc3fe8c2f02b21cec39b873f096a1c4c50a8a1317e6324c663821d04324514895885312c62d0c664c93d113627d21a1cc150b861f7c42f8cb70ffa30bc32081190246048408e86230c4a168439a90cd1a9e17c433280df0df612d48a384e509d60d0c8a48cc90625452612d82591b05451e65f9147199333245475147896a451408e8121228e36c46648bb6a28f214c1a38c130626096c6025145913220f44a14d4781e21c4c18c831d043a250c16f83d10f3e19dc6a351438232048c8668626a2832acc0c28b1ea27f28545098e3d19361ae4830470b8ee21ab43854f9581e23e52898c6b91b6144ae6c88d8f096a1c4c39b873b1b8224f44b38e3b0006060c6604f958e2633727b8c1a905592d3e3b28d9a94333e547fe40a181421b0c3178c8291ef134429340a18d8628648958a19014244c42d18a191ee21b0c4478c291902221c0408c9111ee125489085c31d4e052c24286250ebe248247bcf7114321b0c6408c910b4644c46148081110e23dc3ee888f066e0ccc2e1810d16f61c4c899910d1b2e0a0c0a48735086a2d3a89ec50d054144ee23f8c78a273107489bc4db0a5144d60758c04a267037c3898be6a2631b0c50c8f7113723bda822c3370a7e0bac50d4a198d8628643179044a25f0b6419b512d91fe41d43cb893ca21b2b6456d8cdb1956056c3b8811922071cd43124a198b46442c04086c3221a1aac35b84ad0d86443426f85a31ee228642938e0b15b22b6c66d8cab02b61dc4090811d0e6e27d40758cfa9ee31b0c8818f71225726ac0505129915a23b4893c50918994496295852708521074891c4d5154d443e07884a91ac93dc688784ab0b46440c88580810d8618bc4338c8319021f442e1912102963dc43128ff3219a17dc33c85f4a24313842938e0b15b2037c66d90a502b5447e6498add1cb2196c88ec5270a56136c26a842914b1446e2e28e96a233097415c51178ec21d9c5bb8663098a254288ac95722272434640511194962bfa881c5a322160204881910f8d8644363179048a2171b0c61451098a1a04fc2e351078d6e196a882c771043a1a2439b86b7078e2732881c5a30d8618bc641904309be26ac2558e511c162b6456d80e301da336c655815b0242277c67d86ab0d6e1c2c4fa87370ee1440616e8312a1ff0bb46b150fd8a1a31e287dc33509020d9c70884c69a1b09cc68683349a0f341c741800ea1f3108426b85288a23142c28883be9cfb2cf46838e83066e36540078c9105d609dc73e8792a1ef09cc16b50f5943a056a879ca77142d43c65368ae6a1df240449e50ed83e643ae21084d90a5143a62958527085a1084873c4d303e5439633286629b1b36340ad50e385923742870c11902a9437e04084371ac943764608aa6a1b736ec278c2350476079427850d985be2d0a86bc7a91b2943560ff89ea975b1e3c5d650d3835a1d9412950d18ada003a867c1a9001d43363af87650cc5432e580853ca19306a44f550c7936643167a78f6b09fa3d1a85dc0d301aa42ec5e150c38a9217d2860c89d217f240447e8d76959330146788c13113a0f3c41e8ac8a17b38f418e470b8e161bfc32d50bb8bea17dc33c87aea17306a40ee50b7936634ca409c82b102542d657189f4a1672b7450e90a902b2047460250b1854605146e850af84a6122412650ad883614aa7d4c5f51f5217da855c1f314d209ba772c11d01c60b747728158a153149c29583ef09a210b455350a785d6124a852c1190b86354431286230d3a428e372876aa143269c80e509f8232056284ec11b01c6056284dc5c50c4941be5468ad88b4719242d1906f213141864b9906112e942665dd808d18ce3fbc0998174a12f188c84ac5c31829421e37d8dd2a0df168c324908720de26dc849c78310f242463aa8780a11f03dc79a508d8772131a845c48d0601422627b8bd0a10f19242d186c51edf3dbc5dd50858e022c4258bcb170d99396637f8e58a10715842fa508189c21cfc592823b03ca079c6dd8b1111822e6c4848970a0c336bc4079060a0ff05e40ba8c6718753dd64308f74a04b40940ee45cb92a2255c2f8867f07c622da2d1c6490b4640fc32485a30b9541f62b18fd0a0f73dd442c8c14a0b7))) (q (q (ReplayFast.packedGroup 6 0x45d683991731d5b02843228eaca2e7028419f8b7b136e0dac36486450b1a221c73350e191fa201449f507381420dac4db86c91c6b02843ba88790c8a221c71a501d8f8a0aaa1b5c0a120e60cfc4de89b106d6407283bd04d0be10dae43c871d0eea06b4870907705da0bac0ff824d06d61d62870c10516f60514129824d0a0e07fa839c0a10c8a238405089bd134a137c4d88c6915ae29dc443833f0142191443c81ad0eea1c8c4d889b7137a168c83990771c6a43846ca82570f5e353c685911b886e020415e50e18902131c1eb90bf87c2367a71ac5891c6a305283bc335066e0f7c263848308fe1d62839cb7b0bda051c2c88620a03b19144704e2f899a1de254ace3d15290cfe050833f134a191480e433f9c5e0cfc05086451c5106764ef819d14b133be67781589dff0bec40f9073001d38be8ba80a1136212ac4db833f0b463bfc32288871a161f842e180f11c5e019c03f90bf21c2052c0a4814309c2003c2938ad517e641dc839d0730bed43867448ff3178942fe26f8e5115aa2b4c5f98d29102e41dc2fb85f1006615d434088e10ef6075c39a8f4ca0f73fcc08780c9178941de37d88790eea087430f817b0d4a075a717ce2f20ee04640a5815309c233ba83bcbc50c46189402b869d00c21dd43a585f10cc61a0436481d69c5f394456c8cdb02a6205e08c8123099a1892409c24d04a6122483d47f782f6367a19fceff0142191419f89b10e4e38bc60b87bf0fee205a19fc33f102602843229042a05717cc30f856b1d71204e77f85a322ea020421b84ab22e6359219fceff014226dc2d19175010210dc2558dd515ae29dc15d828715b2336c5698c9b198e2b543228887067e2eb4409902b0232054c06f85f70c261dea815ce97001a40aa409c77501e24384409433f857a097412c82bb051a0a2485f833e9027446c312433f857a097412d84df067e054c71d80e310a244aa19fc2bd04b60aec08e833f069a0d2489585b11025205e39386451902205440b907720e700cc2f847f78fee2eb4839517791fa24fa8bac0a1137a19147ab507b849a35a40ff46cb917e1b2a7c1cedb0ef53bfe8ba80a120f626c425589b70b4619146178c15110e37542e18ad919b603c45b380670b4e3bfc0a94b6796ce3e0c5d74eb98ea23ae28bac0a1137a41ea8b9c0f10b453dd66ac875510f21e0a490c0b313bd02864908f7510ca02848b9915f982a218c8af4e578296395a8b9c921014219042d18f7510ca320c6178c150fa6218c2e18d4f22d63fcc0878027005e45bc8b8c6c70c823cf62d781d719ee3cf28b7c14b1ca544060a982bb057a02ec022825919e13dd62d189210142190481689a71332320c4438c150c82170c7aa886322be30546a780df185e12ac6ea8ad515b22fcc71e8c9319b63ba47ba4863982a170c320855f0b42218a7bacc150b8630bc3208d4f0be2037c37d815300d601d435c8219043a440437081eb127a22746784f558232048c7294b278e9225165598b26924302842d18f551eea24844d589b3110e3cbc60a8c910c823dd444387df0b8625148a883370c4605245bd516d9fee2dea8b5c00d05f603243f685c722d3103415550818df612a4674cce90ee13cbe60a87fd185e35fc32085c309524544295861f0c462b4c56c81191a52326c66d90809243028465b89211e5d016e2e3805b06e9459e005800d01513cbe05086411eaa3dd44e18867185e30543e98c910b86457c79791658ac63c9e0a48f26924302844908cb69e4730148924e8f886a01f46b249218e261b1c0508c150b8619047aa88671242353c5ae85ab16dd248625a85a301e202843208f5510ce30542e187fd1eea1f4c61789c31fe63c8c08c814b028636940078011005e00cc2f8916502a601ac05086411eaa219c60a85c3229e1ff47ba87d3185e270c35686b922d2248475382d905f22c0462781951d1e380c0f38a4d1a5208d2747c65b13ea277c57d9166924324841de848b05563a3a8b4c7fd0d9e1ba432d89f51d4e277c57d82d922cf078c2dc821913f2294a8b2c4b5142a285c5f98c93132208747019145158a1ae444e843122c736bc4754f238b863c8c17d82f9001e2c048a9c02f03b1453e39a873f029618927aac0a1196e30543fe85a3185e1f7c7aa914f0c8241ec42f85c3136645448a984df1962188c30f8ad30e6a34a466386ad0d8e1ae481a8147219a2dec5c95161849a094c8acc48903fd3d56050914f182a190483d888722be157c2e185a10c3e433439a86230b56158c65b89c30ffa168c61791591eaa2d646a880df16f6054c02c807d20493d562778a131a52331c759823b03ca078c0f386ad0d8e1ae45b78b1115622dec5418a2d007a0b9c7aa81a4a2bf170c3208d4f22bb2dec2c6862322b736942d75159814219048a7907b0232305444385c30c4616342d08b7b1a9d455e16e8354a2ab13bc4ba514f814232dc60a87df185e168c320907b10be170c8a789b322a6454430f84df19622b6466d8ad3193634a43fe90818d721b1c35680f102a6019c03582a9210243328a8c58922a1454e08c81230c462d3c8a8c5a116ee17c28a7c0a10562168a8a6ce0f057144c65a19131034607ca898cb431bee07cc4608970a2570af415d825d1c1d3cee35689f4974b25940f98ac9913a24f24b0ca61176d0d0e03a815285630d0c60a85c30fbe) (ReplayFast.packedGroup 6 0x3a9a84bc08102ba336c59a8a1517e61c4c8468d650ee208641f7847308521aac35b86db1399409e75182b110ce18bc05081df1fe60e3c254838b01be10dc86f852b182a2b5443185c317e617c48b78f610df608740bd91709d470ac4433862f0142077c7f9838f09520e2c06f8ea31e5e32dc64080810b8644840a58bc49e5f02841c7886703be0e2c86f8f2e9d470284158838f03be12a41c580df0e263a8c65b8081211a05746b284db09aa285466d8bf3166a4412751c71301420ac41c781df09520e2c06f84371baa2b5456b8ad917e6324c53b899119b6086410e91450d5a1b1c35c8d31113a3a8c03a90269d47440467c806b229534c649e88eb117a37da1edc1a9189d0cb648e86ef077e234c6c3430592a222a44568957060a34c424088cf10421e4a158c2b122160f6a158c62f07b60ac406f80a1074e02041918b7b0d86057450a8bf3065a318c64085c31d4e243438984ad2266382c10c873504563a8a196c2b10142037c1ed808102ba336c59a8ad9074e1b0c086832d0c5e446c26f908d18d214a42528499083a2a9c64085c3212e17c4804895aa12f1bec5bb87710d0e1adc39b8b1087b70ac48af84df07b6425c6174fd98476065c7ec509781be02841d3843500fa2dec294858d15b2336c0a981190c83190484b80a0a2bf0ac4050915f074e30ba8afcc6322bd0f6e61782b10c8202841d38105021a2dec5848ff50b1a016415483daa22b255c4ad8911121e22b426283bf0cc6234c3b38d8685630ac436282b10d8e32da889c62f0142222c60a89d70b86460a42ec0a1231244542968f4711a62174889895090bb2524454885d1319462622e80a116ee332c47c888b128e3ac27acc4251eb1461624881fea2a7133c2a0507b915a256a158c2b1230a18bc050839b1fe61b0c22e888b1902170c5e2907b0192454a8c3c5790c3d461631780a1073639fc4eb8c150b8645448c1862301923fcc0a651838eca43345bb8f869cff222c05049d78c5e30542e191510c3d0ac64eb86c50561275e15880a107360e84361845d01be02040ae8a1517e612d4389821d02f607640a78a2292331d9c33142b1856232da41ec899107a39fa158c9190246190405083a10736037c25a8ff30e26222c1588c1510c6170c2f88f6123063cf403e8ee91f2228545f9821903c6275a8c1c67d005e2d6408780c90c493d862d38f60a303075c67b81baa2ff2d6430f50979116425a7fac0a10122222c7fa49198d8e446c32080a10736222c1588c150fa614143b485c31b0e366475d8be5123624640ff8758a2fb38f4415517b931e167a8bac027015145ce6518cb09b8b12ac6e28dd4a2b3380c08d8c02a2770eec4928958a2372244050508d8102382a2ffc5ff154d3d367a681d69dbf36c44298c129d5b2c445cd89089cff09743d14ce78c4a093412985c122b1338e03b8cfa98f31b140eb4c379d4e1e4a5d6c06104a52abe267825293a3242c49e482b85be20ac18c47e18f2a1e4a3bac25d063917fe16e8c048b471c9c4ad433f8eb6408c3bc40a181420cfc7be436b8102338a19fc33f014226dc3648aae867f17fc0048aaf13a20dac05089a5136e26f419f86450b46219c0a48c790eea2eb46e987a70aea1e4c04c86810f8a33dc3f68dd105d614622d1caaf13a2168c61b80a10c8a342c3f08d511a9e1c8c2ba45ff99ce2abc2d18c79010217fa63cc9d106d602844d889a5137a0cfc73f8c792276423428c45ff814226f44d884ad067e339c43389d10b460dac4d284e1136e10dc6588ad515a62b5c56c8c931a5229dc66d82bb057a0a1c12b83351b2a0bb4175800f098e00441dc83c103160f5c28c8dd10232054c0708edf0bfe313c0ca8233040e3ab276fc6fb1b3e06541198ead83ca38d4532827111321e6c4a14e3599fe0a3c4e54ce78b460dac09180a1137a2abc4e889a509c226c44db833f18d2339c71a8c37810230da71ac0a10c8a2abc4e8836b0b46342c3f085c31aa2353c74487231dbe053261bc5a3014226f41b58123134a13844d88c6915b2336c0a980eb01c20cfc4db89d115ae29dc5698cc715aa324c256843705760a2461b82bd0df621e412b8687066a377416c879b06ae21447074ce795ae29dc5698cc7108a217c1ab82d9066a095c88d8276955f274471a8eac87b7075c0ee83db032527468b98ce701420cfc5bd85a3136e191443381490eea2abc2e18d0b01021b244e84aaf8292219c19f80a10c8a188c2f8859300c61e9c198879293a30284322917310ce0cfc5bd8149137a26c425680df0b460dac4d284e1136e170c2e08d0b086e149c56a8ad315ae2b645f98c9b14ee336c15d82bd02a60a1c08d87ed1ba20b64175851907da06bc20289d10c4e01943a880990cc5274601e85930b22015c3c98663189e1e54332817b155e084c1148db10f6e0a7c4e88a6e8eeb21e43ba85910c4d45ce05089bd136212b406f85a306d626942709073824633ba673d073067e2dec05088671c6a052460a85c319cd41ce05089bd136212b406f85a306d6269427081230a4e2b6466d815300ce0284322888716cd0dae8ba907306d602844db864522e6374c364833f0ac6158460a8c2f192240ea8bccad714ee0aea8bac0a1137a168c4db836b0872269426f852915ae29dc839917322ea01fc61bc33f014219142fb8d510b8a3abc12b82bd186d)) (q (ReplayFast.packedGroup 6 0xdcc7b984070f960aac02f805504a6400e302817690b7052c1c090031ee62114280885b06e6220c5b58a7d050e130429e841b056e46de12b8332a0fb10ec03e91b70575400e17583810a0213048dc853d1b922c0436389b490b7052c1c084c10a02216c175900290b7216c1c084c10a020dcc7b98d27054a0a8c0078e910f26205470b907c9d2309dc199485b8702130413a83330a0209d48e080271d22349c8df802f09820bac6488369077e1e4c458885a9d230e047488372a3830e042608d94a37f0a941c082d70f7e3bf28dec07f0fb546ee4da8dc8a373286c4d7853e90b744f45fd885aa36f29ec6fa815ca36b138465842b193ae03cc24c815d02b201dc15881f2a193051c86451b38e6e1cec58851b1899e171a8d7c0751b0546b60ef80a1185e1f4c60a8c91066e0ccc8b591ab806204428d3c07500d62b5456c8adb17e6336c655821902b21dc405d87370e761ae46014f69827e3da2891c06b1809446e14488c109d60adc53c8aa2a22f3d6489944038512100a84bc42505122304502504f847e367a81acaa314f23d62804c43505793d8e12b83389e6b1e0434f86a11b3e33541f488f89b1b03ac79a4d4f81ce078c10c4d1380b2003a4bdcc0509b6448a396c5691ba51b8e35e86b102be27d2322cc9317e6380c10c821d03ca078c42e8c05128624f45cd8d1281430284322462f8c420e9e0a38f62860b1d5c3bc415f8e0e1d0437140a18142222c448862f074e0e941ce911b1902057c182464185760af4146825d1825057e88d87d10fba32040508893111619040af872d209d217633b83d319f10e9e050889311162244320862f02be21746a7911b185225ec64087350ffa243488b83a7060a077a1d3c081074e048c26e815b142634a4663823b032a36346e9895111ea402436280289b1b2ddc34386c50d6e40d26a7c85d0c820284449888b0c5e1b0c6148c810102425c0ef904f0b86353c7aa8d8c90bb190436291a70c820284448862f0d8621728d4c02119e1469e32086c3209e02841cd86410742020436180f102ba285c640898f1a9f0284449888b0c82057c6a785c30a9219e42cf8b59230d46960be8cfaa34712544ad51a1919e1e4a889d11312ad467e0d58f46a2272444889519d84b2466e1e382bca31f33e40f58cf0a2371b0c320510d8d6e2c4284ac1a90eb13d3605181709e5f1ae432d48639b321a7c4c646418c5e318c0af88631a9e3052317d095014219041c7839103be0e2c88d815f0c5e219c7a684a901e23cbc65b8c810102170c8864f2395ba3c8a827c62f02be413a84ac6410142077c1c7838b0722425c32088670c5e057c84a9164a2ff15d42fa517b892e2a9a889cb010a8141f66bd83bea08f17146384f4d8c5e057c6e985f71aa2170472187ab0cfe39fc45b8c809cff390c1dd83e3124a255a721c951208e256a320c6410c5e057c82786410c5e057c6a88e258d8630524ebc06d0242056a320c62f02be028472183a5073a137c254864113ae39fc3948e5115a634a44458c810fba353c2e185751c4a002401b802d178a1b1408c8f4d027539fe4eb8e4322fe19024ebce430d8619060af8e7f2226275c5bb8c150d3a353c83e8640a22718bc0af8e7f182a353c2e185631fa22d727d5c08d1f55390e317815f0142390c3949113196e222c6148c810fba02046a785c30aea1524004800b178a053408c90cd02b6187c50b857922f5444e7218b770e521b0c343862f02be028461785891cfe275c8a18c1522261cd43fe8d4f09de16ac2b1918f1afe0e9c2948ad31a52331c36386b92069463e36386a12049390e7218cb722ff18bc0af8e7f19021f743e8872d9a9e170c33c85750012463c330872ca2e33e4c2fa4e438d8618bc0af8e7f182a353c2e185a10cf245fa2b5cafd182515a68b886630ad615a4721800ea12f12ac0789096a21b1bec2fa914f221a19e469d8527023213848ccd0cd0c4945962fa916516b9465e0a4800ea32b330c7285193832a075a371c8ff03ce1b8a8c8c73f024634ea8c7c59522fd30de2e285f50ac219e43318b5916ba1ba430f80d30b1630da8c6c1431ebd462e0338926a31312a40788ceea2e3163c2c890d1a1a21e4a8afc133035209328a5c90111fe2732899c2bd05760a2c8a45121898a198a885c4c512b544160f284e3047144066658d86a0bb1e0c6ac875310f1412e45e88c1053d057e0af86458c8a446c7ab5023a0463782751c0771809387e47d889712a1357e12c8431057931e66d8897312ea357c38c890111821e2c10e818714b1192609082b1823a33ea0afd11b01420ac41d2839d072219240af810902063fbc7518c79111632043ee8cb71c3e0c124bdcc81121a02844458d9917fa332c4768b7712f50c1648685c31f7e2ddc1824e1f8952394470f8ad31936137c2e186230c4a16440308b77209617c447d89150dde40244b881ff0ed622ec4f588f9080a145a7fac721121e254263ccea301420ac41ce83a51fde05a40af86490722037c389888b190232dc7fa8c78a04f1b140d4824d04a607742448d9c98f312a42e1901f0c4640a40308ad517e608740bd8c789feb1c4c01e84a91ca2417456a8bf3043a05ec36281a918f13a8e05082b11fde057c36186c71fe90ac605082b103be3fcc1c784a90716037c31788671d46409c65b90971902170c4868bc506ba) (ReplayFast.packedGroup 6 0x2cc490a52139832481c24c8aa7180a484c59d92158ee21a2439c8b10a427295c5318215016a08e411987390e7a36ea908d20b183236045988b3b166a2fcc6498add1972220c44287ff2422134c270851f154e296410c8af1173a00640c489970cae19dc4e852118a4e12645538af1241f1adc0c44d819b021dc2905c70d0e02359c380870d2416134c906520b8e021c3460c920b0932483655386ab1621482e380870d0a4e2b545698bf31a52084c90586ab1b75482e11b82330e7a02d4601520994aa2b6a903c21719432fcc65052058e7e318a4eac49909a6149c56a8bf313aa085a901c3bf001e119c0598d82a4031ed415c804d0b0d47fe4cd8782a3fb20442df901305d147ee39a823aa3f31d5c3be477f8c721dfa8fbca1d15ba05740ac90e900da01dc8fac11b19f547ce2708e0aa3e3133c7054cd999b20562818d03116d547be16c91ed96c238f418c51e599722f5a431c98d10c623728efc11901e647666fe88849ff30cd442dcc910fb10b26427814a828b140442d814509723d1c16491e5135e14dc29c8ff902721b1c0d589eb04a61bc40ff80d701963dcc30281749ff31b1c28081ab1ff2349c0a5850123b13fe607891df1ff147960a28f470972125442d850123da2c040d581dd0052367c227806702f603c40ae8a1517e6084c0f091e4a3db0b240a2885b0a0247b41c3838d0a6a474c363900b10d62c3a8f6c2c9028a3d1c3638d08a3b337441b989eb1032422a227c501071a1512164c4cd0591102626288f8859305147a389b5059206dc1ee4145889e13340a282c98a0247620a2c063089e14044da8541070e0b2420481450012002c26687eb08ca06e41dd866103fe471e0a582508fd706b41eecc5d0ef9051622784cd089e14044da854100c60e1c164838d10b6051409f854304a22c0406b807d0efa1c9c41c8ecf238e37d41be8b690fd50516204800f028a06a40da825108ca31741dd83dd03fe47ae37b8954a3d3133412951e7899a47628f2cf6913d5475e09f800e9ff3052c4f5444f80c60e1c16486c70a023fe42a08b01089e1bec388814b21a6255c248891713d6198c0e981d10d8618ac2af82a90d0a162c3d287f29fef47543c5444f90b6018c1c3838d05921b1c2808ff90a82110c2278b0101e2052c8698ff70e6a094c12885430352074c0e881e1092212340fd800f1a7e198c00891ef0d8647442b291eb0556044c3c6827f00753fde0a5885b00c60e1c1c682c90d8e14048698ff90a82110c58080f10d863f3c3b8884516762cd450e8cb902ba221403388391f8e2ddc3158ff71712255c2c5848f23d13fe642d8063071a0e1c16486c701e214044ce853b0296434c8f282510e6a43348eb8fcf0ee22114423884b16622cec59a8ff917e6287465c8a2302ba05648ea817b00d601d46098215017630128ebc6c30df61c04388862b0d5a199458889f523da057473691d71bea211c8f38c12a3db157c033806b00ea288c6e98cfb031a02cc08751e5a3be06a40d681e123da39b480a806700ea479451191e11f8d47be4418b6117e608547e782190e6e47ba8f2c88316c2307c5f988390e2247947e782190bc61b5c8f7c4af158947b68ef81ab035206b412081e1029621147fc86c323d628ac8f251eb908a18ac31286270b86162c84591e9855647428f3cb6923a9479641c8711110a08548f1ca5716d54786065802f001d3fe6033815d1bea2da444288390d862ddc7fc8fc6a3bf078436181dd1b3e019c584817b02ba39b406b8a15142e37d48e88bf314ee2da41438213110a0c3c15c51dd80ce07728edd0cd04a147660a58252a38f0a1c078907c8593018c8e38287070e0e3428089af239601f442d80f10a82106c16451d381e201f478d8df516d21aec8e791d523ae304c8d991d2a3af212c73651d5906622128e9c0f11e36336c59a87710d5e1aec84251cd899a09428e4c4cd0ef9471e8e38501135e472c031838d070e216c8e491cd143623d424791d101e23c6c6fa8b690d8a21fc41c85a2a3a321140a5837ca39f211c413887e9b670ff40248db2a39b14044d78540a39711742a051c98a0226bc4a988f50a81471e4d785011856150450d91c591ea24544a951c39bea2da443f49198ec224628e0c8a912a546fe1de83bb001a04fc17b91091ce20dca506cb1f141946e64888d7aa30729b413750cb80ce39b280ec67b116d400e35281b893bb1f9c43647cb80d201cc60242c993ba3c6a031c501237614f46e489af0592052c3e5806304a610243638b01035212346b7c3731ce23dca031c7cb02960b242808dc9135e14f48dd85010d8e2c04221848d06e63dcc73886c300aa018c3028fa08f9714046e489af23761f2c36390ca8f9714040a5825113d614f4204824b10b603c41648dc9135e46ec1dd84650352074c28087cb108a40746e847cba19a1cd47e790150e2218ac154860b23050b262808dc9135e46ec29e86c708b1092e28081390a7a1f2c5fd824b059227aa125c44108b22fec09c850104960b2624682c906e5092e09c82511afa092c6b7805320051f2e2808dc9135e14f409c885b0f9646e46e88819211609444f58409237e0c04865800d1af946fe2048501027237441dd82f708ca181479651b98f96140429e8139080e46e480e508b81ae422a8dcc00d00be27ac129848d17a91f2e280853d0272))))) (q (q (q (ReplayFast.packedGroup 6 0x62c15982b500e201ec4de89b5135221cc21284311f062a5431d8fd49f0706b40d58eb51db6198c1df81fb243d350e6b6853c9313020c04081bf00ce106c51182b500e201ec4c481ad035204cc00780b3180a350c1e0818f1db6198c0fc82510a0a140488689bd136a21cc299884f084a05dc0b78aa70c8e037c080849d203621047c14d438352003c0d581ad08363ad41df81f704a23b6c3ad86831a8621cc47c92098f82236a6a1c425086234aa4c4c083010206fc033841b144626246a1843110e618ec3c187810cfa3d763508f5c9313020c04081bf00ce106c51183ed084a21cc4c49017832619f445c498990e60eec1f083e90a82486c47c898922193e0e7f2831c9a87020c04081bf00ce106c51182b3056a3e0c1dd83b9031e0f841f490170cc606c4350800f221a482403d8071010226a44da89bd152a019c3bb8d4301923f5280bc08100e201ec03386610376016480b871f0dca44346a1c9bd13522a546a15017a02e483c90d89bd152a18ec0bb4a95871a0e642ff884f09de20dc54a8fdaa437151c2a0851b0719483e4da877d0dde25527c1c083010206fc03382b3056a01c403d8f82a02f1d344d4877c9f07106c511817b1832064c33e8f83202e483c32889bd0f05483e31d8fd102e205dc06f838d073217fc42784ef096a0c4c54aca9506a5405e4d48d05202e15142a086510c8e0e6424a871b106a03f418e8c2504353e0e4da88b98c761e0a0dfc2b5010201c403d808300ce106c20e8437085206fc0ee8a23032a05ec45c818d0cfa063c1ed8d2b1f06483631d8a4e9f073064256920d1bc2191c38d88351f05483625684e106f2224c9038ad502321c6c5f986470426480e06f81709a5706ac0d4920299af003c0fe81a89173020c0338a2302f602040ee807100f6408c69583b907c20fa40c588b919ad482631d877a99af26b447c87c10d4e236c3fa8663121e470245cd023095a335c32388b9124e2f1c06f810b06f220dc837831c99af12b4811871b106a22145b08bf31926335c49f8edb0352003c0598c05154e24044d0910d8c761e02811c0a10ca226dc1ed8a4f0f021b943984d2b8106019c5118193005e05ec04081dd00e201ec31d8d2a9f07335c71bd1e311090f764d683dc9ad71c6c41a88850bc6359e5828b689a5722e4527871b106a12b44428cb914a62cdc66bcc19042d293e4d687831c6e1e0245cc1950c8e05c408c88b9124e293c5e38c1911252f1e7c181ad10f1293e27084df0271249e4d09022917326b45274893846634ac63443db8ca226dc3c1430d91f21e9445c42e18ec2144412841bf912606fc214841d056a0204038807b0106019c1ed87110e1a1c048868d6b124e0c3490684a905c211c467885272412084a186c4a901ce0c346028885154e2dac2388cd6924f2f1c06f8926978f12a45e38d6704254436380870d0e22082410392111ad60c4c71e8ad50a4e11cc9064d6b8216249a5e3ca53151a0c4c0859229244d0f6e0df8429083a01c403d808300ce106c1ed910d17e62cc43b886db0d561adc6b581dd144627d40c581a9178e33ea886c07b00e2107421483db037e0acc040808300ce106c907921b09322a9c60281eb0d564432913c38311a1486e8c5921101be02dc6028007154e282c239921d0a4e0e0c5698cc702520d42907c4a92316037c07e8926a31728ac10e43db912606fc214843700e2020c033841b07b612a40ee81ad2316086410b80e71ce5462e5298bf319722b545988883110a2f5c2938771108a25ac41b8b77099e1cd44cb91151b32361c487890d1222252462443db912606fc214841d010201c403d808300ce106c91383832456126455381f315e230141ed8a531972220c44287ff109a2d0c418921b23150f6e059920f01be041c10a800f02f60f6a907c92701d2483c10a522b8836486c9148a2b042d48a65298bf319722b5444188850a4e1ffc42684d1124e07cc4188b42a44f106c85c921d1e2704047895221820e487609d816ea43306a411e800f020e05ba449c1bf0102020c03388932431486e08081072172003a449c41b03ba288c0d4823d23c2224a90cc08300f601c404082b5083a10a40df9219243a488490d522597e6307c10e85df0a960622911c13911a227ac0808107219d488628f84cf014203f49108c8b0ee22cc45f98e3d043248441895221899e1da490fc13b04a14876033808300f601c404082b50566107421481bf2432028490d84a901fa48742ff8313150e2a3c6638a5506a2087410c80bb1ce548761c881390c7a05da657ccaf0ee1486e1ce863d1d5535ae35586b703ba2c440d58d6b154d486638880a08bff0b6c2ff52178b8218c42fb41bf810601ec038841d086e10a40df5215907218c2908c4770182360a34dc4e10e7e1dc45988b3b165e307c5318add1936149c2368aa714b228c46028b9d016e02ec0f880c30476178c0d2869b12ea25c43ff892f1211224e0b8889302dd482e49f8d57951a2e9a0dfd20b01421c440df8b311b0248520dfc0a12422307c5f980a10e22306420d81bf1aae006490b8d29165e36026abcd57133d485e60c82190932147c5538a3115e230140c486550cea06942ef80bf0465485690580a124231adc3889210a42728c458881a50e7208da908cc192425482e60c920b24221adc909d21309a6147c553821717e6) (q (ReplayFast.packedGroup 6 0x33c40d09256a4bb222439f925b81421c446ae51fb89da47ea8fac11f23e93a969248ea511121cfc6ad80a101e61c441e683d3078e496c3b88b3116762ccc5f98a1d132208640f181e724ba047c67d8f3aa4bb05540358cfb11d61a344fa525ba45a32da58bcab1162d495e0c48cf9143e28940f38cff09da08dc11c819f23e948b67528d5b01024924444873f1a020284079871124a62cc459d8bf3143a466c9169256a4b30a1c198525799f61aac35b89f503ce495610c8215079a33c2929c0a1249f1c443b8524b890e146a924cea51ab601d4444873f01422f9e079871117cd46de80e8c14a337047c8a6c06d02a93f0e1f2819293ef0bcc24948899d4a27dc4448cb69d831b9439548899ab63f0c0918889014203cc040815d142e29dc5098cc7142a307c5f986b70d563404388919b0e72196c51491b723fa3b042ef914d0a9e492c62192471a4a08ac10a51fd8006001492851b793ee48da8cdcd5b01421c44079808117cd453616f82dd0bc6177c41f83090a9e45327e1cd5b01421c4407988890102057450a8bf3093a307c71e8d0113ee11741c788651f86210425a85e30632380c519c0c523f9222668089f7134e02843888d5b0736320c4448cb719021aac35b87fd01021174079815d142a284c50b8bf31a52331c53b898f233614fc26785031a0a048c1e091b705160a241468a3315de1e2c922c5870a9a167a519ca33034a29640f28232a36f0d4415c82d9236d466e24a8fdf1ada087410c8e0307da079432d8a59079e466a4fbc6c3134e492435c86ad1a02356c05080f30e220e6c1c79245024628545098a1719b62fcc53b8b35249e01ac03a92510cb6079c10c8215095e39cc16e85b513ed494651489df03c6086410a84af0311493e24e86b90d5a3d646af8a590cb6493639c8770893b079424e524b8a96020407982bd0576384c1458de50429492631a902ca48f0f1c67c524598120e3a912c0f300ee01b44e58b1f143e2be42df9224a483085491fc1e71621407664885c68f5b254c4ab83e70f5a40728c9c841096a4302761c1e11d8542861d286c70d86028c327817902ee344e51181dd019200bc6894d5b9fd64904850863d074a1b1c36180a31ab605e40bb8d29023248fc7e8823b005e464a921c8511b61430619d893f2182250a91cc8452471428631e83a5214149061d2873f240a269c91c4d5b81421c446ad523f8c7a0e9426784ef027a219c79585c7019a3cb291cc63d182d48de3fe8c80907720ec414878a9d8723ec7614eeb88ba151c6cf8a2300a63f5420781bb07c63baa24ec49d043148d622e85449fd70e947f55233843248cc10e522d823603940aa522b8246056a8fdc4e7154d3fae31e90489fb70e6c4d38c0a9b031b0c4dc4a958c7a3c2a543c13b02ed262616c8332868b0d146b64985827a05ba1a2c107020207740d7800e8567490461d41bf8b3a179a073c081037e019c073838d027a05da073c083010206fc7f280e7037e0ad4038807b056626744d18837084a10c444285ff1fb50ace4c480e7109e06fc15982b5010201c403d8083068a1f5636189ae868b220c5b08c931c7a019c3898837096a24fc836831508f23602073c989010206fc15982b500e201ec033841b245a1f54915838d07320d14386870101ce213c7f582dd120f33ec35589f48b3720cc60940e793120d1438087130df6166c04081bf08361f549158399071a48b404182b3056a01c403d806701ce15046829237152a22b44c2895481cf106c24a8f4707da3f8c21885ff246a3fac426884920022d0c57e8c05173207cc2dc80e7120e07a41898a8713ee0d3c5564feba472220a1a2c59b010206fc20d87d524560e641c6922d01060ad4038807b00ce48dc91f8845109e2a542a084951fbe20dc4428b6116d638f46498a63063a0c5449f921501be0d1c1a285ff11f62cdc1f991fb1b312a561cc852d1a0a490c0b880df1fd620dc54a4feb9a0a22b47f5895aa47f48b491f88829fd73fac5bb52439fa249060c58a22a47f02040df841b0faa48ac1cc838d1312020c15982b500e201ec033923905ba0b6c6c0523d90de18542b685f4a4772ddc4ad4d81800e282c6028b6919562dac4f88b6117e648ec55383ef06b20464094817101be1dc46c08229042948ee5b48cab16d627c45b08bf3078e0f0c91d811902760d643b8822b042d48ee0b880df043948e65b589f116c238f41a98355099e04642a08171092a037c18952378d8626228cfc541233e094a91ac8331fb647522cdc081037e106c9158399071a48b44c482b3056a01c403d88390e2203f42cd8d3d107238f460f83170bce0b742a69231980a40022cdc0fd107221fc5b08b631c7a307c18b831d0bce0b7416f84af0a9a166c60285ff18260fd4589521587920f0c4a147d581021f543184a95896a39023eac41b010206fc9188a9501fa2624388922d107248545b0859d0fa948ce1e38c18a463020c033841b03b9485690a8884992b3254442522f8e1e250a549c3591526220a916c081037e106c1d2922b8106151c03381dd1faa48a61f08a229313020c033841b131207727f2c3991e153f6e7f28fda952b0e642a384bd1fa92626041808100ce106c5118989031a2a54907c63b1ebb1e0c7ae87809fab151c2a2847f1f07103c1df4a95810602040df80670836288c4c4802f031a) (ReplayFast.packedGroup 6 0x81c6948eb3164a08e41c084c1135e133c82252bb823e4ae60358d3aa56f1c4c7e752b589760efa959c52725632d9456c52af824621d2956c8831f9e2dac3568fff143a277c08f92ab80d6056a94dc7e310dd3f862608b772022255c2628fe0969b20141734a9f908a0284040890591063f3c5b586b70d561c0450e89f523ea056a271c0f3014203ac07880e101be1cf439f8905108a482c43781230f2a2d3495280812536056c54f8a13142e331c53b835905720aec1f784e3078a09c453481f2a54b18ac2b085f50b8a18347c992a18d8e2c242d74b4d8e7e21bc3f386c30e7e1f9443749058e7e1cf439c873501e6028407580f101c2037c94c86b70d861b144fa8a6923ea33ec0368905153e4a8c9508393167a34145a652a181e6028407080f101d6037c94c876f0d861ce439e86b713ea33ec01e8a6923ea01b44828a9f25464a944eb8a131a52012c95084dd040a08ca951c15b142e37d453b8b6905720aec44283c50f3609c2482c0df01e603c494c80e101d61ce439e86b713ea2c4436286c30ede1cfc39a80a125564a6c48292a2a55733ec036803d01424a944eb92ab142e37d4800898f16d24aa62cf879911094a961bf92a925494aae73589d6a5534a9c9504a9f8f76013454f52a7892a341a952c73f1f714a8e28183811699241639e873901d603849508499094a081435b89f5162247d467d8aa700da13640cf8904a5431cf439c86b713ea2c448fa8cfb00da056c6728a1519b61364269822b17e62b645538217253f0f1c295529b81021cf439c922b142e37d44c78b690b3e1adc588888511061e6480052998e7e1cd461b85c10b8a170c94d8b090fb64a5c94e858d0b12162c007866325321e4a94ec62b0c4e16bc0a48be0a5371cd461b86c716a530de315861f0b1a16242fa8fc70bee158c61b800ea52f02842e085c50b862c2461592970b1a16242c5800f0cc61fcc94cc18d04f94a5e2e28b090b82170c3158627055216bc0a686630ac206c43c988d70d514a560d28232a527087410c81e703c607944fa8187030a07cc70784e906b14a4643281df182d4a3e33a802119f14a3610c823304261c5c6dd800119f11dd64198774a5171d6c3be52898f8a1fd2905c73f10e9127e480849f24163b5a13fc00b04fe044c01d5287a19a189431385cd0b12198a715cf471c554a168668249031e367a941c75f0b9e07e431280dd10b20bf274fc00d0b1a3a7a940c58b055549fe38788410bcd2a1e0518a86a4fb3bbc10c527b81e612b47055279899a1e022b3c8bf0d2e25d213ec56704fa00ea939c6170c3649ca93bc4350a5545ee251917aa4eb10e42945273849a103c1285271849a094420781b8a0e71374839404f832e01bc1458127009d49be1d28176a4db41b476a81f4a4d72b5412b90bca4cb356c1d28a86a4c3156c2df8af715c1444688885bea4b731f449f437b86f62b52376c6ed0c4d48e66cb89b0a0ab0a2c15b47098e7e496c3844ce98952149a54ac429094a1492384c0a11112004439f8a95164a08ec384823119d214a42938cb1083a10a424a8711095230643b8839d020e012459d905513e248e41ac47098e122cec50e8add24a614a4293841d085211b40f947098ee21a3c38486fd162227d49298cdb15b214a4293841d085211b4553525382b2056c072924f80d633ea829ccab249d2a56680888920a62a52781c4bb1e05414e59d8add0a52149c20e842920a548160058c711445414e08c8011001612a424c81f323ea31c41ce81070c7a05ca780c3bb20a526ae7e88170846322244d58231133213846588ce995b632ac54ac73f24a508c644489ab04622a543639260952b08c40508889135610dc2958ad519261c3c674893f10820e743638a9499d333a4902873d0e721cd4050870f111226ac21b852b1e022b54649833b15ae29dc5698d29183e270c11886c70d722c446698b9b15c249bc935926d12160ed49328dbaa4df0284420869aa4db1b0c35c8889014249ac48584d308f608cc08c86250b6217742f1801d0ab549ae36187fd182933a6050870f111226ac21b8ce8a4cb010402482ba998707945888b9b121526ae05089ab133e1c3c39f8cc324c949a67698c071149499e5539149180a03ec18e5265933e222427089ab046214a4293843524c312ac34dc39d152908c644480a1046226ac4cf870f09c21cfc3b88b3b143a298c56e925d0a52149c20e8429086a126c0f991f5164a34ec035869a84630284444843704622664270873f0a522b4c56c8adb1a52336c655925d0ee21c2437e86ad13ea196c8fa823b02b2056c02080e513bd08c644484370142498439c873d24ca08c42948ad919b649748fa913ea4cb028444486b91622196c9328ad919b605640ad80e500d649744ef52659962375426c84d324c7129c553526181421c3c44487711676287456e8cb11baa136426984a7154e07cc92e91f51a760564035925f81ca301292ec07501de0572925c1951b3d492603e922aa35b37242a3840524953a9612e883f062d22269248889245a356c091838f0c6a1ae48244889a45a222439f8d5b014203cc3888ea52492048c1c7877110ce18d45988c1717e626cc10e84b5092a46b2924c8890e7e356c05080f319bb1c4466e4ea5a492222439f8d011ab63a9492e925783122bc48fd8a2523ea08ec11c81e303ca))) (q (q (ReplayFast.packedGroup 6 0x117404082eb245643cc7ac4b25964a0b645a483bf05d6121c09184e916ba36541c9828906a22a6c530823307f206540cc87351612356429d81dc96bb13a416c8257063e14f420d8b5d08b20a241a88fd3056d2d76274863f033208cc52f8a5d153228e41ab81cd108a019c5b34b4987762b445a483811b2a095c13c83e507b2003c5ae8d5d00fa358621181cd1fd228ea6aec09114452fee4d4853e96bb06540cc8091189d2d2631f82d902460c0c2748289103e0d442fb85f515361c8c2b18a61001e08cc0ca819901224092592c2d901a60bb406d82f1024613a41df8ad105120d4454d8df514c208e439a81db0c7e17dc6cd887895a30e4c59e43e78e4e26d48088957091e0efc1f388b3116236541c08e950016036c2fb85f90aea18fa3d5c49507da138c39389b5089213c6808895700723a5400580db0bee17e431f87ab1d1500e64da872720220cdc19c80390725138e25084b3154d11261c08727136a36548088ad100730abc01c862d1ba5012e07580f101c203cc06f804b09e2112424a84e306fe3c0c68387d7077e00f41f68c0516ba2b2624c84a5154d138e22482050422138c5648d5d1b4d1126271844902462b2426e852715a62b6c6948cab0472081c3b84ac9824603cc05080f109e2012c27180df0726130419b82d91e66213c2778357153629846558bfb0471112607980f109e2012c06f837f1592112442284f109c603cc05080eb01e20384592811f255e21b44e584e10f2a2d5c2938ad315b2326c65c8973110220044214b25969213842938adb14c232ac5928bfb840e3f2a5a4c449009603c4278837f01be3c0c3eb83bf1a4e21c44358277066a0bb45a48bfb05ae46f4223444981be03c402584f101e60dfc3eb84e301d62d7422484cf0a12149c5698adb1a5232ac7e5870d040e1c04592823723ea1a3c4fa47d784e6130c6ca444981e6028406f80f1009613c45ae837f1e060a841df81191a4e0dd41768c9116922fec3eb84490d8e111a3ebc2d70fb61f5c13a82770fe2003c3e0900c97f7138c0ad8d3b1426336c1038d2915b208d42958195083607140ee4b5d86fe2b262608e7c89e3138c07984f1014220bc54fc713197913c607980a109c61c4c3b88b3519722cec5318a1d1662324c07580e109e2048c882815b153e22044279001109221346028b4300822e6411a81e7040a242c49f4a9f81be03cc07080eb0142138c27881230e261dc459d8a1d02b62a7c0338a63220a2cc4649882317f6213c800884d180a2d0c4eb8041173218ac11a823b16de079c10284e916ba242c0f98ac916a52fee95b80a0953f028438988451f9d13c607980a109c61c4c2788fce9247208c8bb48b7904621ea278c04b01e20dfc07984e30e261dc459d8a631662324c07580e101be211445b89230a062a7c08c8b3d1dfa34746b08bfb077e1ec427888d9159640345638d07092a201a77ec37f0546349c6b68d069ac30dfc4228f211a3a0bb46488bfb0f2609dc16b8b49813e1b146b144f18a063bf41528d1d077e0fb446c8419032a13c254fc37f16910fe611c83f90469248e389877116762b745988c9317e612b4634852b09b2134c54f81f312460f1c0f38216953f1c4c3b88845167628748fa8cfb02b601b454f48078ffe201a54fc62b16724592491cb9903e60f2490a893d0ffe242a45bc0f30142138c389877116762b7407580e1108e212c3c589df06f2047c079884509c61c4c3b88b3b143a012c07880df116e056a1b3c27505ae0d9c19a48b7823e0dfc38987711676298c033806d008218ac11d84cf167a2dbc150404b89c603cc05080eb01e2038406f8a9f00961c4c95b877116762cd450e8a7d197222dc62b8d612576272c4ef8a65054e211c425878a854f0e040508c570a0642940338081110a1ffc3c587b10c562dbc8b285c71ba20a9c2e085c50b860bac155800f124610542b189950c1616ba852c5030702056c08c8dd1050e39fe15d82b9078a09c26b0d001224648aa62bc82f110924164d18503070214fc24a8d6d11a6263447c88fb112e24f245bc7130ee22cec56e84ad18d214ac26c84d308522a9c0f98c0523ea4ae2025c0f301e22a7c05084e301d6038406f8905255a012c42786c30c563f1c5c9866118ae271c2708cb115b632ac7e586fb210e165c73f8e430ac222da62bcfc709820e047818d951d061b1c580865d0c562c242c485af253a158c7e18c568097241407980f1153e037c363804b0c563f1c2c487630c3e171494b8b0925392d6e214852a920b42940798a9f01be012c3158fc70b121d8c5a9861e809703cc05084e301d603c40708081120a2d6c08f815b1a76284c50b8df50e1a081c38086ab1a52263c5b4823513ea22140258b230ffe4b144214b5b8142020448289cb163e277c5ab8b5b257a2cec59a8a1d197248ac44287ff1ac2210a95ec7710d563ffa852c0f3153e028427180eb01c2037c9608847109e212c96192bd023e429400389df15d21e2c954c6ab1ffe161c3b88b3519722bcc95452c58f32167a961c08116a618ac7e385f50b12158c8cbc623231a465a960c0f30142138c06f92c1257a02044f086fb1f9d4b060798a9f0142138c07580df02a22414852c62b214a30aa95fcd7918552a7e07980e101d602842718845255a2a7c7e780df0df6278295ec0f109c6037c0ad8d3b1426) (ReplayFast.packedGroup 6 0x225683589e88dc718fc7c68b9510f216247e488190fb50a7614e80f30142012c72e89a8853b037c07980f1009600e447280e101d6081414e89a909de2dac53181230142213c4f88359050e1b8c1ab82d916c626445b088730c7e0e4c01c87db066e35b41f687fd1926354437d88790d0e22540cb86c11fd12256119823b03ce07946f38dc11cbd1b8e1c9837708b20b5c51182751f861c8c7c6429d824602841c980391efa21cc4d484ef109e22545498883163e001c67d828716c22dac53f8a6f143a27c4915835700ce01fc22c82d704ee1fc43d8829d076a0b9c40886e298d7234c6468d87102a31aa278c28705ad00e639389b5098213c401c4e35832e16060bf81cc809f1e2c60989df15da16040274b5d8ac617ca54cc63f20b92396079804b16ba03cc0508a97040a03ac07880e115322d845b58b5f1926298c53e8c9b237a1e1c41188fd108e41ac83a893b113a3b8445f88e513ea493c71a4ee192da25bc3a18fa49c6b0aec15e827114ca38d44e58cd309ce047c0248ee0a37b2a645b58a1d16c203cc54b804b01d6038406f924b23793fa658f89df15f23fa432d51bd82b648ac08f91f5163e2be42dd815f255a1b8c841c62d237a2c242e28e8b210621b2956c6c122ed4a5e316858910f230c45b3524b81e62a5c02580df00ce02048dec63f1a36162443c8da69a3718fc0508fa116cd2a6607980a122a6346c035807d1531454e411884710f9346e07980a1152e03ac0708d1b163e277c6028cfb15f216ec54c843b0d82454c3c5884b117a21f48de86b511d627d4494889d0e82057c8fd8bb112e546f65c2815f22ef1ad44fa515381e6315c050504b94ee264415d904b11d52a6607980e101e203ac0508a99009618b406f9153105e21f4422884f1d162c245b3515381e6038407580a113be448e3c590a59096220a68dc0f301c203c40758a970096037c68d50458ac602742d74fe98b76057a7d2cb1123f53cd61388a6d0f153a5658485af0b161fca745c62d02862eba6d3cb950ef5346e08f80a1153218b462b888302b62114425884f142a304c5d78b6715fa050c2dd8b0902be2e363608b498d6a2c4254cc0a10102315c441884b108e1e2c6098a6d13be2b9408f81db2546285c026898f0b3e19a42ae4a9781e6012c4edc8731ef91f8605088451096211c31286271826170c2c787e084f309e400749698c423e4c31347ef8c7e2e523d1c63f10e611743c18f3510f117f61c082eb18bd14fe5618e0f14ca39fa1f3c82313b509ee4398ef6840b012c07980eb01e2037c24a8205041609ec08f87a300d2065c54b8a9907020f9c28189a90a7e106c0e68d1b14750f9e24a8a990072128425980a1032e01a408f83e710e610ec3f781cd19fe07cc51d8a3514ca32e453c8d29052608cc11a896b10f90f9e24a8a9900720e040cb8069023e0f9c1198235099e139c276874312d21d0429f841b039a28f45c69045089337044754039889200e21f3c069023e17f201cc3e700712a660508069023e2a640cb8069023e49245098a171a5228e40e6841b046612548a94a9784f6037c07980f101d6012c10287a3032e01a408f803d041612541c98a971692056a6b0cf8d10f216246accfc917f71f9c4374a99832e26d443989a9096613bc427823314be29745308a9914722edc1ac81cd052a1b0447386b5229625ba5a4ca13142e34a451c8233039a133c277841b17f52a5e1c98d068f572cfc0ad47a3807a12543d183931a0e0e4c22c8547135214f40508d5d0f5622560368fa48f570ddc0ee840f0a36121c19b47a39efa01ac08f803d092a02844da88731352128425987ef19fe29640f98a6515c21e8c16c87ab14be22546ae828b06aa27c454b8b6b14ee0a4c43e489587020bb4175800f160214f42678e9d0466062c92547ab80d600f40508cdb197229e40ed863f052621f4423884b109e1e2c1768c910f2a003c58487930ac61f0c2d74293905e208c73f829316851e8e0508873135226d4035811f0f56297c3d18a79105e0cdc73f828b07011eae08f806b0f560284119804925451eae4d484ef0f551e8e0508a5b14be336c65c81db10fa211c425884f16860e0444c8c5f04ae1e8c33485588fdf067c147842509da230455583f994c208ca13dc205092a012c07980eb01e2038406f8b1f180a29fc13d80390942138c44a83f90f5510061c0845904e63a7429e43f9892a00e409184e91aba358454d8cc7153237d45308b5f176a08cc1fc84010e6a2d240ed87ef1ab224bc4b789a89ac313a4592835705120ff41ff82e707261164119880f0a8e29844d48bb712dd225607080eb180a037c07980f10096125413d803909c6128458f8a7f040a066444a812309d208cc52f8a99164a0a245a4c393066d2c961a8835910160b9a44ac0df01e2125413d87ab87020cda13dc0df01e603c402580e101d630143d589df0416081424a83e704f6138a3f7c87d014109ee1f380a1164a2d243f78895070232441758ef51b2a0efc439825704e609ec21280810f260af43d88a7716c6315c44188850ffe1e2a44ac2d9024613a46ae8d2f01020e4c59e88950a793576050884f16bb26a47be47ef80fe06645ae812309d21fbc9154b5d80fe0e041758d95077e095c6b082729693106c5a4807f0332073451d8cdb24560e041758d9507b20efa5a4c4591602)) (q (ReplayFast.packedGroup 6 0x3542de8bab171e2dac5698cc715aa18fc14c8c050f5e02442c68d1b16ce1f6c7c6884510fa1ff4434872710f220bc3438c131fd222f444d88ea8f5f2c7c53f863f172a02843d786fb0e4e21e425686870b12411400785c51ad217d430f81190286158442284dd10de0d5c4918fe905ce226c877429981e602840a880df01c203c4075804b01560f5406a863f172a16f45d58ad3198e34a401e811f0f5e1bec3938879095a1a1c2c49045001e17146b485f50c3e050c2b0884509ba0d6414a886f0092248c925823303ca0a623d7c63f18622f7c5b343d581aa18fc1ea45bd8c7e2b741eac3d5086e0ddc2ac87db10d235441bc872687ab14ac29484ad09c21c9c4cd8fcc8157054407580e108720f545b580ab15ba16f42958cfb041601a42ddc19703990f560a880f30096037c07080f101d603541ea80670b751b8e44180a08b77028450385598c7e2d9a1eac15101be03cc07080f101d6012c1ea43f989a613640f943d581aa18fc050888511061ffc1ea83f9105e1c9c6d343f998262d0c6028d350b790f56422863f0142212c426905d16ce2ebc745899b0232027c256815b1946375206ac6c90142035439383f90ab22bd45b58883110a21141ea87ff0b7600f408f815b142e336c53b8ad90b7a2bac59188430f321e6c2cf85790afa18b48c68bdf2402003c13a82e48b7b43ac55290e88b771ffc4e5800716ae2ba442187850f3215b62cf86b10b0d156650e8add02b6047c8fa8c050ab10fe606a806d180a33ec1fc8b6b15ba156687490eb15910fe604080670e4e028444183d506fe0b943eb8f0304ea0efc223862d1ba617dc3d785c50d02003c0d78c4e87ab1c9c050884f0c5a47fa172c37f0fae3c0c1df8d27088e0b5a06ac0a1095a0b9411680d507aa0dfc1fc806700da277c67d90e915b232e4442882f1046365419a878b09020bb464887b1098e1e4c70883e105461e9c61143f981420b9425683d506fe08b406a83f915b243a48fa8cfb02b600f46fa8b69110a20bc4118d95066a2d0c24082ed19221ec42638d63001e1e4c1f0856d00750fe6050822d19b632e4579815b110a046408f92af0c5a20bc78789cb0af22b842cf86bd0ab90f5621b8dd501022b5c56c8a7719b632e415d81db18ae220c44287b7023e0f9a06ac4ad04ae035421b8dd5010230e2116c4ad09c20de456c8cb9110622148a9884b105e304c602811f00da339206ac37f04ea09cc13b850910e208b400782ed01aa0dd43d78d27057e0b0432e86810376313a116c50910e20a841bf805b19220bac3c983bf11b2111c80640d584e6142413b8871054209d411680d503261c8c2fc42e5895a048c26e8c6919ca2b640368cb9053b3014134c883110a20bc800422d84e609dc284837f10e20bb41ba82bf0582288a0a8c04b01e6028407880df007223941c9829d1dfa2a5c9568151041a08b4297826904ee09b619283750f7e1fc2134c4591dfa0e4c16b8d6305da2f0a116c4590726100462f90ff05ad083622c8efd072618fc1bb82d71cfa077451182751ada06cc7e1868110f2374a102c7070e322c420a8ca970d6a2a5c360826900964ab44d480eb01c209b43a081e702a2301408f81970469054606f80f301e2012c01c92ad135209b447f81e70e8208341348a97040a03ac0708151032e066458f8af9045a08e427391fb1bde227452a8ba9127908b647f81e70e8202842c0822d176225cc423884b0b76304c55a8b9f2259054602592ad13522a5c1028237046a139c8fd8151084e05fc4ec426d841a09a402592ad13522a5c14e80df01e603c401c88e5040a028407580e1181e2c444fa91f519f601a42ac826d1756295c0558217039a0794213426d93ea33ec5888a8314d6303c49182e507f2109c0e68a3d07aa13b48fd8ddd1b8220bc13689fa8ab308040bf91fb0465109e2138433154d0f560558a3d12460f546ee8943127e23042138aab11320a6c6fb43d5905e304c42583d4841b09a402592ad135203cc05080df01e200e454b88e5040a03ac0708707040e08346078b1113ea29ac8fa8cfb13d208d403484ed12ce139c8fd8dc10866073451b8c93140224ec417826c84d3012c95689a901e6028406f80f100722a5c14e88e5040a03ac0708a5b14ba324c51c86c10b0215643a08c0f13ea09a467d882311fa248c034893b041a23a40e645819926028408f91f51fd227d438389228ab303cc07080eb040a037c078804b00722a5c3608a61176e296c64992ad1352028414e88e50b7a09a4411884711fa25b4471893a84d3297451c8c0f1622334c4fa8a8315c233ec172806907f209a455384330b0109a65358a6101420ec427688c1084e2aac14d826918261b2441788990ab22c322deca61176e297c66d8a5b192626a405080391dfa0e4c32b88ff0e0e057c491912d167a3a743718db109da16f2371c84506ea056c03f86e28b7b36c44b685bd09ce22f403481971cbd4ab607980df01e2012c01c88e5053a403a927c1970475492e4178ba0a37b2e9c7d2ccb91101397e3c58c1314b22c44219817f03ce27621fcc4e703ca0fe47c24def8446065c60787071bdd0a661ab835905ce29fc5908299163d0f565c78bb91b621d045888daf14d625bc136892912020f5421388ea853b012c079829d1ef9379e3a1819b12ea258411d49e98e0e081c38c8c0f0465) (ReplayFast.packedGroup 6 0x284c694823b0336065c0cc82391936331c50a8c1f1a5e02c41ac8477051a068c2ec86d50dc225dc40181f10bc62a0c5a6480381de30145c086c91195176611c81a308ee08ec0cd81972322310c54182e7100a012c2f041a388ee1b7c4fd40b1824602c40728a9b06ad031642c80c500fe2cf4091804b19ba056466d8ad90bb22cf405081230096056466d8ad919ba18e40d1871b1ca23dfa0d1cb3d19ba18e442c80c500da01dc09180a1009605645098d2909de01fc50a8bf3183e336c56c8a0713d208e40f18cfb144a08ec71e821d100619540d192571c2648cc90085211ae6364c7bf480380962cf405088590246056450a8bf3043a284c69484ef0472078c5038c1f00da01fc03b8fc11bca061c2f385df100648924f4c0a10e8645042ec821903c637944ef85e70bbe2bfc94a45d9892a0ff41bc84a9052b26c46b940c5967a028442c84ef0246012c66e815b142a284c5f98d29140e03141da83b303ca44143a18295251a125424c83fd937a0e847a542958d9230a2112c71703020852062c12309de2cf4050885902b6284c6948a07142e331c50a8c1f17e6337402591ff018a0ff43a18225046606648c88aa6844b1d0c39a8639014213bc0f18225252e2a9c4f485d90a9a379414a89ed06b215fc4288c128bb302842ec85e693d3028437d871b13621de21fec2390476078c0cc819b06174a5c55340c5967a337431c91ff024613bc050885902b6284c6948a0719b62b6450b8cc7142a307c5f9804b13d2031411c823b03c6068c0cf83fd252e310c1ac83511506214442982e71826478c41f85e70df61e0a062c0a113d213bc50387350e8645048c3822507fa086410a8351251e179c2ef830b018a27ea8c3c0a113d213bc503823303c6461c2f185e70a9637944fa829515f60d6442885bea30f02840f19297150617646f2928f052a08741a8830b1649176605085df100617628a0c63901421c6c4d88f7f19d235ca2ecc639014216c42df85d915f2450414a835913da21148c3514195662c7c8a086bd043a273c4db830f1ae54a5e57e8b110e2e152c2f385df252b200c2df49e989de281c5538a5903e62bf45188a8113d21d0c58887170a96179c2ef88030b7e00140f1929493d313bc50382390476078c4f48359164a214442985bf0f16492e2a6883f0bc127a602489e8a3ff13bc59e8cdd0246056c66d8ad9240247fc6b95209874238b2900c9b7137a10b429451ff967a3374091815b19b62b6427791e31c5a33a41d051e3a31226f28c9c26507a2458a0f8c1f123231afc58841f183e21b5436f8c050a9e177a759cb3d01422164091815b19b62b645098d2909de222439f91911d6614a4293823b0d6e1aac37e846d07860fcc4e6512d980a2a0a87fcb1f1c1e29fc59250ef8e36210449f505f8e36464a82ec71b04393c7e257831c90b3012c091815919b62b6459e8cdd09de3c7c3258c2f196e30546588859137a0e6c60b4f1f9e3e1d0c09184ef009605645098d29140e336c56c8a1714ee331c50a8c1f1c7a337459e80a1205230bc65b8c150ffa4174429905f18262c4438b86690bce21047bb505f907e097482f505d9b220d5c1ac8d8f05ba0a2c8a4905d107e417e87f831ca0bb0a34707878b00ea357c52c4f1f8246012c0ac905d21de417c0918a131a5213bc11c81e3220a08ec5038a171936331c50a8e3d19ba012c59e80a1185e32dc60a87fd1e3e214c7bb8a13193628546498e3d0e360cec4208ed320d644c278fcd9106b225d4024828d22923c7c41f8e0f1b5e01d40c28553139d417e59e8cdd20ba417a877ccdd20ba43bc87fc4b51eed43be59e8cdd20bf26f41cd8f7aa0bb048c025815909de336c56c8b3d1afe14a266ec04b167a0284091873f19b940ee9248d03886a340a809c8bf0e8625d2808c8310f154036419887ca00f019c5114e8b96d6220a73ec28b0512383c6028cfb03e62a0c21882e7225620cc53b8b6310f9397e02581529c8f2da472e4def95b232e472e4de78c7e3d5a54dca9b1bea056214bc42718260a5c3dc8aa7113a23aa6e0c58d16f64a5a6d3c727136a404269ac84f1bfd30c64128c12981f01f463b4bb78ab6177a5d7c62d0ef12e7e0c0817f13992e563bc8eb90abe30ac5abc5c30be12cf6025884f024637fa591c3b9031e32d2586c54d0bb92aae20892088f5f1ebc4404aa591022a5e6fd815694c322046b385e694bb478c10e4a379f4a2ed2503c1e70e8208e2500c8bf1bcd27f60c28717042927ee40882e7202616fa058c0b9018202c40ac49e98d1e06923d7c97519362d7a287cfcb109e391a196c9ad065a143a2fcc885106240022d4c8dd132908b653e82b882a3037c4f040ab8bee16a42fc404b815603cc0a8804b01d6038406f822d0f5d276619a8d9505d6131a116c0a10b7a08b447245bd8c5a16f2472c62d124d236624a90ac90871e3c3c887f48f5f02ac0798151009603c406f8c7718561f8c31f80a10b8617d42b185ab16ce21b440c83ad207516f639389ad200e17da1eacc69053332944404087939627f404340d58fb60dfc648833504e60b0c28483748157037c07980e101e203ac025815101560f545698cc715aa2fcc06a85bd17560a644218c050f5e106c21b8421085a02447c68ac918321bec43c82170362417a421c0f30142054406f80e101e203ac02580ab07aa)))) (q (q (ReplayFast.packedGroup 6 0x116477e820d05ae0cbc2005085969a11641b78ef31a5e0e1c7e089fb144605ec4da88350e36421429e84951ada08746938a5305ae32e4192887b108a0dd2842c4591de63a7429790499c2e1f6a4fdc4591de626d41c3826d1dfa349c41a8d6d13f61004706c365066509b61c3845905ae09cc13b84011d3a09b25a6c45906de3bcc1c38d6305da383429e8d6d1a4e2d32706cd6305da0e1c74e852f1c1915b65768c050a9e15b2697c88913790dbe1c3836f111229764de8e2c86df0e1c22c8d2f0a8a29744da836f1c7a2d845544d2f94ba0dbc71e8b611a5e2efc55489b49a5f116474e84fb1e8e0f8441b8d2f14453f0643985470a8a3bac1f08e9c94bb0dbc71e8b61151e32ac1c38a5d15523d2e4d78f2894bb0e1c5548f511f96473c35c86ad110a20cc441884b210a304a1b7c38708b20dbc2818f330a7a151441b8495135234bc3898a23110a05ec52e458197e608721b7c38708b20dbc29e8545092a3d2c43989b5106e0c7418c82d91a5e288c0bd8b41110a00545b08b6b16be2fcc6498a1d19360874109906b02b21c6c05d8227023216042e3884520253d2e1c3845906de151429e84950e7e3d2c4df8e331e8e349c16b8257063a0c4c419882705b236ec84f83729e970e1c2a2853d092a26bc41b831905b23e5408c85c71d6735e43ec436f870e116474e836f107220dc79489b5135e38cc75982a305ae0f945114eb39c66288c1f2818b05ae003c1b886c30b8a18ac8a8918c9b77336c6fa8b3516d23f2c44187010e1a1ab44258d7486df0e1c1b78f29136a26bc4428b6b16d2287465581591f96046436187e70fb61c44436862b0b86364e8a8862286df3a741c38459096a0c7412b8b4100ce0b5c151837106de288c0bd818f0316003c4428b6117e60874389871b0c5a3ae484d4d2f80ce2d02692c25705ad2d360a183729617212c6094a9b8c5a1dea516c847182527ee77a89bd070214f420d845916020204175888516d6287453e8157057604641438372868703bc1a149ef8c661d442c48fa10b2e2f62428c9bd10a127b62d68780939f366c33149778102019c07a86330e36179c2a485af200a16348c0893582f612d410e466f8bc2178c337855a86d733ac65842e381ea068c1b58231136e26c44de8639086e12ac42084e10a4236ac6778ad515a601d4035811b1c7a324c64d8b1f06320c7453f82e322920ba4460880b11fa25ba171c84112020b8c49f893b0df61c0c4f7877b0e6a25c21b5c1a310ce0dac444863903dd0dae07a89351c7a25dc1b5825d107e12a418e4977926a2fcc27080f50766125c4e7897715b2336c0ac925d1e3647d4512849d03ca1c5c0c48212939f125c07a808123e524d650a893501023b3a1b5ce3d06d524d62708ad512ed21862a6825d107e2c2c2f3831d112e1bec49a91a290a3192c43081ee86d7068c433836b0c6a07bc27080f510a2057466d8ad912ef32c465b485186d621445c781a310ce18d40f784e1231212a40358075034603d408d91f5180a272c5b88a8315c225dc65b8437182a1ff460982e9117a0c4c47582590cd6229a4bbc4a91926307c38d88410bce250c42cc6730ab521460d188670c6a07bc270880595ba33a21b5c36b010203d4444873f19fa13848468dab0d6e1aac37e84a3083a27321b5c1a310ce18e40f784e101ea02040d188670c7207bc0ae8cdb15b20dac08d811f095227a4290841d076e45249338a7f062620b4174436b81ea02040d188670c7207bc0ae8a131a520dac2548d1e88d73ae43bc436b983e2fcc214841d04c62a9a0f7c38f182d068e09184ef167a028442c80c50102056c7598a151426285c5f98e3d183e34a46638a7703de068c07a880506d63644144885110a60ae412e846a900b028427782db100a363a1b5cb3d10b203140408eb30142048c27781ef034603d40ad8a131a52285460f8e3d17e60dac16e8d2f100b21444298ea512ed0dae1b58735167a216406280811d6618e409184ef03de1e021b5cb3d10b203140408eb30142048c27781ef034603d40ad8a17131e29dc5098d29142a307c5f98239100a214442989770a9a0974925859f057201341b5497788d60282402c4ef024621640628081167a02840ad8a131a5208e475981ef034603d46638a15183e2fcc697835905be0a2c146914906d6492c235c26318250dae60f8bf30dbe16fc1318af9154e304c58f854d030600920f7c9b706d626f20d1c859018a020459e80a10246056c66d8ad9142e26445098cc71a5228546498c1f17e63acc27781a30096281c1318a8303de20140028d250516232c59283b308d611dc94641ef89de07ba402c4ef0142098c5418a070c722014465897703ca2a9c4e789e907363dfc824871b1bda227421886bd1a6127a62148520939f12942718f7e92ef08cc0d28dbb145a27f400348cb876a0a24592480589de078c11c88038e6a1e02131ca0703de4a5c58881e30e2e07c6336821483df1d0c347823a83472cf442c80c501023acc31c84ef20761b241cd9048816321640628081167a0284091815b142e263c53b8a131a52285460f84ef047208ec0cc8197033602c4428885304c6068c07281ef03e22a9c60985d9885e098415e42638336065c04080ef0a9e07c460982630382273a0d1cc0513be304c5779244816313bc0918859018a020459e80a102b6) (q (ReplayFast.packedGroup 6 0x64c304888d8c5a2f1a304c08100fe019c5118035035206ac16287bf055a0b5c4458845099a20d443f8b6b15ba37fc12886090ef6223493c4dff899e31a427b488d8102019c03f81a903560b143df82ad05ae222c41a80f30e36211443f8b61183e178c2d8887724ae13343bb8621023203cc422808100ce0ab416b8dff1119495e3e485949a571efc19e457180ce01fc2b78877099a317492b81ab077e245c2b88cd9936a325a48bc9ad0ef915c603f84cd00ce15bc43b877f24ae0b1462e884500da01dc4418b6b15ba43e42b8866314461df40c68543085a34aa2b8c07f24ae06ac1df84cd00ce15bc43b877f18ba2114162806d00ee197c0fd891719b21be42e085cd0c2a15c4170878d0679495e03f80670ade0772926c4cd1d6a3dfc304825299b3220c5b58a1d15ba43e466c862d01e642cc922c4a50561336687c87791336150c26f842d0a4e0ac42e085f090ef06b40ee456f908a1334040807f00ce106c223845908be0efc2b781190c12186c45781d702f6238493c86fb19b212b462e899b0d521f1c43b4cd98a562b5456c8bf31972087407986e2915f106c0d688e118ba21e425680f319b115be266807f215e0744162807f0102116442284cd00ce075c31482510a1615bc22f8459083621146cb8ad9197239e493c89c1110d18a60d6841b099a07842b784ad0a562b5456c8bf3197239e447086fb10f203cc10c456f88361fac2a1c99b1362137c1b8c883194a14a2162c4cd00fe0204033814b06e21434869825304a206ac0d483bf0a8612340fd800f0cc60634511841b08b20b14422886710da15bc4418b6b15ba365c62e88af0d090b162e382c506f90dc603f808100ce114c0ee84cd00fe019c04081ad03524914229814b1446433c1f2818f1882198c31481f906e20942922c07f035a020422980671446433c0c785cf0cc50dc61b8836305ad433e51181dd0316433a912c421226d338e0ac815d007e338a2cdcb3b166a287465c91cf214a475460980f10b3548065318a1d023e056c020823a8b371b1c2cd815902ba031401f811b12c301d4602459b83461384912859b16622cec59a8e3d143a2b7465c815921d6149c8e7811b092e128c0f98a59150247d41748015062e20cc891459ba44a1384363873f1f961ab435c92452402056465c803f239e25842948ad31a52326c2cd8b11249a25d442591d5182549368e791d51b5d166e8e786b90e7e1b4c36a897312e2212c46088852426166a4b0d2011972473c270842111ce221444188331096304c5188b11034a1b4c36a897112c208da900c4e1176a4802922c4e11426336c64d920195b243ac2938529092e128c4739201154d4896270873f02ba36ac7058a1319b61084216849719362cd45538fcb0d5a1ae4473920196221b4c4b8485191122142368c6d10dbe08528ffc11f00d20552798c27304ee3a7479851e382b2057403991f496bb18ac0a1860f16ba003a8d1c07f1681461e25a8b47106e1c4c1b789350d5a1ae44fa908502b247d4114801504324506612831ca10b20dc59f4f959812336c6fa8b3516d20dbc35686b91e972c44134456b9da216fc2aa856a8b5319843ae85a89e6321b41504efd8e1a1c0437f4ef38f16230452c4ed985d22a143c54ecb8ee21ae438089f49b7737d45b491cf110a20cc6dd4d47981228546fa8bf31c7a324c5b4832e9617002400681109457385c3ec4981910a220c4198b0a926b1c4c3b8432f906e12d46a3884d1101067e469898101ab3d1c4a940c588b2035409180c5065e28ac4d1819f181237d45b489350e6a1d743b1866316463b2c68288f90a82234c7ca8f469d97198c22c8dc30d063cc416a8a229b873b2c3314935818a268c22c821f1ea21f6448689351a0a14b46aec8ad12a52cae03080590c5124d64d1854118d63d1a10fcaa91111067e06a80c51456268c091832f08b2302450a8a131bea2fcc60f8d2916d235743be86fb033e2cac49a821e9657268c22c865d1656332c7a182d5061a23e41f48a22833f11647a88727074220e40cf887e9abb035406287569783317433e821e969b1d5c3c04a2b81aa031451589a902460cbc22c8c09142a2fcc71e8c1f169a02841d08c2f1e66151425a871b1082341418e821d0bce37b41e0801f0cea09bc513ca2703112d3606a8123018a0cbc6048df516d228ac5a6419f9eee1d5c42688491aba21144d486fb18ba3f5c24e85e70bc61a1c2a0854f0a96153468290010f162d0c1e08b1124a207cc0cf8ed8969b220c5eb8d5c9457035409180c5065e22246048cdb1bea2cd45b486ad0d721bfc4fdc7390e021dc237fcb11110a20cc200d00111050dbe37f924c865f11641c28fb9133a26a40ac8a1517e60cbc24a8713043a38cc515432f870a26a47dc839308b214f468284ff04e609b671981dd05ae017c106c7c50559035622c838706de3bcc10680d500ce358c176826d1f723d2c20083871ada14bc3898d271f960dcc59d81191b8509b606a83770d86083206ac20d08b20dbc7798d2f070e0354197826d1a4e0b0c6b68e0d0a790cbe1b78459041a0e1c7dc8f4b0fb2288c648817b065e10062008332865f12543898bc11f95035663b84591de60e1c06a853d0802383416b40d5870e35b42608d27137e0b5c13b832f10e20352106c45906de3bcc69783871f822d344fd9085070e) (ReplayFast.packedGroup 6 0x2d7c64d8b6119262fcc28d838d073211747ae8fc10cbe32d447c8cd5112e1a0c33f8dc31446367c207816d02d215046e98495245d32d67e0845d1eba24d439f88cf11a61fd465a84b50e261e9c0bd867d043a03f46fe4fc188ba3d7418689350e7e234c65a8fc11d793d7632e830d1176332c39f84ef109e25d2776c1dd02da1e026adc51b056611747768f5d061a3af420b8ebd1ab63f060c9800903753d7622e851b1dda2f0445c4eed8cba0c343538ebc9ab7288c6cf8cb502da19747ae451b88ba0ee428d854107c60f84776475388ba028c511451b87820ee41dd82b3071a0e941cf839908ba146c7e0816d01461d4c25a87131ab51d4e22e87830f021d4c3728b230cc53f0622e8fc103ba288c0c7920e9f830acc1c683b90776146c1d2839908ba0774511817b07d223e46658eeb83760164741c713096a22145b08bf3043a037c07e8e4f8c6205c26adc88516c22da46498cab12860dbc35588970d6e23e458887c10fea2dcc3ca88a4856711747ea8eeb1d063f5422e82b3245214f2159c9a31d06356c7ea92bb07720eec22e851b056605bc7278fd5134621cc39f8d5b153e4aea741cd5b1faa4aec1dc83bb08ba31c47418fc110e6268c39f8a9e9f8311747ea8eeba46a151c1f08eea9ab73f541dc83bb08ba356c4de86511f8248d428d8c829d073a0c0508d5b137a21046b685469d0720dc41a8d6d0a7a151c741851b13453f567ea8d2f135e4b1c41b883502164b240518c71217618c40ba50bb8216059485d52c98c6205e28c5cbf323154b1e7ea887313461cfc4d78a9f1a5d4b1641b883502160cda961c873135e1cfc960c84f256d3f5691a8e9d08ba151c23f8d050a3610447ea8eeb11f21a0c75e52bb87720eec22e8f511e8e26bc90d4ee78d662c42720c31d1dce179a71bc8a716222dca405c0fd101638dc10e480b81fa39041da84d90a4e2b5456c8bf31c7a307c65c8219063a0c642f385e31102079c0f1880b0f4228cc2df8afd2001390672092b9983e34f2720c0fd0bce19d40108ceb0a4e14ac26983c7228e10d472090ab80420f3c3d090aaa55b1c44336821d14a62c0c94ac6690bcd4a3e20e923b89ae14828c9c21d043207d46608a45030e2aca72ac9531a924ad206ac8d3132e03544cb85a311a6133c4a9849508fe0efc2618ca9190118a667585268c03107c0f945a3932e18a42d18ccb130639522d1c62923262444300899711f231ec6ce8c2b0d8a168a8c9c629132e23e463d89528c0318a44cb890d0c02254c5bb8ccb18f623e2314c997189218a47fa8c2a92bb1cd47e74629932e312447c86291b3a1b144ae4ff5921a21a44c6495d932e3fd43938601132e2572859c2ed020a0cd24aec7270c5a2572840cca50a4118a64cb8c4911f2106c4888c8d0e6a2444314899712a6254425d90810e4d31264cb8ccb16ee18047fa895b12a22444624483b886a1f62314c997107618a44868953097237fe50d88f89bfb037c07886311ba537be3b482508c5318a46154917922213e44c64629907602844cb862911f2286c4218911097213e48e0898d0f7e1e4a41dc99711a6332c7a3923a8c53265c22d88f919961f645bb8601921a25422c0c90f1c0d0b163e282d6856301fc040806705620b1422c85808b930f148c942c5856201fc03382c50b034a3c2b8c8770cc6288c0ee818d0356335c2b7c1f7077d122671b8218858b0ac42b784cd00fe020422383bf03f60b1405086390c021dec93c867d0e6226c2162c07f0562020422383bf0922122422f841b058a07842b784cd00da01dc03385810b9215c46b8899503ae266c45d817b095a14ac56a8ad715b22fcc4c88cb9042e23ac49888848b0301fc04082b1088e0efc248848908360b142b784cd00da01dc08c811d04a63014314884f069e40046b8852913362b644178c9885630b14266807f010201b403b85810562106c22c845f107615c408c8251099e1444457cdef0a5115c603f808108be116420d82c5099a01b403b88af0b9215c466d8ad90a5612b44cd87ea856301fc03382b11445172626f85c890771d6412684cf0a223ad408c85c9909e220c5b58a1d15ba056429390f901c2172240bc20d05ad16062b785810c011dfe4de84591d6a18261d085448c0302840798639058a133403f806d00ee019c0eb8a230fd21dec93c81ad0352106c37d89b1247222bc56a8119023a205c60f862713be16c42ca85e30f6220ea2c0c0a101e618e4266807f01020ac422c81d10eb2093493c84cf023226c42568cee8ae318b42a1c0f302b10ac6033807f10ee0b14266806d00ee15c43bf8c5d122e1dec31680f30efa26d44cd884f1106150c5b58421085a287415890b28ae3019c03f887702f615bc16284cd010207740d581a9077e15c433185810ef61b9c620861e8b03133431686390e3603cc2c082510232180430486e90eee36644278dfd1cf118263168639106a1c6c37c88fb090a24744278e7916c2324c49f84ad096a0e4c29e45819d6a37fc256858115a915c6266818d0cfa0e9c47082510c72144442792948adf133403f8067108a15bc43b85710c12198c0ee8a23031a19f40d581a9074e23841df800f03ee094494ace79194a37fa304c06700fe15bc304928f83f60efc946c1ab03b9499e31685f28c13019c03f856f03ba197c033807f0ade15c40d583bf1446))) (q (q (ReplayFast.packedGroup 6 0x1e4c2e186ed0c42072406f8fef021600f4046831102ee271c2f885cb0abe43347a280a110de1efc1cf87f310da1e4c2e186310c421cd440a87fd108a13bc2dc89af018e255c4a8876b03ce1c0424a8f470a5a14d447686a11e6e10640928287038e070a4e3c5ef0b5d16ae0f3870104310c4643681c9021621bc42280a109524ac472841c98f7e1e4c2e186310bea158c2d589aa838713bc1888237038a070c15d8a7514ee2fcc5b181c88623296c52f8bf319720726188887c838f07240e081c702fa08dc8958a7914bd0c4610b831104291bb631885a70b1a16847f78af28b971b3c32f87bf0f2620542e1886f10da211430786310bee17c406f810b0b5616847da86210e6a43340638c770b960e7c0bb40c78142211431887bf0f26170c2fb80df02163fbc01e886d0b7217c42a488150ffa1fcc06383a902ed16e641b887d16c22fcc3579066818f028401e89af12a2225c7cc86bb0d5e2c444fa8c1315f60a342dc80c7188a33ec03c825b0572279c53d460f9a822cbc3078a208b9702842549029138e31e456a917d0b95183e597860f0b8218c47f7858d0c421d7432f90cd1f6a1bb405180a11ab63e840734d5b965e183c2e086311fde1634310875d0dde197c86687350dda21147da810b0206037c6a08c770fce1f6c43687fd18f20e7c7964c7989de02842549029138e2b5456985cb17e6324c64d8713228a31e2597cd410c1e028c31880a11ab615842af86630b122cbc7f781030bd62e240d88b4f1b363d14437806501ce3e841638f2c9ab7350405186310b5e16347f78dd29a83028c3188b2f1fde17bc2c685ae965f183c3188f4c95e717d430685ae939f157c2f489ce8c1f18c47e890451fa2158c08486310c1e17d244fc85d240e07944858b971566227c5904aef896a2fcc649894320d624fc8a2889d18262d0c5788b990312242c23d8216957f0aa431386230dda198c35080a116a61714007858d00ca16bc3e285610fe51f263e4833c8f3320d44428b6b15ba1e6488349858706261246fc8350e721cf404a8c33014631c47e8888516d62b7435b865b0f32133c26e838305da482c2e347998a523504293468d8e6a21bc5fe43f3932e254c47c828592223672073c68d0e7e06ec27080e7106a209441887111bb63f2c656884b16762cbc5a1878b14c62b7464d8b99157e149c66a83c3093210fc1fa83f312e208dc0f3890881cf356c09e868d037618c414280e7185635e47ae8b551fdd039e318873f09c2237c7e78fcb195a211c4258b3b166a039c53e8add15e63354577878b0f361e6495482b9009a167a46fc631027a1bec46f8383021617dc823817291bf1c0438684a9104e20cc2938ad91972220c42586ab1ae90a16318813d0376117c1c48c33183a237c7f7810b05461f643f282d71af20a147808dd09c8730cc0b7468d8d1a3ab4318468d9ab606ec09e873f09c2390c775868d108a3f047568f5c9f8322145b58b6915ba32ac66a92bc9ebb30ac5a986230c4a16248518d509dd706ec2708ead021612a43144e438376356c270845f186630747218ead8e2232ec7e54e438712037c7f7810b054612a416b926b0a4d356e0dd884f0cce356c6ed87110df630cc7218395021617dc0b98d510b8a3f4413a8eae9c87213c6fed2b12051376e39f8fce9ab7213c39f8fcf0e2218c2346c73f09c222045b58b5f16d22b7464d8cab0a4e14a44ba89731f961a341fa86d30e1a376a66ad11d0a522a5424c8cd49a83126c2538cd48ccf213c39f81bb09c2199c72e8b6b16be2b7464d911d0a5225cc1e1846f19ab107452c4667909e06ec27088831636213c39f8b5f16d2326c65589731f9633544ba86670d1a1b3266acfcf0cce1b4c355865a996b1aac88348bb824e0a2c549469f9a8235320ddc2b3071a0e940dd92c31345146e08c817083770acc1d28399037620dc41c869f0c8e146a34fc2b3074a1a7c39f838d03760e6441b8839109e13bc413845d1f9e22ec37d819503ba05b40b488c781122f7a45dc73f11063f3c5b58b5f0e1a1c045318c9b046e25d44b981e50d1a3ab234fc2b3074a0e640dd8837107211742d188ad1a0a3f8c2a0450f876a231c75641bb83760acc1d2839f08ba143c0ee80291b3e028c34f84bf1e8e064c32f84c50cfa23e44218e4311a51a7e159839f074a117428781dd01461a7c0dd838d0a82253c39f884f11022d7c64d9155117623e445684c51d79253e68288ad10861e8e47c80d593060352287c69f03760acc1c683a5073e0e6422e81950f46143c7a3894f0a820eec456921b11f2260c4aa450f88ba0acc1d2838d03761a7c3d184170366103c0d788f90a8213143318cb50e22143c7fa900a996b3fbc90b494f9e8e0efc2a084f9099e1cfc427888116c22dac5af8b691c7a298c64d8cab047608dc8aa8fcb024e04943468209040e3ffc18e825b13bd1e8e37d87a31e8e15044a78d05109e35047e5494f9e8e15041dd88ad243623e44c189528f47105c20788f9129e150234fc1bb0c76146e22e8a4f0f061e043928c5d0d3e3af4186c8ad11f106ee22e851b196a1d4c1868cd508ba028c0ee8753061a1a9c20b81bb00b2003400482b3073219343d1811502e10c3647c86830619335665a875302f6117405181dd05660e941cc86a7082e3baa4d5c631135532d6159839f074a356c4428b691956) (ReplayFast.packedGroup 6 0x2eb48148ad515a62b645f98e3d193632e465386270e6a3ae44b986651032339c7ab835f1359329e597810b01423fbc7f883890c6200b408181091fa22eb48148ad919722b4c64d8ad51c7a2fcc26f884f142212a406f85910cc61994653873512e620647ab8cc3135a339e80690609987137c427835e994f2cbc7f7859110f22eee318877a975b399c266806119cd2cbe597863105aa3e9a597c6311f4e00b40b889ab165e2eb45dd4b2f8c62184c3bd838909be02844278b2f07292eee8158d210c3d2eb631881711f4e0e2426f80a1109e0e5430c877b165f0d7c3934a118b821d2c31246ff805a18c437186250c4e391400746e3805a18c4098909a8d3335443ec4693898a168a2c3d02915b22b6c65c8cab0d563bf43b886b70e721bfa016c7bf00590d8e1cf8fa686bf20dc2558ca710f9013602685870d261a644ba404d809a011c1ac412989be31a2016c02d06c62cbc5d680c702761b8c3188bbb02e23fbc081810b02521b140d44129895200f409d884522c21cd430b876900ca0a1c1af8e5109be2b4c56d8cc719560d4c1ac92bd05ba28440944bad805a0d8c09d86e30c6213340b8810322c200b41b18631027605c47f784cd036a21e43bd4b2f86c604ec016863101422eec0b8838d1fde2cbc2668b551eae0cf42998bad11692cbe318802d06c604ec0b88fef0c2a031a478c45d03b9185636186c508ba42e21b1c8f1018e1b0c1b1451b86b20d5c14690d886c700b428d8b2f014223c4422863106c605e44d5817107320e3408c86150bee1bec43c87270d0e12d441b8a9d24790d8e016851b165e028447888450c62037c0848fef02163f4401e817706c60e3443e8b6116be38f46498c9b16aa0cf427790130ffa3d5c4da84b5063a41ac8368c9d84b63fa25aac9a91ead2cbe318839f02f23fbc7f8810a91e3146c3188fb70a362d540dd451b8a3623c406380a1165e21d45fac6c501cd2cbe28d8b2f014221143188bf5067a354437d8dda97eb23c4050884510de31e45b3c88314422daa597c0a1108a042c95884a92052149c270887491e3146c308c6c3018d146e01686310a361c9c4788611108a028408584a909c24aca40cc1e70da6086228dc611108a028428d8b2f0215146e30884e1005a211431880a1095a2d9c40c837915a62b646638cb910fa454c41785750a362b522bac13d070605ca28dcbf3018e028401688450c620cf43c785c31aa217d437d872310f215d434380110a360d641ab828d1c1e2d0c05c9292903300b431880a1183a0e5419e8173103240dc7e84b678c2221140508b2f906e3272308c6310bf6028443a802d108a184414c8a5a91e305c430a85f68c2318c40508837021626ac91e81708bf7266c5e74363814220dc02bc9b51ead00b6318802d06c6031c0508089108a1b2402b86111d721c8c2fb810b1eae3edc4d685fb106e0a6202bc02d0112031c364863106c6015c029877b1eae21e447886a892ff0aec15e828d079e007c79a4945928a1d121b1c0c7005a1b14044402d86c600b42e2895d96aa31c21b1c02d0b8a028464280c70c620d8c3fc8fb686c73fbc3188bdf005a17146388c85086a02842e186151fde211439384ad0a562b6465c887d106e031c31880a102ea0e0c19e86c9124d00b67f78067108a031c31880a10bee1bec597802d012a30cc63880b312ba1c8c43c872702ea1a1c7ab8b6712fe249c5fa838306c620dc8698c9d90fa32941bc4bf581420cf43c7917e92ff12b43438845138210dc437887512fe1e541d490d320662b5456b8ad917e629dc65c82bd05761af443e828b051a208c29f8f810036380a5b3c0a10c620e641c68fb7135220dc25a8ba11a72392c7ac495d818e02843188fef0bee1bec4228b6712ba18825b3c0a1108a220c5b1898f0af2430c2cf402d96aa18c40638fef0bee1c8c7f7802d209a17d2597c6311fde3eca016c02d0be92abe02880570c411b8e55786e3018e18c4597805100ae1b147da4b2f955e170433080c70c623fbc2fb86c510f12abe37185c10cc2031c318809518e202247e8810324ae3ebc2fb46e38b82197c33080c70c622cbc0848b67165e2fd4557865f018e028437190cd0d86039a371cb2f021618c406385c102123fbc0818fd117ea2abc64e84a90c4201843718b6b15ba31b429346e3908a1b8a64ec0a10cbe19844228f2d071a220c19e878f0aea17c43728b770dd6297c8af4aaf82123f440858fef0b82197c422863110ea1d743108061204a02849588aae98f322a42d14aaf8952149c8148aae97eb2cbc5aa865f0c62031c2e081090cc22d9e43c907696ab1b140634b2f8b82198442280c70c6202842fb8b7710f2393c09d813d0d8a2bce4418a5f96d62b7436181bb14b713746344a2189ba415a4e7c9cf0dd6158c2b0800f0f26206406e49e78876327443e46ed901e242a307c9a31a0a3662063c0c70c62183c5a98b551fde17d42b185a11fa2188a307c0c70c62279c376860f16cd1bb60b186ec93cf18c481f86311f59183e363860e938f097418a476b84b603dc8a0908e8ddb031c3188fab0b4e3d7a350c1e71985172e2c4861e8b73401443c431196224002063c631018e3f4430a81090393158c2fa40c78c62031c3d386ed039217d42e28fab02e107263188fef011a16ba0e3cbf50431070e4ce8f4712b5031e3df860f0c62)) (q (ReplayFast.packedGroup 6 0x4247e881031fde031c01686310e321b1463886c30b221bfc3138c7900c220dc7008e828b23028439a87630eba198c3498587906e2a7a07fc0b9021603fc25480570142161c0848fd102063fbc06f80c70c621b0c3628c711ede06a481383a903ae0774866817b031e106c286852b13d62b540f08bf3042503fe05c81031fde015c06386c518e2185205cc0c700ae18c405c80ff0d8a057e04a8b3681ff057c2c880570dc6028405c80c70c621adc36280950e5a2b6456d8cb91956315c07f415f8b22015c37185870172004400580c7085210d420e871302be0dbc35586b716222a9c0f289d48b23028406380570dc61c6405c8009005a18c42c8472d8a5214ac26e84a90ae9164636186c5132e1a4c63c86970b22198c3b18ccb1f7e361c625890d122214543c981b30b1f163c35447198d862fd2371c0c70afa015a34ec38d02e91a5e45685a28b7b1d8c88045918eba19842e0890f0c3e2ff43e685948afb1b0c36281ba81ff028402b8587018e18c438984ad0d861b143558b3706de2c445b980ff0aea20dc4428b6116d6324c56e89430a5610a445240ffa0022bca05cc0ff001a02e2103c7630eba44842d141a199aa1e2a0afc0a1018e015c59a8cb9110a2cec56e8631106e1b146388b3714b615d207fcfd1018e00b4318800f0b8a1b8c311869d0b2a1e347d440b99356257402bc02d0c62015c05c80ff02e231c42e28e8881ff03fc318802d017228442de8b2f0142015c063858701061afc0d0872310f23ae437186250c4e16c42e185910d46163c352800f0f2600443ca916102be3b343fc89a082bf10d4256927715ae29dc15e825705762b6465c8ad51926454c270815f0cb62c44536869718260d7c146827107060f044ec41a1818e2cbc2c38435010602842de84ad24ee2b5c35f8a7705760af456c8cb915a634a456a8bf301fe06842be84e122a6081c7018a07003602d40228fe8840f16f459784ad0b0e49dc56c8cb9018e15f40d08ad70d7e29dc5698c9b15aa324c07f8631005a02e450880570d920284063858722a613840418435057600b458882070e6a1a5c4ba83ff0f723f7234bc43505760a1c15e884f1096304c41785d904ba1e7c1c1893b1ba21fb48a582eb07da1462103c02d0c621b8c31282070c4d15f6318802d0172284402b87571e1e1b8c31282078b861cb20d0c63111c103fe34388790172015c06386310d66231a05cc5bd165e12b40508057018e161c318811902763f4409e8cc314b6004456a8ad315b22fcc71e8c931a52331c65c88b7175a213c42680b90cb2068410381e503c603fc4ef8b9d0f16242c417893e840f1a5c44940ff83ca078c10389df180a1e2c417877501fd0686038828b034215f44f940ff97362a0c48588cb1276228455340b9814204f4318858700ae16f459784ad023204ec7e88cc314b62b545f98ad3198e2b6465c8bad109a213c45b8d29192602e43838719040a25145cd8c13220a242c417893b1132249a05cc0a1027a18c42c380c700ae16f459784ad023204ec7e88cc314b62b545f98ad3198e2b6465c8bad109a213c45b8ad714ee324c00880b903c603fc41b882f200214fc0388c0481ff079c2568943127e1a8435f889e817304f405086310b0e015c2de8b2f095a046409d8fd11986296c56a8bf315a6331c56c8cb9175a213c6948c930472481c05c8943127e19dc36c894481732cbc09d80a10b7a04f452d8ad517e612b410c8cc3240e2b4c6948119047218c42c380571fa2331c56c8cb9175a213c45b8c93002220dc417900114122ca407f874501721b641a88aad127a0f4c7924bad814222dc008887d06ae0d64417828d1c1e2eb464f8c1303c602e43438205043122de42488b6975b170438e85f6965f02843188b2f1f6d16f62c380a100ae031c3fc85bc96ab229c1388a6d16e9231e463817080af042c02b84a90b0e02847f7803d02123f4408180df005a18c45d68b55124e3d5c27089ad18d20d7c41b8ad515a6212c4238bf31c7a34a43ba8319063a304c12d8c0503c6353c05e8ca79126081434bc697047132763ab8ca696ab0284597c0c70ff2161a02bc631005a04247e881031fde3edc5aa8bad165e015c1c684ef0142213c2c3810b1fde00f406f84b5106e34e45b08b5f1c7a324c64d906d10560c7483590131939015e3188056965f18c47f781091fa23edc83880c68b0f18c42c3839f1a820d8c7f88fee882b103420a8d86932b3abc308c78f0f221fc22c3c0c7132a161c3628c328b0f18444ca8d41018e18c40508aef0b0e04ec0b88fef0d8a117c85c46118c2226563188b2f0eae1b8c6428aef1a8226546734d418c62042c1ca8fa699cf00b4318813b175a3fbc0b84aef827a0e240bb4995965e1d5c3718c850c62329c0508ce718d22b4c6948ad5132a20dc2548927018e21244268d4102323f4400886c915dd356e44c914512761b4c4854aef992641ac358877b0df624fc57786a10db208e26a0c6310eae00b40b886251a4317b43bd4ce7965e1d5c3718c85005a18c4661817102ee3fbc1c484dd1759330e09d84dd0279265605086310eae329c41b84a9124e00b443e835f16c22dac2678c9315ba14ac20d84390ef6329c37d8879127e077447d86a71329329e4cd87270ef12cbe016863101422cbc06f81091fde040c0858fd11fe212a41c4884f09be) (ReplayFast.packedGroup 6 0x124c37881fc8a1f03546ce880709761174225841b15e6489c5fa88af1222142c61287670ec2198c26286930a1e2552612ce07191a23bc2878c4897eb117420d8997115f137c4574bed8c6e2cda245c8fb0922122c6458972975b22a425d8c471caa1bec48884910916137c6458cac95e711746ce84bb0896106c073899712222bcc2948adb19562cbc4548e54965f265c4ab89530df623bc346877095e713741c18f02955b20947de4a9f89ba14a2403c0d50e9b117420d84ad0a562b6465c8a1082f3208c403888081ab017c06a81bb02f21d340738a9f132e12b45568a1116d62da456e8cab18d214ac1b7893509a61364214866b15e52846508888495e71cf44e64a9f82f21d3406a81bb01ce2a7c2568713005a20d44428b6116d62da46498add195624fc6348a5b126a23ec26788750e6a3662556c713142212b4551cc9512852a7e02f80d502f21d340738a93115a22a426288ed08321a3454f8aad0fea1e4c57987111f9e21145514af38216190c5f64aad8f7e2a8e3ae8bfc953f017c06a81790e9a039c54984c50cc622a447688ad08321a3454f87f5018e1c447e788451f7d2a7e3df8fbe88332434487891118561e4c33183bf25121f0c0d98c3f130e1062549ca93121a243c4888c2b11f21f0466588d30fea198c1df87a9031e130c1f54a9391f2297e2d188d30a1e25423a6c17901aa017c11883db873a18f4821417983ba288c0bc83db0cfa408a0bcca2302f6077406a81bb0c76293c0bc89a11bc2249c3c0867d0e9a1cc20bcc4ad06f22b5456c8bf3197205e406f905d021505e60bc8383109e21f4508c8350059035606a81dd0c7606a47898b36940f12b442784df0e3620d44428b6116d6324c4f88add124624fc2918901083a10a40f98f2515022a4c1a980bd05cd1e663d288f88adf4ac4634415f8a1e265c4aa40d583ba057c0998a070ed215bc016805f035206b4007810102e205bc31b863d0732282436781f90b9e094406e84cf06420bd451183e901aa1aac3cc40d581aa0fca504c663031e288a2b7c51103ba09440d481ab0ade003a503c02d0e22057c099805f140e07740d481ad0356003c1df810103ee0bc4913817102de037431e83990b9e213c26f866311063f3c3328b6b0e6e1cec32d8add19a9281e86783b90776057c016871102660404913817102de18f41cc884f0a2e3f3c51190d31916063c4f9c1f90cc5057e0058107244e057c24a869b24420e6409d90cf1356275626f884f256526ae3b485111ece244e28883bf090609420afc15f0d350b864dc8f0682bf041c170816f02be14f475a824511e7062c62742e18732057e083922700be002c51181dd219e05ec0c681ad03560efc33182e10c6e057a170c6cf08ce1aac35b865b1622292c1708713095a0c9c5298cb904d10c9e10e8217016e07d2170c1fb064e2dac56e836702760b821b3c4df19a90c9e441884f0276265c4878d4905c10ab6754833480bf017c61441af906a297c442405f91e6117c619805f1a263c2202fc63b135606ec479836709ba0ab4080800f0216117c619839501ce27540ee805f035e06c47fd82d7077e0c9c63b87d912361ff44378913104231a429385cd132e370c3fd49d588be09cc16b805f03b926ae15688f30202003c22f8c33217125765498883194a245e294852707860fc424c8cf492271c4456c8adb197232ac44188850ee21aac42688310d6e1ce46ba48f3855a30cc1ca8fd102dd0ab61b3845f18660e540048275058a0b5c156841308be00a21b3c45f18660e54479816f06ce30ea479c45f18660e540808107001e30ec15182d70fb20c9c6bc87ec902f06a40d58d6d0a7a3ad4139881691970acc75b48c792ae256c48991208f7320c46f5476d908a3c9c3f6440d881a0b0c199847f09860efa287c9531a921db41df44f5805a20e44d7850f09ea231c7a387b9110a2da465588cb211113d64d78a1b18f613d424584f7109e255444086fb191e3f2a3dcc50f135e254c4d7850f122a286c3dc88c7882223e23dcc9151436206c4d7921b0f2204ec632839f108618dc5a78dce8a1f00b441c84cf115a231c74e8eb50e6a213c0dd878d11021aec2be86af16d62d7c5b489f1193632ac61589731f961ff4369850f16223f745cd87b912120b6c1a948c7833e00b441c88c71d3a3ad442788f31101231e4d7819f005a23d440588c711e72da465588cb8e223f2a463cbd70059202e0168839028a487c427854103c221ec24a871116c203f45f982188f1b1cfc4278a3722a9067e0cf802d101622b4454878d112721bc4cb8d871b424682405c19f132e224c40588f900c2286c437891109724702449c02d0e5a04ec07e87110952224c10c81e10e5a094444fc4cf1951224e8f28a529017234c7a388cf199623cc405890d121e24443c98663077e1ea40e1867d07d5202e4cb895286231ce418847cd9daa309424e478d9a0a1cb4288458f90de361c5fe8c4b121a243c48885150f26198c207858e833f00b43b4819f0e5b20e438884a91015067e3b4857d25361d8c3ae8663098a265c0cf8060832f01bc09381970516278a37fc76b0eea156a371c4af0c6305fc10e440389d2108c0cc840282133be42ad410384b23c7a07fca5903e6196c36885b5234902e6274842303320a245514061932e245c6ff402d80ae02e407f80a10216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xace0b2825f85ea32020fec50d02cb1db419b405785da171a026c2b306ce14fc06a805702ca05b405181fd18e2040402f802d04be112c4d18835110a2d8c4c78b5f19362dac4f88a7d16c2324c5f9870f0166019c23084750a7a133c75a8501109e4a1412681cf097a1814146828b0512138c5768c05009a153c2cf460593e229f415c835304ae0b6462f44bd878224fc4a18901112e0fac12b82b9057a0a2455d843c88eb35b429781ab13d511864d1870f0166078406b8337092a12f46b6852f127e250c1f681ab04a639646cf8ebd0c0a05ec332910904361aac07c910713ea452c67d8a6d11420a2c73f444b906a22145b58add16c2324c5f9870f138a1da438c81e1095a14ac2938217043224fc20e842908ea1adc07c914684bf14fc1b380d504be06ea159c53f06ce035402b816d0566118406a83670a7e31c402b816d0566112c1768a1116d62b7406b81650e3200b438784c68e3309442678c68898f1cd47e7884f0ed10ace1598f068897035402b871902da31c4080876d0895118612f802c889714fc1b380d500ae05940b680a318e20404044806700be131c1de846708fe1184225841d0852296452781f28edb0f7c19a471982da31c4080833686cf0d9c06a805702da017c6388101012a237a333c287081f213c3b643678a7e035402b816d03fa232c02f8c7105da0bc406b840f132e213c4418b6b16d22b7465583670a2e0ee433343678146322c1b392bc8ccf035402b816d03fa232c02f8c7105da103c4cb84df109e220c5b58add1bb2040404a84119d523652207c0d518e2035c17882ed00be015c0fe853f02ca1fd41df840f11f2234c20884170cce27aa207c0d518e20bc43fa83bf01ae0bd402b816d03fa14fc0b28101012a028c02f84c511520abc3c988d50f7e36544a489f31d7a1c64207898c8feb0354638805702da07f402f80a30202130c45688f90f82435c3fa49f3877e06ac4f58ebd0822102246fc2ad09860cda3a6c2530b8e0dcc0d58e708a7f18ec02b425f906a1c3c46f8cbc834b1c44843405795e60354051805f03fa31c40808089012a019c3a68a071e16058c0d2853f00ae2eb44f9825f161a2b24252802d14b22ab45b48cab257a1adc8d98a95132e14444568a9293e7137c4cb8a93098a22b41df8193035635144f98a3e975b12b412f84cf09be2a56869876904a20364729868ba4ae188202bc05f01aa028c638808915e604043a68f0b02c6069429f80b31ef230943b384ad1106137c5b58b5f15ba326c291841d085229640f98aff165a015c34589fd91fe23f42df468b92e625bc36b86950e8d14fe24c84d104bf149c56c8cb9110621144278e530ed20364313824d0d4a31020d2caf301aa31c4080874d0146017c059806709ba2c3412f81a5093207942938ad515ae2b645f98a77131e32e444188851092213401688310a7e2d0c07c854f043227f42cf87050d1627d212fc4dd08522a5456b8ad914ee32e401682bb057a2ab4145825f13bd2c3620e8289144345e429441a595e6035463881010e9a1374051805f0166019c52c81f3154e00b45568b6b14420692556c883110a2ab44269010834b2a045b589f1034a049c1458b24834b2d8c4c78b6b14c62d8460f8a3119f603e42a7859f0d164a5c0d28c3b0e72079c11b4af387320acc7554a0783fa0eec1de8a0707320acc6b68f04940f035463882f108ce04043a680a300be2eb420e842914b207cc5538a07149e12ec19b816315e62cd465c8883110a2124426901100592bce95e8af30e7a1ce48834af38e6a0eec0fb90af01ba09440d685112366173c8724a4f96ea12b43898bc10d6e1aac5b08b690cb6324c6558c750db24af2503c05f175a1074233842903e60eec06a8c7102021d3405181fd012a293c5e08b6b15ba296c0998bc116d62b7452d81f705e2040406e85b100ae142c579405797822d8460f8057106a1c6c5868a06984b213c3b34bc1916e315c441884d1685293e52789ad1ef23af43c1865d17812eb606a8c7102021d3402f806708952bce3ad82508e9b0e0c795444b85e202cc2258a9f0a5614a424a84ad099e137c8dc444b88ce2b5c56c8a7719720af4612825709760ce20fec0d518e20404044809500be106c6ce845d0896074c5d681fd073a05b40b1874d005a30ec579871103ee42bc51f8735195930ee4d68bce83fb03546388d9d02020bc419b849508ba017c06a809518e202246ce844b175a074c63d848317ea137420d852115b232e456b8a770976119c059806703fa309662b8883116e0af415d884d1e4a097c29f4bf5826627aa5d6c2f102020e0c61d846118f60cda230c4611ce2171a06ac0d503f92cbe26f8cac900f138465641fd873a017c31e83db1d56042e11889b681ab035408581fd005a18ec41a850f100e2b6465c887d109e26845a6480788ba12b420d852314b6137c3b3c9a124f1143e1c18f2b1be605da0fec10b135a4434085850f03fa042c0c68eb883fb035408581fd0216143a0d8c65d0362064c0eb450fa41a075a0fec9ad08ae405a085c0d508ba367420d88070a1e037c0858101020e3c4c38881fd026606a48578735195a1dc42678b3113d62fcc0f08e01042907f622e8d9d0896115c0738911132e12ec20d81fd0a5232b456d8735195630945978bad0a1107f648889970976133c26e8c2505d6) (q (ReplayFast.packedGroup 6 0x2e8408e81210ada0f2c5534e09936a3bd4783839b0732213c2668df31c022c04298845d0fd61d6412981fb0232198c3be872711062dac50e815700ce02044f74e01899a26d43be8c5d0e3e06b443b80291eee37fe1d3814f22c137ce392877c8ad7256c2b585409bd722046f0ce0916d5376e89682e88c1326f43044c878726350a5e4c3bf03ee07ec6b185708cab2f2422c81dd102e18b431c8839099a288c0bd81ab0caa321c3be84b50e3626a455d8b6117e638f460f8c9304360c642f1907508ee373c519465588b2077440b862d0c7220e4511817b10ee1bec62e867d0eee1cc432a86cf0dd2373c5b0887f1bb3211442785051ae1373e25a8bf31c7a307c10d882b20da178c888926c979313346928459144605ec0ee881710ee1fa47bf87810ef620dc4d488730df619f443c84b51576198c6fc8b6116c61b3c5f98e3d183e324c4c8821b1792179c2f1892320d617240618dc3804635d62df8a6784de299c57c4d2588b221dc511863311c219f433186cf03ba205c7bb84cd096a1fa441b927910e621e437d817b0fb622143fe8b6117e638f460f8c9304362f242f385e3067641ac061802324c1333e42084b50e362a1c10d8ec30bc5321e4da8f470efa09242a04817835611641c98d6d102e140429e4bc9906e253625a831c8cab14041c384590a8915ae4598eb4879f13f41de81ab0eb21bac06841b38df612542608f47097203c41f681b30ad619545bb83cf129a051441c8b9f109e3b9439b873b11022d845f98e3d1daa464a4a6cd251e8e06cc27e84c101e225345e48a5319b6056408c8f6701e23c6c7108cce97933d1c25c81b30ad6130407884950df608740bd8d01190d0f3e692865516ee3d1c0d983ed0982125437d8fd7108a318c078814510723b944408b6117e638f460f8219043a0c7476a85e3079e2f22692c1b30ed21cd432a8b771e8e12e40d9856b0982253437d8b9f1d8219f439a86fb19fa321c03e807f199f0e8431a8e28973f051441c884f199d19567a384b903661d940db866109fa03422b5c4fd0e3e1c9462e8edb036e03463ac825301a207fa0d9c4bf09723d1c5cf856b0e4a06cc62e456b8ad613040788b9f018a3d1c1f684950df6195424e8219043a353c2d58d75142e29dc3368b111a4a060c5534d259a4a01ac8ce91469aeb05640ae811f00ea34964ef8c19030e196a32ac56b098203c45cf80c50df6294c5f98cdb166230240ac815d1f96047c08d807510ea33ec7eb8fdf0e6a3b2a2b5c4c101e22e7c0628f4707da125437d86870caa196462e8b77111220e42b58a5319b62c0c546815924ba178c18c88111da115ae078849d043a15ac50a8e3d063a040c12d91468ad7353c078821d093a3b3c0ac925d010201ac8a392512292040c5738e41151e156c58287850f0e15ac2f14b9f973e1a1c3578c5c973f3d1c1f684c101e2125437d8b9f14a6336c6ba8c091a4935d65f98b3114a6336c26080f11f962ef478d8f329a4b3d1c1f684c101e212fc25c84950df61c9c3928c5d0d0e06cc5cf8d7514a6214466d8a8d10722ef478d8ecf063a110469380671a4906ce58081b31d7935d60788b9f14a6336c7104b9f893a086410e81e7173d350631987789a271d748904c35860e0c242f34b51874a06ec75a92348e1312bc214852b20de040a130c26107b5193e1ce864f1e3109863848261014203cc1e08c3516a210ac2528d6496a30e6c75a8b508e131c241e081a31a260e6c6828b509a2709846898709175a35ca689c70904c222245d68c2884c330a4130839b1a2612945ad4d13809a30a465b808101422b6466d8d0781e60572673c15b0d6e330e32489f4987318e493c4261809a1c2461480a1190232dc3fe80811986068c78384df0852098429483cb1871330e66184bd11123c1a661cc81196e013461480810ffa1c2405084a504c310a42958d6515ae03bc0728a7705760af41308e0e9967349c1df47098e12077c6408bf70fa318e460b470983be0f041ed8c2919021f4465b8c9117ee305c08b8cb3066a3aa466184cf0a121c242864cc380120dd42e382ab0296181c20a8ce7111132ce24a81df17ee305c64880df0f2232cc0048cc306ea171c155814b0c0e10549168ce789c21c22661c4cf211a3a72659c1110141045e6488e93066600c475441138226002c08b45918b221d5a4e7c9cf0c4921865838860852700041494ca58096456254ac14115290cb6456832c993f18cc74a4c9d80563e2a64ac0f1230d323e71583be92d318ac4b44c4b8686494a624c99d222530fe3168e2e9817265c88a4bd38e0e3e7a301c6031f2d2e263158b88836300240d84b5d80ba2d725d6c4dd20752c8e1bf92a6961b48e44de4af38b4a454255dc88513792a4e3168f448d1b1cfc3464a87896a43ba527c65d164528fe07a9202940f26bc7f049f389d6425a125c38d0495252642791d08b5b16b47b048df86fe341a46ac99722511e463c8916a919718b447048a189563752170c39b05c11fd63168c9c83df34bc0f745fd896e17f23b6cda51a251c6631b8a868c87141c8df46058c9a1e0a29fc00922bd12f64d48c0a88c321d48b7444b90ea395a1b3c63f1ee90bd61c08bd2856718b47da412f871204ba156c6371f59097e321909881ab00d47e1405f894e32ca026c0d5009a0e746388101012a017c159825f0559) (ReplayFast.packedGroup 6 0xc64388815d02b201ac0408119017a09444ef873515ce1c2c956855b1841018e3888a8f151a37d452a8ba724ba087483a894307a62b12013c1b109ee0eec25b80270a7a372422c845d00c602844d98fdb05e21044585828285e312dc0058e8305e63892141c3bb001e0bc406484930666094437782830f1e247a031c4f7096e009c29e845d1b92018c4df81b10e26131c12884f7096e009c29e81b11b92116422e8063137e1c4c263875903a6425408c85a916f61b0c25788831bf60c7a2d4c0f3106a4762263c979098e429a257c84507990c7e08c815901e6037c0ad806703b61c4c7e787350eb207441d3862b04fa41143e187f280c713dc25b80270a7a117422c8dc903623d44031884f11062dac50e827f04a21d6408c81ad095d09fe4418b6b143a131c75687010e1a1ab407080eb1d11009e0d884f707360e4c1c0827f004e09443ac81ad063e2444427888316d6287408c84af895e150c0ac45a5935e472a2a1c0df0a6b03cc7e344af9cd6076a18fc1b104fe13dc0138759212a06b41288119096e0e6c247838107260c7c422884f123a0e9c33184af0a6a2cfc0ed4535835a198c1d3818d028238bc29d845d1b0e1f045f244af831a20d45bd83390056288c22e86c3079b18ac5b7431f836209fc27b802704a204641cd88fb07020e4c233831f105e208c7458a1d13e2056c0ac806b00ea03847078b1f06aa29fc173431fa56e1c4c4408b6116d6324c50e8a7d127e24e40ad81db02b212cc335806b00ea038434489cb19f6299458a81f30d9a0a24212889904e20ada157c0f3106a470c0ac41a5906a1a7a013c39b0702131c013800b04fe123c1c08393073612dc1dd86fb034a1c4c388810506720c7c157853b12b50c7e29a8711020a3f1a013c31f09ee06c401381ad07020e6c25b81a5098e1c4c388832396f63f1a0d2c4f70faa3952013c00f0e6a27ac08c90cd0c0e06340eb80671f62009c0d28d3a863f06c427b90c884ff0e041c9839b096e06c427b849313ee0c8c178827f0a760c7c0d884f7077a0f3426382510eb2425408c81ad001e12bc0ed8df50d862da472e89a2895f2c2408c8a230cfa00dc33186e7185612bc2d7862b01e61cbc0ac899d1bea391a257c1190b4a1f0c30d85f50b5203cc69a43cd836213dc2638251212a046400783cd01e605646fa8b6911062214427883513390f364558fb1006e288a18fc1b109ee0eec3898711133a213c4418b6b143a0c7c1288759023206b40ed8fc6863f1f5429a8fc684ff12dc72784b709ee06c424982f1063e0c8c1cd85410702131c34182510eb24254441811903a607440078e5516d600ec50e85430ac506c627b8467077a0eec0f0849103ee07ec24684830c2a2c242578e570836116429d845d04fe0e6c1c08e4f098e06c424483cd01be038407586831f9e220c5b58a1d0d721ab442087371d1327d432492ab19f521066cc8d3f191a075c3e388dd0cba035419c4683908a213c6cc43cd879a294c66d8cb902ba05644418c5700d601d408e9230879b2c240f08215043205ec1e681d7032a06b40d48cd71a7e198c5bd80110aca19948a3803b04ae446a244c0f3106a2d04442806b00ea2d845b586b91d1106c642089570f5a2ddc19c81b116f509fe1dd81f703f6185472b8459095e09fc38987111c82028213fc0f103c207dc0fd8615095e0eec72b845904fe390425a8837091109fe07883bb03ee07ec30a8e5708ba12bc29d84591612120c24881e109ee0e3c13f8663035a075c0bd821514a6336c0ac811921a509fe05080f116120784332827f19ae003c0eb803d02f619f4341821512aa294c52a84b5106e336c5818ba906763b9492e8f1d0bcd09fe050818d0aca1f7c13f4e57961238bc29a81dd0cc6063466b4d81814226cc420c95712a619ec3954837908220dc05044af89ee12342418dc90a7a116422e8e5703c2360475684af096a08645298bf319b632e4598815d02b21dc403a81190d721ab439a825303521d3432489f515521cdc4d344af9ea226cc031884f1cda3f3c44180750e6e1cec5b08bf3042a086433684af19f13ab6389870d0e023d444d98063109e39b4441807516d628740ac86491e75360627b84830a7a116424684911b021bec3898711066e0ccc4ac8e95821a0aba6c0c48303ee12346c08e8381420cdc8d583329b0313dc241853d08ba1ab435c848d1b92116472b8e83137e018c4278e6d1f9e220c03a87371b022daa741c4f7091a120c6e4853d08b2395c0f0899d1d0620d45a0888500d601d45b08b6b1d132fcc60f8a1d24aa178c05f81589d0713dc24183bb091a14f422c8e59866e0ccc0868ea88c2b120c27b86150a7a1b0c22e4e5781be03c419b4d81943a27d432481588c2b13dc2418e55091a07ec0fb8d810c29395636191ca9c9f1bec38989568c2b07ec0fb83bb0a76185429a8a23001e06343314d8180ce2c246b18d811c8a0e043ea8e2b1c97358c5848cd7015a014412947d5898e1c4c3ea4e2b804e38aa722cb471c830eac0a24e2f9612288a715c02b178514d632e8534974321e43918535835a3af2298cf0707363bd4427877d0df61e0420d8b010a6214d44418b6b14fa2e8406f80f310f20d9c0d680810eb20af42468f629743213c22e888316c6263c5b58a7d143a2c04233841b0c663df404086b1106a055c7ac8edd057a))) (q (q (ReplayFast.packedGroup 6 0x6a4157809504a207ec331818d14450c1e27b825302c623c2123c24b09ee009c18384af073e0e642ea888316c21b0c60f8643048e10c409d82528863028c31b81ad03520abc218871101fa20e42f385e3027615242d885af0c4a165c3e4443196ee3fbc5d142af8266003c0fb8250848f190c2578027073e092c18385d511062d7c64d8b61183e1ab435c839908ce1cd41238431084a239c5538a5912da2c447ff86dd005a03f441c85e2848f190c013824b060e175436180a3095e0e7c4418b6b14fa2d8460f8e3d0d722d8c1cc8467077618dc157853b144607740ca81a9048e27cc0b880df1fde00bc3888839001e064c08185e701661a0455391170b5e2b9400b87c30ab61e543f942af8e6a190c013824b060e175436180a3095e0e7c240888316be326c5b58a7d16c2307c71e86ad0d720e64233802d0e2203f441c85e30206179c2a482af0b5e0b7c16e85970f8615e488b8793002e1e543d285c912a607cc275848a8c87009c18386c3095e0e7c27b83bd133a24443b480a31a7e366464682530f8e059c46e86a31f41175627b884f133a24443b486828b4b096418944af804e1b0c38c4307804e04ec01384af073212d441b8a1116c238f418382d909710c1e38984f70902009c2578399106e12d45088b61192624fc47d8943113a41ac8a28b6b14fa38f45f98b630776124c6bd81fb060e1b0c72b4307804e120427b8d7b18e2124c1cc824b073e119c20d853b060e12e618c80fd00590c1e836911703c20b7c79282b7060e096c25c821b008205ec8a389f303ae090469f44af8e26092c27b8481004e119c29e8dc9083611644df8a1116c22dac5f98e3d192629f425792c50b4a12d4836893f20d6445c47d8067092605bc0f080df097201c438c45a5866e3c4c0d4876904a512be16c848d13d61ef40d4816f1e26037c25a88370631092e27b8481004e04e41c6824b0a7a372422c845d137e190c63888d101be12bc16c82eb096a20dc71f8318895f13dc1de8f7306e625f473881a904a5120601384f7077a120c7a384810baa1c2c42081a90b4a04e41c68f7306e6094473884ae8b4b1c2c1de8f470e2635b42418495004e13dc09d8251005a1da4866872f0b491c2e01384f709060e9438585450f7a222e31e9264908304ec4f547bd812a074c5fa470b804e175429b90a08bab009c1dd85d513722d422eac3bd1e8e1c4c2408d6d0906125401384f7077604ec90f802d13d626ac866872f0352169409d84f7077a0e347b983731af239c43ec45a581fa20dc427888116c2307c64985e70bc641d42ea858782f6373a25cc31d0206086c12d8cf08507268c8e541b189ee1c2a013c027050602840d884f701e2161c22c87bd108212e42d28c97133a213c441886396d628740ac811904a2434c8668b770d8618ac2af885396ae1f6a420c0f1096a1c4c5a380671082462c5b04841906e03c4440884f0ed2094408c908502b11ef627b814502960e1c41b82510a7a1cd424089351ee62cd44228fa48b0f13dc0d88283004e028442082510e6a1da43de858702891ef614180a1004e03c427b83ab0f7a2da465589350ee212e42d28ead1e9d2106013828301e2028408c814b02b20eac6fa8b690f7a42147a847bd85063974050470b8972169217fc119106e03d4233888516c22dac71e8c93143a27c4769815700d602042cb82ff092623ec49c889b11320c7c5708ae519fe272c800828922ad1a7e14488c109d640d230dc83709623b4c303cd57128517265718f251686156c45e88530bce2c143de431f983e324c2f389391132156a157c3171d4a096c2ad8ae119fe334c46085b30dba25b44258ac28507009c07a81b109ee1c4418f883905062cfc0ac811904a21cd45cf87688507009c18f80f5036213dc1dd8283096e1cd4128811902b20abc50a88450592324c30788fb150d12de41c871119790a0e013831f01ea06c427b8283210a056408c82510e6a12bc3b4884f034912be22c84f7070e3bc429e89bf090225f47b9431f804e13dc2578011096e0c7c22c83a10a7a151424089b9134e17243034615948a1a440c446078296219c7b945c9906e12d438880f51dca10447678159007e1b0c04344b789ee12e42d286c3136612e41dd8c150fbe24546c08e8512a512be01381b109ee119c25b84b9218e16944d983a1071e150420d85c9095e20fc41683a70e2209444f58735032a06a43b88cfd001e2cec599806b00ea02cc53e89f31c1e452415b45c989ee12dc25c89b3218e16941de8911111639543e98862895f13dc25b84b9004e044c38880f5036217240ac811904a212bc3af848f1b0117263888cdb166a1dc439a84c7874e094225bc02702261c4407a81b109ee20dc18f8459074214f424083a7095f09444f5873503521dc40078b3101ba307c7a44411906e12d450a8a1717e638f46498991043a0c6418e90e120d641d42e4801f15890c7e0138837096a1c4407a81b109ee119c141845d137215141c78ee5063e28545f98e3d183e087410c8ed3063a179c2f1825b0cea1b7c0c48c6f03e90c7e73d815c85071c4407a828305e2056408c8dee85e320dc25a8a1519b62fcc71e8c93166a087410c831d12861dc436d825b0d5a2172141c837096a1c4407a80631da60c7412d8283142a2fcc649821d20ea2b12141c4b501ea20dc18e825d04b6) (ReplayFast.packedGroup 6 0x2d8c267839f09ea27cc5538a590d5a2bf432d85bf0aa6154405f8e3a82c71a2c6a540dd814631c40b181690f72153c05980dd05b20bf41a987fd1c1d05ae330816a847b009c580852d1d6a08f40d6895b07d2367a11ec0271602113c2968eb50732198c11f8c7102c605a40fc81fb04921bbc11e8d9e847f288c1f4895a83a3162c19e4167804e2c040b681d102ce09240ee41d182da009c580818d0a5a3ad40b586e914460fa44a9416b8e5600b20b3c16d0a5a3ad40138b0102ce198c4ad81ad07d2313a0b3c16d02d6059c2968eb50732009c580844f055e08fc8678a2307d225543798e8d01b906364da818d04823b6c31d81d0855f313c12683e923d509060c689b5004e2c0439287830ad63d1c27e81ab1e9e05b40ee418d899a063211ec3e912a907ee2e780dd1d1a1be20c6c18d136a009c5808d330efa317416a887683ef0ddc69241d1a12231743bc418d804e2c047004035804e2c048cf402789ee009c01a818d136a13340d8c7eb04a5063601381b1047a063429d803509ee0eec26691cd04a607dc0fd848d0ae238ac66b418d83a208f40d88027137a0abc0c6803509ee119c07884b5106e0eac8698abb16c238f460f8c93063241d451981d30e36178a0e9c8791195074611e81b10a76009c01a84f7077a0eec12041b1806a009c27b81d10362472a0e8c035004e13dc0d88027099a13dc2a08459055e08f40c68035004e119c12982510efa06540d681d303a207840fb81fb0df621e42988cd70cc603cc08984b5106e004433286790076095c18e8a8b151e38f45468a5516c22e9c10d8943113a451c4f98885071d0abe01a802709ee0ef41dd875b1352244c12982512396124469f423d806a009c27b83bd0776092c11e875b1352244c7a1424b88ba21cc2a2423d806a009c27b823d0362372211ec035004e13dc1de83bb047a1164120cbc9239908f612081a9035a065411e8027137a063401a84f708ce0eec26691cd03ee07ec24684830ae2335c331874d08360044427888316c22dac5b18e3d14fa27cc12580f1096a20dc18c906d0206445c03585fe8497213c4418b6b14fa092c0408565193e1ea4199424b993a0cca123c991209623ac04086ca8483009c01a84f723d108f601389bd006a13dc11e89eb03ee2c243fc8d62847b00d401384f703a614f40d8c4832399063601384cd0319064e25a883720da07745118171032a06a40bd80df1fde27cc081871b1982086a0c6c027221a13dc01a8251004e07ec1dd81f718e215c429d863b1e5900d601a813a806f1bec38d8bba806b009c01b81fb047a090c0fb81e1023213dc0c689bd135221cc4da82c9048200d422c80f1096a20dc0c9887d16c22dac5f98e3d19262874081831d20ea41ac12d81b10ef61bec43c821b0d0e33e201ac18d09ee00dc0fb81fb048608f401382410a7626f44d482c9136a120c2468119077a073c0c9824703ae0e9c086803518bd091e1218da51c9600ac62f42418052392c0ee41cf88b2321a0c9c83501e622045b58a1d02ae019c0eb81b10ef619f4398418d804e00dc11e84830922046427b83bb0a8211640c9818d039e03cc2d48e09249a35c20e7c0271ef9063627b80370906150422c8193004e090c3c08f6b023203c4720818d106e18fc4428081152d064e0138c38831b00dc2418f6b09ee150422c81190b52390201bc13b004e064c61c8027031a3b6c0c984f70eb206b43be8879006e04641de85a91e8d064e27b8027031a3b6c3ac83bd006e35b40788f47106e125408c83bb137a14dc4d488730592406c5b08b6b17e638f460f8c93143a0c6418e906b02ae00540338a2302f6223438d81cf186a086c2f1833b1a4a156c061806b0e6506361de80371ada03c47a38119004e064c4de853713520b2480d8b6b143a055c033818d1445064e1de80371ada03c42428f470232009c1dd8c3924f2052c3198dd90562091a01bc027099a04ec01384f703261df44de89a9059200dc08c824b0a7a11643bd888316d6287412081b18362055a125c027137a26a416489b5023214ec511877b00ce0904123c1571bea2da473c424181e618b20e7c0f30562055a0c9c03709ee1d640d68119004e317443c813b01e6073c0c985a91871064e43c8c5d023226f44d48193106a0b240338aa4839f009c27b8759035a21e409d80f318ba1bec0ca81190a7a372422c845d03a626f44d48777106a0b244418b6116d6307c50e85e70686055c2a480810b5e1f0c3f987a90296050417f8989048d064e29d8a22806f13dc3ac81ad032a009c1dd81d1039e14f42a08cd9137a26a443982410df621e433e88350cc6064c374800b002200dc24982d906ba091c1cc8d39096a03f48f64247906a0b2408c802708ce03cc440865516c22dac5b189f3183e324c50e89f10bc6055c1aa806b01020a3464f90c10f2a12cc2718f250b6e3012120c4f70eb207442a0853d048206360c683a68483009c27b87590ef626f44d482c903a233640e7817b035a198c31681670232009c079883511022d845b58bf3183e324c50e8ccf02ae205c0d8c0810c65009e27b8481004e06c41d2853d0c7a222c3de81f702763cb20d8c481004e13dc125824708ba01340d882830a7a12d441b8713109e22045b08e3d192624fc47d813b055e12e416c84931af6090463881dc855f117427b8307035a)) (q (ReplayFast.packedGroup 6 0x1e020fdc3a5004e2c042a289bd134e073c31e8139074a009c580853d006a49bc1778eab1e5a022461984cb019a0ee46b741cf806a009c58083a5039e20dc755888f05a1073e34d803501421c3c1d28167108a04ec44587190c7a31c404482ef031b033c5e24167804e2c040b385451ed63ad41f083c1031a0764511418d806a1d4c0c688811fd5063607e84b516c238f460f8c93105641b42f185e71bda41d44a1854b039d059e07e8035096a009c0c681ab077e0f040b389b911022d8471e8c1f19260c74415906d0bc6179c83a89430f4219cc0e7c8a516da2bdc2df418d806a009c580818d0a7a42fc265418d81fa00d425a802716023ad429783c102ce26e44408b6117e638f460f8c93063a179c83a894304ae1e8444b867307d622940bd8b6d043605be520926c82cf00d40138b01137e428201ac0271602063401a89af02ce07640ee81fb031a00d44d98145133a213c0b781cf107222045af8c9b16d627c45b08c1f1c7a059c4d7802703560efc07e871107823b542f1826d0a660b3417e8281172e2e641db8afb118225bc40685be85030b3414082af21ba25ba17ec0bf1b110b3639b86dd12e50abe14089730e764a5c38c4281901a2422136c167031a00d401381ab077e06b44d781d9160209b40968a23031e198c0fc91da84db076486741fb831a00d44d7816703b2009c58081fb0482063401a89af02ce07640138b0103b909060d590cf077d07ee01a899d1366051427584e5099e06344d78167039e05bc0ec884f107222045b08c1f1c7a009c580812d04820e7c0fd826d0c6e05c2136c12d01be032c388810313d6179c52c81ad035619a41df86ad0cb61b3c5044241831a00d44d7816703b2009c580853d251a3d1a0fdc035135e1b0c0c6416f82ce00d44d7818d004e2c041cc84c10a7a3ad40ec816902de040486741d98d86028a0e7c02d02cf00d44d98145133a213c4418241035a009c0d583bf03b2063c33181a90316003c0fc83e907ca05ec0c6803502ce14cc1e08f47032a26cc4ce89af04da073c07881fb10c509b65b08bf316c602cc36781451c8227cc136871101e6085410e846d198109b60fc8b77020a0ce44ac80d30dde09420ecc1d9031a090401a81ad136605144ce884f135e009c580826d144509fe008800e84db019c73680f30d863f1a0ecc03502ce14cc0138b0104da1d7c3b681d903f20942136c241006a059c0d58f47004e0efc0d689b31602198c45983eb065639041668a0882cf00d44d7818d0d86059a121c0eb0c91059e1208243143a06b40b380670a8605720b3c035136605140c6899d109e09040d58f47004e2c0429e84cf04860a041df81ad135e282436786b90d5a27d40b380670d72288c4fa83e50c9201d413641fb8e2207ec39b8b9e848700d44d98145133a213c7454241806a26cc0a2899d109e090426785330a5e09fc12181191d160a0650e89f102b20d5c06f80f1225d09fe0c68035048214bc29989b3028a267442789af004e2c043ea827f06ee0772121c035048214bc2998eb5136605144ce884f004e2c041268d9f03ba0f941f480670486032c06b8c5f01e239b2121c24d22c21bdc3758958848309041298027160200a41d34241806a26cc0a2899d109e06340138b010482090c37881ff1cd6032c86987d503ba019c29a815c848327ac08c8035136605144ce884f004e2c0473591dd02b508fe08c81e124fa056211ec06702b903766cf81dd02f6019c10e8eef02b900d68628035004e2c0406e8541098203c47a381ab092a06340ee8d9f00ce05ec0ae82d5142a39045f980a10e2208720fdc145107207420b5c6f70dde1d6206ed0c51d6a14b40b583e901ba256a0e8c71101e6074206eceb502d60fa4862852d1cd203720e8c84f11022d845b58b69183e287465585e702ba05643b880170cd21cec661416b9d6a431429680dd006a06340b587210dd235742808505004e2c0451186cf004e019c3618b0902821ae435689f502ce0e6c31a8113250505ae0138b01209e0634862803501ba1b3c2808505004e2c046cf8a230492091403381630d861ae43568b0913ea059c050839b022607ea0b3c84f1cda220c0758b6b0c9243d20b1c52d20f63ad206ed0c5006a14b42808eb50a0a009c58080dd0cc6063c459856b0e52288c1f580f300ce00ac16681630736213c736416389fa1414140878f191d03760c690c5006a03742968eb5004e2c0432e81ad1b3e077401483e907ca019c4ad872b01420e9c8b0824d0196035c19c8e4505a9037675a802716024a1201ac027160203742a08f470356058c01a876901a100d60b180dd0ec200d20b1c027160203742a08f4703560fb425f8495074a0e641cf844f02c6063201ac13b0069058e75e884f0cca04ec01689eb0e2220e407e81e111022d845f98e3d0436040c76a831d003e451a06ec399073e009c58085051d6a14b406e818f11660fac511809505021e3c5e840dd804e2c0422783a50a0a213c0c68eb5099e0e641cf8167047a1bec0b5866316ee1bac37286e7107203f429f888116c22dac71e8c1f13e23b542f380dd02c605a612288f30265058e1cc83a510721414227884f11022d8460f85e30bce2d7c64d8b6b13e21b3c75a83c1099e09340ca816302d21ff416f880d06ae0d4c1a481d10c4105a61d2884f073220e44408b6b13e2) (ReplayFast.packedGroup 6 0x1ec079812d0a7a3ad40b38a2300ce1b0c0ae809d19b60e9c31a8b35110e169c70e8d4c82cf062c1f283331b2a0334088412d804e2c04031839b05a226f401b80a101e600d438784951ada06ac06e4063806e05a40b38067014200d40138b01025a0e3c77889bd0e1e269c280853d092a03d441b807b0822132c031815907720f8418c8119189e0b640d48d6e82d300d40138b01025a0e3c77889bd0a0214f403d84cb07c2288c361837682cf028401a8027160204b41c78ef1137a1c3c4d3803701ea01ec208815c825b028401b80f5006a01ec0138b0102ce14144d38545074204b4387816905e205720b4c0271602059c28289a70a8200d426580271602059c28289a700ce48a42a0412d804e2c040b38505134e150409683e1200e05a2096c02716021414096854082d300dc0b389a7004e2c042828541014203d403d803507c205a450a815c82d302843ad8c93150e23ec69f8d9e82cf00dc05080f5006a01ec0138b0102ce0e840b483fd137a07dc3bf849519be0f041258a15047a0abe1f083df1c220b147b88c4e84db04848a6424b81ea1c6c6fc88371c7a307c649906d063a20ac2f385e320ea370a0b4c037014203d401a807b004e2c04387841102ba019c361816884932fcc60f8c93043a179c835894307a646a20e7d2431dbd05a60508a2303ba06b40d58113077e062c50490cf0c6a0e9c9414167806a00dc050807b02ce04cc35686b901ea05a43b8873713ea0bc40b6c15924ba19220b4c0f5106e2cc459d8bf31c7a307c50e8ed30bc605640ae925d024204743248e730da227d20b3c0a1006a1c3c099c9bd187101ee170803700f63ad428280a101ea26e401a8027160204cc1f484b50e3607640d680dc826726e40138b0100f614141708037006a351451181d900ce225c05080f5106e12d438d815d1bc6285203dc07b004e2c044dc854105c204b6265803480f700dc01a80a11372009c58085410e360f0424a8545071e0b8407a88372452019c0ae8a1517e638f460f821d04320c742f385e30dbe49b401186750c2900de0138b01026600dc03d83a51372151203dc133009a00d441b888502ce00dc0138b0100f6028c0ee81ad03560efc50490cf03f204b43af825082cf00dc099804d006a009c580839f18660abc29e407b826601340b48035106e12d45b08e3d20da00dc0138b0102ce288c0ee81ad03560efc50483e10d9e150443981cf00f601c435b890682cf059c099804d006e00d40138b0100ce31c4044816d039e150426583e107c60ee46a288f90f82236c54a41cf96d629f45b08c93026601340b48035096a20dc43989a30e2641d449189430d6e1aac5588cd316222af45b68641242a10f41f891191149059e099804d02d200dc01a8837004e2c0412585450e26059c4d14169806e04cc0268035096a20dc0138b0102720e3429e84cb07c20ee46cf8a23035230cc6b7888505b22d8471e84b8806f04cc0138b010a0a05a40d681cf03b200d401b87130a0a04cc280804d106e26e42998167909e059a0e7c035006e1c4c28281330a023ad402684b5106e225c1f18943039e2e9c4278fa4806f04cc0b48249035a009c58085010a0a013401a84b5106e09b4439884f110200dc5b08c931286225c0eccaab11f105a675a8169031e009c58081d90a660b3476d8eec859b00d4099804d106e12d42828eb502d20f840e78501109e22045b08c9320ea05ec389802d01fa373a0ecc133009a00d441b85011d6a05a41f081cf0a0a213c7b588730e26059e0b3802c839f04cc1d289b91ed505a60138b011b3d04ce09981d9005a00d4099870f039e20d40b4802716020b342a0853d137e0e641c68a1116c238f460f8c93096a03f48358a871daa20ac2f186dd12162e5c3568ab2859b00d40138b01055e0b32177d1ef11090b360138b0107320d1490e413382d2009c5808133059a14f4177928d1ad90bbe01a8169059a009c580853d02660aba166c1cf006a00b441a839f07320e3416689a91a72213c5b08b6b16be2d8c5f98e3d192627c464d871b01fa12d48368ed520d6040c18e907504b60bbc4f984eb1b22159c0218c0285df33048a3821a859b0e640998169004e2c042a08035055f48a42654133839e00d4016883500ce028c619863b02660e641c6888516d629f47ac9279006a20d44428b6119262d8c4d4884f03f504ce31d8095026631c40b482ef019647320c9c275132905a60168193073214040e78505109e00d480d8b61192638f441b852d1d6a009c58081690e1e03f425a9075063a250c12b88970b0e0faa0b4c63b02d10a062b389f2832705a431d8035039e1414280802d0e3620d442789bf02ce3c1a0b4c02716023ad40b48193050205da0c9c2af004e2c0475a81690a02073c28284cf006a0e7c1cc802d109e406c5b18b5f19362d8460f8e3d17e620dc38781d9147e127c2f182cd03250abe0138b011d6a05a41578877141205dc3a785330f010abe28081cf0a0a213c01a8067014630cc4418b6116d62d8c6498a7d1eb20a04299839921221e0c43c81fb896a20dc38d81fb20bd0a060e78c3300ce1404282884f006a028c4418b6b14fa3d645b08c9316c63dbc755883520be1c6c25a81fb9bba22f4146857b162505a60968c7102d1073e0fd85050a02073c136ceb5004e2c044de83a50a8e0f843288d9f0492)))) (q (q (ReplayFast.packedGroup 6 0x12c01b81e503c6079c1854037846608540ca87f6806b02040058027245637d45b48a1714ee285460f8bf313523df43ab877d0f021bec31c8c731ea206cc1d5804b0a821ee420d8b0105760af423389110d0621fc412897f1e4a0f2c10e402793523df4040800b1dea21d407a815d1bea2da45eb863903dd002e0138b01006e018c0b480ad001614144d4875b0a821df42a283cf077e35b41f083ab144600d40a7814b18b2094437b81fe806b002c2828027160202b44d485410eb61df41e783bf07c227b4511400b815a018c01b8169006a009c5808051109e055c033808100ea01ac0ee8a2310ee09040d5800b01660efc4ef8a09031e2bfc44186cf0e9e2d8460f813f106a03cc38d85e3074e16c431985bf0c4a1ff46954157815a05a401b80271602055c33081ad10ee1d540148dff0316009c0568157160221dc0288063006e18fc58481f9023217145a741f9909e3e8a0c5c05100c600d40c5803682af018c0288035015a00dc0b4823d02ae062e079884f106a37aa0abc8790efa1dec43987f90c7d04fe31f8bc680a302b40b4802716021404028818b00ce2c24048815705da04fc1c084cd0e99062e0ee8877048206ac09f83bf141207e43a7825082af00d441b8157110a018a0abc03701e23782028c50100c600d4056803702d2009c580808100a20efc0968837096a03c44428b6116d62fcc71e8c93143a0c7418c815704ae0b6408c818b035208f412881e1049e35bc1f0853914461df40a786eb03fd093e17089430436225c711423d815a13320c5cd9f04a6063c76d412d8702350a028c169006e009c58081ab00a2053c0ee40ad82d2018c01b8035004e2c0438980ad01e204b4166818b029e1b0c0ee81ab1ada0a0c29e823d0701062e096800b074e009c58082cd006a00dc0318169015a0384075818b04da1da4127812d01e603c406f871304a609440d581e103f203641df8d6d0cc60f0450482830cca019c168888316c22dac5f98a1d14fa056c7ac8121180a33c4271821685a3211461b426d859a04b40068037015a03c40b483811dea0bb409f8f7312fa1d320c5c12d006e02b407980f101be018c01a818b001a002c31585c5074e4adc39a826c859b04b401b80ad01e6037c01a871300c605a40138b010a0a3ad4280823d001a002c31585c5074e4a14136cd690b1617dc4e785f4847b02040fb412d806a1c4c0318037004e2c041208067161204b428281f70a0104b601b80ad01e201446b680271602090458486c300c6019c01a8713050614f40fb838080a3009c5808241077213f40d580291d7a003c32f805121a902b601b80350e26018c0b48027160208f45a3815d19b637d459a8b690ee21cd405680b304822c243619015031614144d18c6b0259090612081dc815b018c01a8713006e08f40ae8cdb166a1dc43448df516d2315c50a8bf3168e009c58082cd092a128425980ad04da000410a866d19f2062439b8af10a0a220c29e900107010b3601a8713006e05a411e815d19b62cd43b88689142e29dc50a8c9317e6087410c866d0db609b432d8b11076611ec5148b73127a384c7ad8c74815b00dc0318169047a05746fa8b69142a2fcc01a8713004e2c0424a84a1096609b410a817b0cda288c6cf8cf103520044056800f1106018c01a8713006e05a411e815d19b62cd43b88735168e21140c585050506122408285c5186d09b603180350e2600dc11e815d19b62cd43b886891bea2da462b8a1519262d1c0138b010db607d45228d2d15661ae4441884503164004482423d806e00d43898169004e2c04033807500d6077451181ad035605ec1df90cf141202cc3678b1f148a08f40ac8a1517e6087410a84a103e908f601b816900d601d40338027160207740d583bf219e02cc511817b006a1c4c031823d043a294c65c8c570496220a11ec119006e05a403a806b00ce009c58081dd03560efc86780b3163e29146028a83000e282c0d68a0903f21b3c511818f02f600d43898063096a128427181f5219a04ac10a82510512293452984cf0a0a331c65c818b11020d4c41182e68317211403180271602213c1648501070214f42e38d6d05da06ac11e416980c600dc01a818b059a3454168806706ee05a47dc88730e2607de4278fcf110639b439b873b16d603ac50e8ce682d30b4471981f701be0b4404d82cd074e13340b48ad11d6907de031818b059a0e4c25e884f05a2358c0598067006e00d40fb888316c22dac5af8c1f143a326c13681570232133417082f11bda05a441a85e30bce133c2a782fd13be2cb20b4c2cd004e2c040b4825285fb152c4278db10dae1a243a342f1899a0b446b182cd004e2c04082862d0ef62b445d042e18df61c6c54d42d1859a009c580881703b90b3601b818b004e2c0407882cd144605ec32a803701e200d425a883700c61c4c10e8a5319b62a3465c815906320d1c44042cd806e018c16680348317018c01b8035004e2c0428083870a7a062c26583e114460b360338b4683170e1c28080271602321c0d58d2703160772125c007180a282c800812a847b14040138b01070214f477a825317aa11d20c5cd63027e0bb41b941698356321a0b3c0e1226904b60138b0100c635b429e82831cba0e0203dc02300f502763fe87da80f703b418e4063814200d40138b0100c60e6c16889bd006e) (q (ReplayFast.packedGroup 6 0x7e659a8cb918e62cd465c804b167628740ac815d1106211404081190c562d4c31186250b1a07e40c1859083f318ac5bd916483bb2dac5b48a1d195600dc10141ab926a0dbc62b883511021cf480092951621034e16f884906ad031671e8bf3043a0c740bd825707d500de0ac815d00ea47d2013c00b004e012c06281ab03ba05640ae811f023601d44ef80370d5a3ffa01bc00b0096009c44480c503ba05640ae8075025a47d404081ab01a600dc1018b351972221444187ff04123bd44ce90a5182620c40fc42098016009c44481ab009603140ee815902ba01d48fa8203166a32e44428b3117e60204033811901a600dc2cd8503133a21d441c862b179619743948b9318923fcc24a918102f60872101c6ad0ee21ce489f41dd8016009c444804b018a06ac0698037142a285c66d8df517e629dc59a8b690d5a221444187ff108a080c7a881dd0702046408f811b23aa20e410487710d861cd411486b90c56055c31292550b1a171413f42098e021c347ff89f513be2d0c03a825b0f6e0ae2101ccdb166a012c6dd8fcb0e221b0c0fcc15703df16242c6832283bb002c0138889009603140d58df516d2220c422888519b62cd406980370a063d444ce8381107207743b886c30e6a055c6c385890b1623745bb8443082e312424a80dc83bb002c02580c5004e06ac01b80d31ea20e0428186ad142e29dc5098d29142a2fcc37d87010e1a3ffc6248acf092a3d1c1f6876f21b600040358d5f158a29640f282128357034c01b845d135e06ac28185411e8e234c626900a835700dc06989af1dea002c0138889009603140c18b6b16d22874655815902ba3f2c08c80810e222d4c31587e310da364a0c1c73f009647548e790a516422b0c6098b4314fe2b840c1811b025a01d412d815d142a284c66d8e3d1a522cd47e587110e021c344fa86ab0d1e155c0128203041e08dc18984e705d1060e85291d5239e2c8453f8b430e7e012c0ac8a151426336c71e8d29166a3f2c380870d13ea1a3c11d823509ce13b40f1820905d216940f9412d823e046c60240d3806e002c01388890096031438980d316622cec59a8bf31926287465c815902ba315c08f811b00ce01d46028883108a04b422e8a2302f6087425a8905214a28b2096c00b004e222402580c501a62cd465c8b3b143a057403a8159023e046c4ef8883108a272c532808114fa00dc4428837106a3bd44df916d054d034e0138713006e002c02580c511123f2c49a85030e6a482c0c18ef50702268c36180d31602110c1758d1d0b8e016c08c8143055616a4584858b2539034e013800b11121c4c7e5803703063bd44d186c3070224d49058503009604b429e849501ba104c01a80d306ea3a6458485a906520f320c1c00b004e222449a873d0e263f2c02580c5168e12d403a806b0c8a2d8410f40378016012c01388890346302450a8cdb1bea2fcc71e8c93166a2da40c18037035624d47ca873508ba0cbc6358d6d0a8106ae01b800b004e060c444804b181237d45b48cdb166a068c0628f51075613042a08b011222393c3b888830e6a1a0a01bc00b004e060c01b818b8346341427f88890096302466d8b35097e35b464a8d468307068c0258889133a3e544d140378016068c68284f91602293c26780271112012c6048df516d2336c59a8a1714ee284c6948123018a3d0c1d5803703061ab444188450316256c4a986fb0dd21cac4c386c30ee24a64315876d0bda18920c5c3c111622f8c5118d9f00ce06547ac823b04661ce40f28a591e5d060e682894f115a30ac47c890d14bd00de1e0804b181237d45b48a13198e34a450a8bf302461c4c62b803703ca078c44188b7109a1e2c7928a85164905a63158d6882af18ac822813f108a432c7d0413f8c564634584800f02922afa069c119255e374201acdd101a60dd2013c00b004e012c0624027804e00d4056c9a90eae2f32031c50310d62c3c2a04035804e002c0d18035136a21cc056806310a102b60058851106a20dc841810516f62c242c68d1a80c7012c0d18b41110a019c03a806b16c22dac5af8b6317e638f46498a1d193626440ac811b23ea001c6028b1914de018c68d8dc10b12163425a810323020c748358ca523f605ec15a82470e8622fc495821c80c7272c5708c05183e1c6c12485e709c6109446088eb0cd224b418f40358016009c0d188511dea012c03180351eee22145a08b6117e6307c4bb4063804e379a01ac835107226d41c08f28804f002c01381a3006a26d47948ef5071e3df40258081009320e45a040358016012c0138081006a05745a09015142a285c41a882f1046212c5f98a771322276c5a1878b182601440318049043a086408f811b03ca277c00f818305720af41f881f280c71ac41024051894212cc49981f3084a230447540498102012c5a08823105e40544258b4302ba28546498bf31c06087410c81e503c6014402484ed174901463a1896319910126040804b168220bc411901510962b0c532878b02ba284c64d8d29106e08ec0248185030644c2024c081254601244ef40358016009c0d180a11a5e0b8c77a40279352020400587571efa009c9158df516d21e0431c8c7313521d5c3c086390efa1bec01a8d05078213e458084cf0102002c013922b142e29dc5098d29142a307c5f981231efa31744a786871eb2) (ReplayFast.packedGroup 6 0x1b1c4d786c518561f8c7248d0100c6130411a807d03160bf417f80f317ce39b439f8307909e051217fc62b03de170c45a861f023221147d142fd98561cd45f3862b03de170c17886fb1c9e2784463881516f61d943118b3d02910bc669d8fcf023239920c5c4c1135e21bc4868fbf1a92255c4a98a070c1e19ec76040638d8e26bc3628c2b1c923404178819f05fa018c1d585450316151a17ec5050ed23682178ce491a021b1c4d786c523a6031c27a84b704121cd440542ef9a020b8e41b86c50d761abc38784b5096e34f407e8bf31c7a307c10c85e70db642d437f42d190da1e4c77f837c859b220c0798de0855b315c1b782a784da1002121c84f0d761abc03e92c10e6e46cc4fa82a716d628740ae824302b50a9e4408c57214a208c60941f983f224d214bc14b1ee50a0e0fd80e301da09fe3248cfb00d2056a0fdc15d02b201cc32441bb95c2156a0d5c06d1d45069621680d399c607ca056c235006607ec005802d01fa1c6c41b84b5015a06940698b6117e638f460f8c931c0612746a7831920d62a1c519880f0bca0ba437f8ae515050696056813d071a08d401981fb005a18dc0d284b70e6a1cfc90586271d32268c2c5858d082a0aaa0d2c38d006600b44398bcd03761d5a069caa9046902b611a8837006612d4005802d0e3607ec3b580fd0f9a02b45458a8f1c7a2a3453b8a55160a32ac5b08ba71a9e034c0d2843b0676445c43e806f2461069607e8873179a06943ab40d38e3606aa056c23503f600b4005827f015a12dc39c826c815b08d401981fb106e12d4836800b005a1c6c3b5827f180a049c07e8ed30f9a02b427780d310e606945e6427f83f600cc11a802d04fe002a0fdc637074a07ea13fc4b501fa20dc18e825d1056304c38d87cd1da62a9c5cd900101fa20dc38d87cd096a21f45b08b6b17e6324c2018e03150e2314485426d8d761abc588424f8d8e002a019c0a5073e18dc019903c848f16fc11ec17d0da100ce0168235185e02941cf863718ee08f41568aef02ee00cc09d87db0ffa16bc0058119107203f430c87810ef626a44da86fb109e13bc25a849f10fa28045b08b6b16c62fcc64989f11322380c835833b06b22c4414b423d80161b1c63b42358732087a0d2c7351072213c005871b034a1334277887d096a1dac5b08b6b17e638f46498a63043a353c081877512863f647648127187906ee1568637027a05dc7d58c67011a033c066823d0376211411a840e847b13ec1b984070a8906ee1568637027a05dc7d580cd019e02340dd87ed046b4a0431141bb855a18dc09e81771f5603340468735043e20e44368d791ce21e541b984cf03763ae43328bcf185628dc6d841bb8376002a10fc2ad0c6e3c440838fab207907ee6978d108377069436384f4835f019c041863702e2032c0d786f51b16162409841af8c422d3c098c58d037100c64d48a98804f116c43985468017087c12388370062028410f871b001634bc01383a51112194460b8845037638b434d8c6310ce217c07e849f0f2a1f7c09881770c3a3cfa098c0fd0e36019c098880309de45544b98db1117a230447e889b1686186c0f9413197622ee45d98c9314fa3d640fd4095847a0ba2018c21f049e12d441b8031004e00b407e8095071a140c43a813d05de171a04ac027043e00c4005826d012a08d44d48b4c812b002c01381bb043e09b40168031012a05dc05181af13520a0a04ac00b004e087c136802d00623f4409b8131012a40bc017803304fe2c0427c82a71b9226a40d78f3c854f00c400580270376087c13685371e7a09b401681af05071d5c79f427f804e48147e8426d805a18dc0d7863a849f009c7f28031004e0e6425e800b03761b0c31b40859e56143c0808c708063002c01380851866091c0188aef041218ea018c027010a30cc1cf8459043e00b441a800b09de213c4408b6b13e2093c1b1817702323f441ac803109e1091e0138246810b009c0428247849e3f92042c00b004e06ec10f802d106a22145b08b5f1c7a307c6498c9b049e091c277884f2026021413686fb0e1e1c543818b1104fe175c0e7427f8a9a20f2136c4ef109e22ec41a888516be326c8098b6313222dac4f88b611926307c136874104fe24e44a1895f09621af44758425229509fe44c889b13ea146c0928c4319f603ec2f3426d89de213c41a888516be326c8098b61192645544b988c11bba12c435e914a849f009c00586370afa18ea123c027071a00b410f8f2b01be2a1c25a871b120223fc18c8a330bc502160168835014613bc427887d16c22dac71e8a7d13e2091c51f8ed31dae034c0938125010a0d4c18b8289229102160168e3d1da6093c00385ff13fe02147ac424f9c7a096c4a640d3906a213c43e8b6b13e22d841ab83591b22034c1458f250bfe155441e4247909e04647e8835706b2034c6c7801105ba0a2c73e800713fe021210fc21f048d08f65428b9c843f002c013821f047a3f9210fc00b043e2224123421f843e002c0138209048f009c31d8f7e84131cfc104423d8afa18da10fc0271ea208d44ce821f221908d601383a5001606ec1cf838d07321ae4356802d01fa1c4441c84b70f9a221439c8b6116d62c44559865b17e638f460f89f115f247f408185e30b7e2a9c16f8849051213a41a9421f804e3d441d283990e6a1d5c104c4b70059))) (q (q (ReplayFast.packedGroup 6 0x10cc2178411082a3ad443985451a2a18241c3839f106e03d418e8a8f1c7a2a346fa8b0516c22e9c69b88730eb60a0c37d877c850703d441b800b0bc6250440686dd12160a0c5cc4411801610bc21983c10836105443984111d3a0e1c2a24411801610bc2198c290836002c219841510e610bc208839f0a8a0f04682871b106a213c8de9214882b0024005441187860f140058433085e068c4d18123070a20dc07a831d1dc60562201c5270a5613542168a5887fb25cc3d9897087e3107429443e58e1e20dc25580f502b200fc1ef8b07167649fc2f18d4d0cd2005c344823c87bf00fc5488add063a0c642958527078a005405e897a879f31946848f46855704640ac813c80b724346488d490a12263402d8375119e234c15543cd81de497a1d5c42b083e29621d2caa1159613ca1abc50905410d264178cba868b126c2538a58868709d48eb432f8936498a195ce170f250c8e484896e860f0dfc5ee886c84ff0ee41558e1683f721bc4cb8fbe833f07ec07780e504fd002636386c518ee0c8c0318d01065600241d6819e805700ac054419f860e002403e8063086a067c36386c5016230ac648832e867b011415d432f8672095c15e8a7b1bea341a195c063001234040cf86c70d8a31dc615843500fa0c1c1918d95066e095c64882bd14f629dc6fa8b6315ae056c441834f0a510c8e00486c50d8e31dc03e8063086a1f8c68080b101be3a3c7368dab17ce12b44b584cf0e6a224a18bc0cf22062f9a185c06705da1fb42e382c1099e0cd419980df092a382a183c063001202c424a80f31d1d0bfe0a187ec85fb1cd439f862e85e721b43f642e3a14a304a153c2bb05331edc441413796862b0c4fa8ae10dae2eda046c84d110500260cf86c70d8a018c058863705320024006808d0b1a04dc2d78c77196e1f8c61585770cbe19e433f8d8b0e6a0a9c1718b6b16d22b7465592770ee21254387895a85c722144418835108a254440d8622854f1cd41538885110620d44cb884f0706087a153d05316d10a6636286c7196e1b1c362819f18ee3c4c31b82e3053215d459b8063086a02c426e8a9f195a2b6439c8cb9054e0bc6418888485330b8c36280630d8e31dc21a863718ce3f4414c82f105e6169c31342f380c61b1c3628c7705320bcc4228063086a0dc2179c4df25350bc639a8cad165e13743b442998d8a319c7e88fab05c6018c0cf86c718ee18dc05886bb07060bb414c849524ee2b6456d8cb919561dc439a82ef108a21d44368881214a46cc3ca8c3085df171c3f686270f9e45a214ccf1305310b8e38880b0859b22b4454851111250ab63f1889285330e0c740419f8d8e1b1403180b10d761abc0cf80df1a0220e4254871105322b5493b8c7685332fcc71e8c1f0432423c18e85e70bc61e842ad86df2169072e20f9136833f072c6808e49016220e403186bb0d5e1b1c21a82e30092067c14c8b1123661bf43b891e516690a664428b6b15ba14ac29484970946136c553429781f640e2121cad515b2307c66d85e70bc2056437e80bf1805072e36286c7048632dc36286370396019c05880630d8e20e463b82e3033e09b409e817084db137c42782990a51090e36286c7181d08f605f86d7180506ee01680a110de2cf443640b18162018c01686c50d8e31dc21a807d221d06be866862081631b140d785630abe158403180a1005a18ac3638c771856168421a807d0b8602c44f086fb05e21cd445a8c37074e2eb443640b18b860284016862b01be2dec6b28e6d095a211417f86230e6a081c86680b1029106be03180a1005a1b1431586c718ee30ac0c5843500fa170c2fa85f101be2dec37d8e6d1b5616344b582f0831718ac3f18c2b10de170c8ae85f480c71b1436380631436062c0d781bb0d8e018c362815f143630ac434891b1d4d06ee0dd818b02be1b1c031845b021234041218a1b05d6322422d845107023962104c3371d2a0cca0ddc6c7031626bc0318a1b191209b20c5c15f0d8e018c22d810900fa34048e98b4711ea168a0afc6c700c6116c084807d1a02286c233841b0d8a1aec357871101e6057450a8a1717e638f460f8a770412057c41c81030bce178c77c818b154e06ec7308c12837720442d9831719a6096c0dd418b95ca2c4411e855a82bf03cc0ae8cdb166a1c44166884502be3f2c183415f991226bc50d84451222062c477815e84131b1c031845b1a02042403e80f302ba37d45b48c72835f0bcc615410982121b1c68086c5046a02b4104819e82131b1c0318a1b088a114422d841b1a021b1435d86af1d6a08d4016813b0e220bbc07e8839028a067c4278881018e2d845b587350e6e322c5f98c1f14fa42bc66981e1042a179c0d78ae102fa0422136c6c5238a30aa063c71119a1018e0638d0100c61b143638c2b0ffa392435d8713052e20dc25a888516c22da471e8c931956250c49f89350db209b45cd8b7312160ecc23c89c711490a5e0638d0100c61b143638c2b0fc639244378235052e0bf466d8df5166a2da449a82ad110a1cd441a862b0b86394c61b814716f50bf603e815d2492037c07987690b8630da14bc9a31ded031e68080631c921b140638297048608d214bc6c50d8e30ac0638c910702018c6808e491af208d414b873f03f1031e68080630d8a39248e982ef018d012607a8048831726bc758806080c7) (ReplayFast.packedGroup 6 0x240c32b80eb00120a6e005914718d20fbc29540438cae1cdc36c80f30142012c07587130012002c6348ad515b2324c65c893d127e05e43cb83d30312287c5148ac316ea31d44748883109a1edc289804285331c4c2958adb19561dc4344800915b232e466d8ad519262fcc267829b042e086433680eb01e602840bc83490e6e1b6449e893f0f2e0f4c0c49147143e1344561829900850d265598cf910ba2e5c1d9893d12ce242a14dc68904561b6c23983490402038414d83271982259c522893d11462aca1a4c1590176464a020c7130a562b6c65587710d122b6465c8cdb15aa324c5f983b1076a010426784d709b60fdc02186db0536056410e815d017600fc739429b81e60804050832702f229145258ab3173a19ac4e840438e2614ac56d8cab0ee21a2439a800915b232e456b8a7715aa324c5f98217043219b406f80eb01e603c40c48cf90142289451486d914d22dd443a84bf18ea27243618d990c56459415b881b0fb501061da83b10e2614ac56d8cab0ee21a240048ad91972336c56a8c9317e62b4c1a48217043219b407580f301c2062467c80a119e2289451486d902f22dd449e893f18ea1e5c4718b430536280c020804302b50d2656c8cdb0692038405d815886931c4c56d8cab0ee21b6c3448ad519262fcc0fa8a4514962acc5ce866d0cd608744a1893d01e6200448580a1105e0d22265c713043a03cc050821709960ed41f78c6915b22b6c65c8cab02f21dc434486db064e29145258ab3173a19ac4a1893d105e242c1a4c3491641132e389821d01e6028410b80e103da0ecc90a83c90996208c417893d16861b841938a4b173a242c425834912ce3f3a1a4c0a1109615ba0f6c713069211cc0f6847b18d224f456d8cab0ee223a4335868919a62db463a434989ca132c6608acb0db61b843b8893f06922cec59a882316862b7465c8883214a149c42684f28997291c26581f289d33acc89e44e594862a84265c1f507921b8449e44bf98ae09c225ec20718f2224a1a5c831107209c2123c28b00de0aea0eac07d1cbd066e11c823303361d120a6c84f108a002c0ea800d082a1d5c248807d0096048c0a98a151426285c5f98c1f14ee12f41a584bf106a1c6c2f185e7097216c426586330c4a187c2bc858d032e053405982470bb23be42aa84231b05091e422800b109e07540068415092201f4025812302a6285460f84bd069612fc38d88350bc616c43ab84cb0c66189430f858d029a02cc5f98a13109a21243c5900100ba2bf412344cb801a213c0ea84150922012c25e800b00fa048c0a98a15069612fc38d8c1f106a179c2f18a13109a21246f6854f0f1640042cc819713be1acc2da919080bb189430f857900ba065c490814c897f213c3ab88450c5a12fc3bc871d10f2332c4218ecc897f18b47cd887916a6172a1a5c4bd0016213c0ea800d082a124403e804b0246054c50b8a77142634a450a8bf3109a212421d86c10d6a0aec15e834b051612fc38381e70466070410a44bf928a41e47c044bd909e075420a8757097a1c9c5d744bd909e075420a800b097a12fc36488d319963d1c62e85812216198a25fc1d5082a213c25e8757097e332c24544bf83aa003420a884f0922002c319884f0eae211424586610b1227bc7a98f0e897b002c4278757108a2ff46c3890d121e341425e86c90c66122c2c48bd8897b22b403044918eae4432006c1d50016213c282800c83ab002c4278063135100364278769108a1a0c6c3816b03aa003459581470de64614128416b8eb205ac24880d089731284258c1e5043112be439836689274004096811d0242092a243cc57011a1e2c424888288f32b745ad8478890305640ae811d0242258223cca1d15ba05640ae928f089e047409091ae87d710dc21a841b132e11e4487891108321e6445487a90f4e332c4698663077e063c342894b07d511e621b899708363efc23c88cf11a6120445484c5115a1e4c33183bf0eba17346cc84871041120621b841b08f2265c7df85a309121204254889f1b31122e62e8d408913265c52f848598ba2542240c9970ed21d5c3968a5e88f3265c7df88f91a262ff220cc90d0f261f044cb88f90f321314456841888eb3d1c46984ff19191176840887e88b312b438d8c69106a496a228c83701fa1c6c5f98e3d1926087410c831d150e250c370867724da31bc709443d936226ea208c4770182330215ac0a101ea20dc38784ab05060024772843d02b2057401f84510822250c00a82b5174e021c58181be88a323a461480811afd10f62558837142a336c71e8c9315b22cd476b8943127e149c3b8866b0db20fbc34489cc8867002421e8433001510f6005870f050610f459d87710d1230a420e845909a2147c52c8451142a2fcc079905d043219b422dc6db0cb51166387800b087a2cec61487710d120a0c22c849b089e2b5456c8bf319b6497400580f320ba49ec10c8cef0cda00fc8c74459801630a420e828308a2336c56c8c68887b002c1418a1d15ba113c21e845183e633d492e86491895113e24d88f6879b275c1e6844382b2057408e81aa887b107461444338d8635fa218c84f07123152212c4e10c510a0e1418429085a30a41e483c3084910be04790b8884b20d438d8aa2882f09d400744118e1e20dc07a860706390a0e1e283c907860ecc1e0841b0016)) (q (ReplayFast.packedGroup 6 0x32fa021ca77131e39fc15c80230b3d00c63898a1d14ae057410b80eb008633e200cc0a106721aac35b8019106e12ac4428b61223e2daa00cc0a106720a4c44b84ad0e260064295804105322b541b88cad1926258c49e40198d561c4c00c882f00610a4e355808101420ce414984ad0e26365c6b2804100622b5c29d80e101d60a644178a7714da277c73f804519c90a4e0508339138a106c47c88430f821e4c3ca80198d6e1aac214841d2296271425687130062208c1ae8883202a2d8400c829286bb212c276878b16e2447463e8c7486b703b4096433980161b24193c41513b50b261448ec4848b037c73641b7805206dc3168244836f012c01482c90c5a06da164c00b10f2019c03f8534836f095c39187271d7206dc0a481190286003c0a98275142a20dc25a90bc848b012c00582570e4601f421d82bd14f637d40ea8eb9023206de00582570e4e02840db807f2346388441b8a171e6229dc21d82bc836f21e42c486270f5221b20c3c02d0e4e12b40c08a5317e6336c56a81868303012c39384ad10f21a1c37d84b91c0608640c0821c836b012c25681b7124e06d41bc423fa3ee07fe5b58884836f012c25684390a5606d656a8ad917e6336c8ff84f6830b21141648624829f12b421c8d9715aa2b646498cb9128641d4835889913ea0316276887c806312b4040888516822d845b580eb17e6324c56e893f128641d493b912512022174696832680531c8c39388790df6061476d80290296002c062850105ea1a1c050825304a206dc0f0852d106e03c410c8a5314aa336c65c8ba91c4218fc0188f8f228a2254425887c818b191c09c869c80531bec43c87270e3a0bd40c287231db600b4014814b029e07fc43c86a5036e06d437d87270e3a1c8c76d80c501e235f40f0821914a62fcc66d8ad51c4214ac21c896883ff21e437d87270e3a1c8c76d814f0d4a031407880a1099e144c122852715b2336c3168f7d0c4e388431089c11f25053e06280f103fe133c2938ad919b618b40a588131c421622062c4c901e220dc0d6814f018a07fe3ac823f04a50316267850d0a4e114c56a8d9f07d203120a7c1ad014218b40a59279102630048b090af13821624068cd9d029e21da014c02d0e46061476d871d0e4e21e40ff81ad0a7200a428689d90eb2094c068835d09060ce2014c1ad0776034401483d706720d6c6ca4029835a21dc0148d9f1bfe0f8458482ed067114e61bf89d921660eec2298d63048107fe016872705ea21e437d853915aa2b5c56c8bf314ee336c65c8d8d03fe0dfc8598335192214f404f85348a7b1b243ec41ff814200b4393818500fa10d40ff8e2103b6315c07088830576112e022824a83ff01f40a5862d0e463b6c43c86870e3a1c9c37d80a11b3616242e28b530c4e112c422886d0f2a07fa29dcad919722b5c53b8ad5192605e462b82a70f1514e617a852b24ee10e429bc37f1ff106160c2802c8a6310e467644ffa1f636520c2c72705ea06145298cdb17e62b540c3800b009621e4710804b02ba019c29a418780961c8c3938c6906f2133c0ac815d0556046c95780670c5a2f2c2ac89a119c643a20c2c04b0e4e0bd443c86870df612e410c821d1c0613fc0c0c18113ea2c440c2822723ea004c705418582b233bc66d84d915b24a7c55341818e4e1bec02582190a62324c0508e03043a12e443c8687030e060433b8185128624f441185370c8a242c08f8b97076e136467745378e4e1bec025821903c61c8c43c837915b23ae466d8cb902ba18b405080670a6a06ac44182ab0fc114d631685890ab216bc2b0886c8a63012c50a8ad518d2089c0ac44ff85ea012c10c81e31c06087425c800b09ee06040bf811f00d227d45888a8117362a9c1f6852d02a6285471e8c9309fd14be76489408a5b0e046b68d9489ff20dc18c893f05d24384376442388460a3c15d44f784320874701906485eb12d425683811c2907fe21d84f710fa454c41b82f5057629dc56b8d970a0217f40ff42f5887620dc27f8bb917562e3c360828705ea365c2568ad515ae34c45f98a77125222746c682bd04e2299456188bd052225bc26a8cfe89ff29f456e82bb1b2e0a1c17ac50105ea07fe0ff91cc89ef2d845b58bf314fa2b7415d8d97050e14048e681e103fe0bd425a80f1043113d6315802d18ee30ac2e185f50ac6168409f8623167a0e9a278d1cf214a3fda276c84710962d0a275cb530c56197430f80091d71139643a837f09ca358c17682cb0fd9139643a835708be0dfc26587d906fe09cc16282d7245209fa265c2a310b61fb225fc2c10fd910fe6d08c8087a714ac10e83c71ce502de10e8217016e11cc1dac6db19810d2652d8129095a14ac472871306920f241e383b519260a4c4a1883700990ed638980a1095a2cc45b087710d6e1aac7a583b38db21b6c49e8c1b042d0d2605084ad0a56113c0948a5b18d2135c4728713154e07cc67a8b2917822d845b58b69143a32ac3b886ab005a1d24149804309010a4e2568bf31926132a021c0090692195c32c80f30142038407880eb0e26002c02183c70032062467889c9144a28a45788a6916362dd45608c7517562e9c53e8add197231a41f786cd087e01b4149888480870804025871300820a640218cac86931c4c36c877116762b741a4817f078e14ac00543498e261b643b88b3b15ba) (ReplayFast.packedGroup 6 0x8e6002837f038e006c0a5823901be2dec70582a3099e3acc6e84239847209cc29b41c7817a0014033807f08be21dc0e9415b838e220205ec4150d8602f40ad801b042304ac4ea80a0817b1b0c00480bc82f3130c51540bd82b605e4050801b000a0a7c07880bd221e057470583ef142a37d426a8bf31c7a2da467a91cf078a0f1c1898213043a1b540608a48838f0a3c5b540bd80ee01b407886ab0d6e02f48e78883110a20cc0e340bd81e22d845b58bf31c7a287456e81590a56149c1f784d519ea0f141e38313043a02f45f541c7909613b43c58c1313ea277c8d9870103d6071c3b8415b81421b0c108815b00120d220adcad901d7336c65c89d704d2056c0ae811d01d60a72134c077110a09a4441882f0356124c0708158852702ec12542118422028400d8005065a0dfc28987e510e242c45bd837f05260ce61bf913d06862762196cb4700da0c9e41b80f1168e1c4c4428b6116d62fcc50e8add0432056405d83d28423028400d86c313aa0842173c6b72365084610884c9053f00143f2814b10da44f43f2886d06fe132c5bd82938fb232440b24211800a02841498b4704210a4e050801b000a0844078883703fe0a3e50e83df02b108460a5837f0fca21b489e84cb16f60842142d031110108e60a584e884230dfc68b401b805a006c108822d8d92002a10bc501028a052c8e68251137e1da2108c327003712b400d80468403117c217401b8d86006a0edc44708a60efa00dc1db000a12b4095801b115e02820edc6c303b507b6424884d0f15076e00480a1095a04ac002801b109e220c5af8c9b16d62b744f8851f07861adc24c84a912ba245c67a811d06a60fd44b78975101e46cc54182e68037052c25487e506fe2c8c43684ca800b00b40ed801b0672001402590de83b700b400d8339000a10dc050808103da2dac44188850ffe012c0ae8dab142e13642698a77057a0a9c1e5879b1aed02d62ff8354808b02042958ad715b229dc66d8cb90576076c1a688828037006c02280478e4e232a022c6c30009006e0168339000a02842568081086e437c6ea8ad715b229dc66d8cb9057a0aec0ed888518ae0a9c00d8045016a0f9a002c005005900661428418800b00140408339008e006409184dd19c900660238019000a034419c8081009647ca023c019000a0204050833903da2dac44188450096057466d8ad9008e213c26e83eb0a51011e0028081003207b45b58495008e1c9c4d6895b098a18b423541f7915a2444284832c83db2874025815c808f0064002808101420ce44418885009605745098a1719b634a464d8a7715b22cd402380d18d2e142425e404780860204270873f1f9614a400486ab0d6e10a40238239023e0344909846f170231fa023c46d0daa2732021c4d907e10066002808101420ce400c804b095a05747368b411c1635946fa8837104620bc269842916d2010c0f980a118ae13b44724043810207cc52c8a6916861edc3da804316660dbc65a40198102136420e85291b562b5c56c8a7719b632e415e82bb03b6221462b82a700360a3c08d83e6800b00b402380a10672006407b80050e4e26b461f40f7810610d42568e8f24ee03840758ad715b229dc66d8cb90576076c4418c570895011e00c8339086a0284004862d115e249a00cc02d0032011c07b8339014204ac42784df2566020442781f704224052095c6970a2212f2023c019008e03de4d68f7c808f0064002c17901420ce4002804703da2212023c0a1067202040bc804701ee03848468e6d1aca136c26a896b085204aa023c0a10672011c44181ed96d62da456e8cab223a449435b91b32579011e0508339042e02041008847109607b426a8046842f02042148b5b15ae2b6453b8cdb057601140ed41ed83e6296455381ed09d9011e0008081067233942938045008e2b5c53b898f0572167c3d0866917dd080626d841d051e45e429340f7810203dc1008883202a2dac0758f228403135426d808112d604ac2148b5b1aca2b6c0758cab13be4af2095c84b03e6296457592a909d903de6728e0b025603ac506400581420ce4040849501ee00144428b4116d62da41088add19561dc435586b70e6e46cc32d8ac909b6335207bc9970d2631e42d18513123221c46cc89471815001619c84a509320284040817901ee0014070815d1cda285c53b80d109b610746d540d1909607cc53880d109d905e628984bc81ef020407b817909b610741478a2082f300042528499159229640f68c5302f107b63cd817981021aac35b8fff23664af469d8b3b008a08b207bc0f709b610746d5852906e203ac56b88471096301453b8c130f360af207bc4a509322b240f98a0f180a29c409580eb02b639b450b884b09da29dc068c29f0f360ae200cc019005902de602914901ee0c7200ec0bd016a0c6200cc0a10672006400e834915b218b465c8c25110500c64d0928a803b006431684cd11c2052c43c871d035a458485780d0803302040508b470102028419c84ad0e2600642958d6500822b5c29d80e101d60a6453b89df067a339200cc713067212b435b86ab00320204050841d085200c457a8b3b16d62eac49a888318ae05e459386d918ea2db45b98b7115862b9453487b70f6a167c021855d003a285c0ae40318e2612b450e8a5715ba00c40ad815d18d202ec10081ed016e))))) (q (q (q (ReplayFast.packedGroup 6 0x3460a88415005a0344095812309ba05448c4818a82a300143158151124d062e0dd8151000a30ac0c588690b86157c2f78e05186d06be02581ae837704ac002862b02a20344615818b10d2170c2d089e10c3e081c06f81af895a41ca095c0050c5605444938151025606bc41b84a9053a0284068888516d603c423c41af801205443b480050c5606bc615818b10d216845f04151805a054400580d10346018c1944151805a03440d184df0142054442780050c5606ec43c8727099a2d4c6cd8147074e0d7c5bd81c8837703440d180a1065a0024002862b02a202840d78b7b09ea0bcc2af85630bd243341d3800f1ad2162c4e74151805a0544005829d00fa0344050884f048a0a7a0a8c0a101a2137c14e815103760cb625489d4835f00140d74151800a01f421a81511b5506ee0dd80d1034600144f08b7b035f051c048858d16a60aa40d741bb800a18aa012c17d0049034606880050376002c19688790b124afc275432d83760344002863f10e62e5214fc00513c107e641b84e10956149c56a8e3d063a096c3ba8ad91972336c5698d2917e60d7c8a9884b0f16304c096815300d6277c0f18ca71a9d06ee00280d10c7e06ec61585c31af215642d681871aa1060e1c38bbf0a8a13ec7a340d1882a00b400480d082f3010c2938b5b21cd034605081bb000a18ac0bc804b0952060c43a80d10e2620dc5a3832716a60a740fc806b0e6a1cf43128645142a0aaa0c1c1bb02f212a400280a109c2149c56c8cb9030631da09fc0050c56411409f4179800a0a7c0bc80d0853f06ec00280a120b221d414f81f922da4a62194c005095d0c9e00980152282087214ec00518ed06ee0dd84cd02960014315829d16a618920ddc1bb08290c96002862b01420614313825104a6170c2c4858d211606e42098948853b001495f41bb83760a72179c0050c5645c214ec0050c562d4c23041bb80120284016829d05e639b417981bb005a02840a580050c562d4c5a782ff16ee3ff42f8886d0abe466217fc4ab106e056a179c1bb01e200b214ec1bb014200b40a58005108a13d406f84a9053a382c0ae8b41221e135426d896b142a336c4198bf31c7a2cd42768771148e07cc38083c7078a084c18980c103e90a7625480a1000a211427a802d00ce2d4c5c48c7700d60c9c57941bb800a05e695f8005014245b427a40b594b21e2c2bf87bb0169038e09a817681a726d4807401b920207942738f8508fa29545dc8e030426404c62240058036034c002822c81a700144ed401b882a0016016801b000a034c025907281a7028400d8005167a05e425681ba800b02840bc80050036034c0c080e30375060627082fe81a7001407180a102f2006c0c08b6b110a034c0dd41c783e62b6487541bb8d861fd20c0c4970946287456e90eb03e62a9c7dd909d0355034e0028497094602840bc801b009620cc413818116d6287456e815921d6046c069418189c2125c25184f105c62964875842115b236ac66d807700cb04b40ac400582f21b24071801b009600141bf80a102f2019424a84c3097647dc1df81db16d6349c441884501da14241ba8035064a358c19482e481db12541bf84e123e633bc033811905ae0c943f64065800a028403288de811f114c87b406585460dfc0a4806503b60bac74882f280cb052404782a306fe3fec16b861110da1e4c1398fed0fda164c1758f8300c9038e0508179003606042558837047e221407680e316d6287456e90e919f601b47dd4181895a00141bf80a102f2006c0dd8875038e18b40c08527099e3fb45bd8187009647dc11f8b6b105e208c4418d511ba617dc42a85c50f6243420c0c75700362b545f981811535071e3618178837702840bc89c10d863df20bcc01b02f2028459e81bb0d2631e434b89970096081c25e9073092a163c4cb8ccb13062ddc4ab41bb82f212b414e4179838e03440bc80a1003613840dd82ff8a4e109456c8833104e32e419682e2837712a40bcc1c7000a05e41bf801b0fca06ec1858b7b11be3c0c1df8d270a6e09d419282ff001d0c2e1bf81490995071e18580a10036071c2558837084a2392196c32d23e60d6c672432d80ee06ac09680e319dd09a62698526838f0c2c47281c7095a006c270807f0096382a0e3c0050fca006c0dd837f0616071c002837f065a05240a18b7b04d10cb600287e5003606ec316837f09962dec0c3869886170024050801b06160cb441b8005067a221217bc5090b8e374417b8cb2867b20dc2558b6116d62da471e8c9315ba32ac295852706de13642698cf5078a0f2418a831d12761bb40718095901e0252196c83709561092185c0090036001482c829f86fe13940a4814316f6358c134c00f04ea13fa0e3cd6302860c2a00dc01b005903ae1fd81f315422d0c56588bd09e502f6210923a8037006c00586c90179011e4418885109e011a05ec01b017a276a023c9a9106e345200dc0bd003602840e3804713aa03ac4cd862d067d074e50e8add047242a2075c0eb15b2113c87c852b215210b411c8a5904d1011e05e8047038e1b2405e829f0a26052c86981d2853f02840e380bd042327043169092838f071c00d8211053b02840758ad9089e149c295834909ae10ac1d58aa7047209a66fa8b69090d08e64eb81670885071e05080bd038e08e4078815d1bea2da44428837008d) (q (ReplayFast.packedGroup 6 0x5a400280590c7e2dec6d28dbc8323001402c8029000e00b431f80d1036e1dea014c12b000e002c016800500b218fc28091e702d2014c5bd802b00522f7a0b4c18b0255051e41b8e3d19260c6449d889d0bfd04ae00280590c7e04ac0a388790ea216246cd8fc902d202ac6ac4169800a016431f85ef22b5051e095800500b218fc0a38f871d71043e0e68b49084d04361098227045236c2082c1e503c6376a04fce03183641d2003c02d021e06d40038ff3013e45d402c8169013e001475c855f0ea221e431f8b090b8a17c204fc0a1013e00b4025805902d21d5c068810f000e07e40028d1b0c162bca003c1b5005a027c0b4873500b21d5c27080d10142043c6588ad31a52061c56b899114ee2b545f980051d72157c332875110f21d2c0ab8437009618fc0c58b7b021a0414033803d0d6a0aec3c185971382064444b904b11d629bc1ff8ab1000e06f40f3817d042506f624c84a5154106460c88684836b001402c87ef02d3043c016809f0096034400280590c7e051c37d88790e4e1a1c2c484ad1baa06d468d8ad900ce2c2466d8153023205a2082c00503160414584410f800a016431f812b021e1d447c44187823641e2087c10f0256001402c863f028e21e42f7858922b6366a0a3c00500b2051a087c18700b21d4443c810e830f027c050802d000a01640878879030e162459e8d58813f001402c863f01a2027c0e4818f10f217b42c48b4f1b4a346a0c8c191037a44ea0e4c09f000a016431f812b039221e42f7858922b62d3a049c059099a001431f80928393001402c863f099a04ac04f829f04bd027e02c84cd014200b40688005013e10dc0c788790e3a1c8c3938589095a346c6ea806715aa2b5c71e8a77057a095c01483ad1dba3d640e4821122ce09f414e80f1106e33ca14ec0591d5e00a213ec00500b218fc2e188690c3d084602c84cd000a18fc5e38b090282204a0e4c0d1014201640c782110e4d063e02c88ca813f016426680051ac204ac02c84cd000a18fc14e8141074e027c2b185b924cd062e02c80d1000a370468d415780b200b40d18756828f18fc3bd410f80b200147c640938b1a051c3104059801200b408780590126034400584370d5a012c254852b15aa2b645f98cdb0d7216ac01b89f4821f00240508059012603440058437021e12a42958ad919b632e48ea8883200200b40788480821f0344049800b086e028402c8005005a052c1d780f10952443c295807500d62b5456c8bf31c7a336c65c877502b2220c42281c90b8617042e2824b1d2e02ec3e28157042608643c985890ad205ec37d87a51b09024e01680090316024c091800b00b213748c440938012002c02c818b01a2012c25482a910ea024c13e818f01920aac0878cdb005e2b646d1852a831f21d409580050c560ddc3128b890eba1d8c2c58663230200bc0c7867d021e14243f382f7058e0b4213ec12b10ea024c002862b06ee062c02c80a105e618947e482ab0b1209f45ae42f3800a18ac3ae87630cc646042af867d0be50aa6050805901a213842cd86ad0d7233a47e58ad90e0232e458891cf1301097e002862b0c4a097c310429d800a18ac055862484d3001431585c31af218920c5c009005a09a40c5800502561da414e8269000a2fec09580050c5609a4729829f874e158c429429d97f6016407880050c5602847e48f550b12056413ed08516ed09a6050818b00b20cb4005425f8c2e180a0c5c18b000a0e2412f4245a44a100a103c0150639062e002812b0316037c315814b169e118405080590016072473682ff16ee081c0028a1910d9081e0a5812b000a18ac6c941c98316037c002862b08c2028402c800b01a22114423884b030a453c866866509521ab40e491d510662dac1478b4083932d0c05080d11d9627d45988b3b0e022fcc50e821d043205640ae8013017600fc125418b800a18ac230814b015618940e490cc827f0d141348a58816310dc658852b07f611a427988cd163a2b32048cdcd06e9016605080d1000a18ac0c5805916f604142c680b1012209147d080050b1a04fc1034245800a18ac5be4207800a18ac30f86230eba1d8c6d2829c827f00142c6802d0c5606ec31185eb027e16ba02cc18b000a016410392a510dd081e05080d1000a18ac05585c50c1a3e8409fc00505510166103827d0b8a17042e1813f048a0014315855f0ac61584331800f0f261d8c46b862700b21aa2122c20704fa171406880050c564a82103c13f000a18ac103413f831609142e2827d014200b414f8b3d001204fa14fc0050c560a7c2d782a980122c2214fc0050c56157c2b190cd074e189a13ec5c50b82170c002862b0b12162c2c685690cc61e4c0078dd30cfa169c13e4245814200b4002862b186e17d42af8563219a2cf48cb90cd000a16248518fc4831700140c5824516f62fec049c0050b1a024c3158fc90eba1d8c14ec2a90cc509160c5800517f6062c002862b0256081e61b875d0ec6198c0e4c55f0be9062e002862b005a062c5bd858d037604ac3118621000a1634049862b005a16bc3ed855f1af2068c86641bb8292068c0a3418b831604ac055c0050c5600b405585f50abe158c2b0886d034643341d386210b1616344e7418b800a2ce4002862b005a30dc2fa85f70abe158c5ac90cd03de33748cb4151887222ba095c0051671) (ReplayFast.packedGroup 6 0x2d8460f8711037d00f6002810f0fca00f4049802d00b22f5c5b584a901a10166289875b10e2264a01ec005012600b407a84ab00aa2f5c0548b6117e600f416a800500b2288a01ec093005a043c3ec8005107203d42558bd716c238f418c82d916d62b7401e80d110d5043e01680e301270e2c0498e1a821b0e2c4d88e2c81270014614838b005a342c3648093095620dc5fb80f50e36052c08684cf18d249ec8c48ad500da38f400e8248821b171c6e882f905f60b2c12040f1800a10e407a84ab0095038e00284a9107203d45eb8b6116d638f450e8add02b2149c2958319003a11c41f781a481c313348e340d1800a20e407a828f009102ae4d691c918ba052c86940a9800a00b45eb8b6b15ba12a485640a197ae0012049c005005a12ac41b80f503b6141c8568ad515b238f466d831905b2024c43385c68127001401680f5213d01660bd905c80ab20dc028cb3f0071012e03f8d648073001403f8ece805b00140168039028a0dfc3eb8f03077e349c02583351b2a0bb464880f30fb2014456c8cdb1c42358c1724051892a236429582d70872358a025c27704ea3da4436913c8073001401c8501001600b441a8ad10096324417587d9077e349c079871b00a221143df836d10f61b143f88b6104ee2fcc17a821903c24732028c37f1ec900f6002883518d2477c8d84039800a00b441a837f00721efc0258c910fb21e4c01e8bdc80970dfc19a827505863da40fe8372807b22145b58add11b212543df837f0a621fc413b833505da0da46b182d680730dfc01c8d9504e609d47b4913c807300140168835110a2dac56e8a1d16c2324c5f9837f092a00e41e08165192203cc38d905d0fb2468c10c893f02ba004c835847b053500e61bf850d21620ce2016d0fd06fe3432015c437115d00a6440815b1bc1006e7d580e2800f22f47794005800a0164003801b005226d41b38157007100a6050812b000e00b4005801b029a01f4068843b00b20014360802b005226a41b3804b0246075450a8a171bea2fcc53b8b690d6a0af476e887d116e1e6c609897f162208140f3821480570284068812b000e00b4005801b029a01f40788837096a279c43e8289051a3f9a014c01b005a068c014802b01262dec055402b803602842e18d2a80530164003801b005a068c266800506ce002c095807d01a210ec05086c1029a18fc0b481b522ce063c37d88790e461a1c2c491431cce187c054802b0b62170c008829d178614cc16c830308ce12343ac81950d3e00a4145828d00a220bc4118b431bee00f44fa4051814203440958007005a002c00d814d00fa21f454e8b6b09c628740b38152807b04ac06880a1005a001c005843b00fa006c0a68029105e208c7928e0f113a12cc0bf80e103d627e41d98ab880530aec7e983548037016400d87f500b2006c3938007136a001431f80291af221b42b09062805300a402c80070256002c0168005007a006c02c8727000a001c4da8fcc807301643938007136a2eba014c05900361c9c00389b50256001431f83811b4e00e4260820916f607bc4ab8c9105d6052415989250609006e003800b025600b4002805900361d5c43a8029036a00f67f991750ab100a602c8005000e26a41b38757005a18fc06881b70ef1006e003800b005a04ac03e80d108760284360801b01e220dc25a8f391512097401486b5013e27d48fa84ed23863ba2014c01b096a20dc01680f1014203440038059000a0d9c266821703c200a4422887d16c22fcc170821880530164266814b04d2028400380d1000a0d9c10b908b0a02002c016812b00fa0c941be828713cd006e02c800500a21d4443c8a930256001402c805103161cd4014800707020284068800b005a01f431f801b021a043c0c88b7b1b4a00f42c680550c461fb46e885b105b2133c4f281c1037a212c45e87ae8383211c8a988fd1b5906f6003800b01a200b4095843b00fa1ad462286c1162229cc0258c131f02226415e904b14f6294450b8a3d042608840ea410f81a2001c005802d014204ac21d807d00521ad4360810d1622001402c818b070218fc25984a109c647ec460819903222dec6d2803d0b1a015431187ed0b620b644f28c45021e28ec51a8cb914f2280c8a982bd05223e020c8c00500b21fbc028410d8256001402c805103161cd401680290096001c1c0800b0c7e079c38388ff021a2dec6d2858d00aa188c6e885b1099e2adc5e98a63038208da086c00500b21fba00dc12b000a0164028818b1d72157c3a888790e6a0344003800b005a028403e80290d6a012c1c086c10c7e20bc41185f11ba616c43098b7b007a01543f682d90036212c2768c131bee05744fa82051426079c55a4051825600a400280590c7e06444368561031606f45bd8d21155d006e050802d0256001c005807d13ca034435a804b0d8200144118051003607246d78b11156227d46228a7318262ba467d858303f208445288bb302190846003800b01a204ac21d899116260a4422441f981a2001c005802d025601f421d81d51f22285c498904a8393079c3a08e030e0e23fc7ce40518142208c003800b0256034421d86c1096624cc49780511b5e3b845c388ea80a324bc49b802d0096034409580070016079c3a08ab517a62e0c0be8cfb00a106f60168007000a016431f80d1036e374a0c8c191036b))) (q (q (ReplayFast.packedGroup 6 0x2b545838b6b1c7a06dc8ea84f1063a01ec8c142c78c6613340a5862507ce0b1c1df837c87cf171c1dfc81f0fb5032606980f301920da6604907319b637d4252849915b22da4875836594b20cae441888503de07b20adc4c304e603b404740c981a6056c4ee80c8857f349c1b48e91054b130c95a40c98192266c14785090543130c82440ed86fe3832064c0f309c237a415080c9097631ec28c8d2701d9032627082a106fe03cc152836506fe0b5c13a87db19223a4c3f680c902210a96270837f08361014294851915b20bac66d82ab0fda0afc19942a186fe03cc7f682a107ce081c01a841705ad081e15282070fce0caa103cd2706fe0efc1038f0287cf0dfc20d852915b2336c15590e2854312542618cef02320a82103c37f077e0a8417580c9066609d4088415b81e612a40ad820707cb266c3ab8633051e133c8c4811907ca3c3a147c7570c66368462883e6840f072425480f309c247cc147918919d22dac08f811b15aa13c471e820713bd056e0e4884510ea056c8f940d381a60f4e4da83938c6649e2069c393070e034c0e483d31e8e13ec693844107d2211443688811ff62dac0338a1d05b10fa60e482f31ba10f4e1c989b5177d034e1c980d286cb0d94206439381e62cf46048df516d20f4c050839287cf057c1f2c58909150e4e4da84c107261f5c6ca83371a0a1eb42478e9a87a72cf408989b50709001622880048487090c00243cd94c20012141c28300090f265f38004878f417400243b988660012178c2f100090ece1f28004875f1164002434b8696001218bc31700090eb693f8004826f04dc00240c7818e0012024c04900090a5e14b8004872f30d4002436d8f7200120b6c16d00090c7e18f800481ff03fc0024249849200121b3c4b700090d7e585800486bb3b040024113822600121adcc7300090d4e73b800483a30744002434d8e5a00121a4cea5000908961128004868b492c002426384c600121a1d29700090cfe3378004867b2184002433b950e001219ccca900090cd62b68004865b27bc00243299d3e0012192d26900090c1692e8004860728fc00242ff9bda001217dcc4b00090be693d800485ef35ac00242f5a48a0012179d1df00090b96763800485c33b4c00242d99d9e001216ac5d1000904460888004822b045400242d19cc60012161cdb500090ace3298004855f15cc00242a98e62001214fc5d300090a766f2800485370cec00240f381e6001207ac0f500090a562ed800484fb1c5c00242698e2a001212fc54b00090906382800484431c0c00240e981d20012072c0e50009085e2a8800484231534002420d8b6e001207dc0fb000903e607c800481df03bc00242098a9e001207ec0fd00090816387800483fb1c4400241f9907e00120f7c831000907ae414800483b720b400241d3904a00120e4c839000907062f28004837f177400241bd8bbe00120dbc5e1000906d62f3800482df1c6c002415f97b20012095c5e30009035641a8004808f00140168113052a00140168113072e011c01e8005005a037c256812b02262c2c26f927b00ce0ac404783b90419011e002802d1616052c43384cd0c72189c620865d0cc21cc4470402d800a024c005815f000a024c005807f005a03cc06a8e211bea2da40028049008e26d468a40d5800a03cc049800b00fe00b41d089bd1a66345438d8837096a3b3c50a8bf31c7a307c6c6821d04320c746f685e302fe09bc36f816f14c9024e002802d012603540c58a53176a2b6459a80f30e221b0c3b880090d6e1cd422f8191095212b42528499033f067c2948cf507ea06944cb82cd11f21f64665890d09110696002884f236625bc39b8b9b03a22094484419f895a1b0c26784df0fca224a0c8c5270a56087426b84d1078e33d20c5c00519b632e464c83cd10621002094c00509521c44079852b221e2b5456c8adb00da01dc60f8cdb195604a40ac416587a20c72095c4390095035606a8c28825300143b886ab0d6e167411e85de81ab1b0c049c005005a024c09480f30322135c2688157092a12a425684a501aa07cc52c807f031604aa0abc00509a2135c26f80f302ae117c01886fb01ba06b40b28c5c82af001426880f3000a01fc025842b02ad064600280f30252024c0168167092a12a425684a50932063c06a4169959229640b440d5935a117c8e4872518ba351443b80d505aa36520c7c00500fe36ac0abc3ab02ae062e41881ed1cd9059e00280f302cd05a6002887f03da1ee438287171dcd059e0028cef0c52382c293811d024220c403b8ad913be07b45b24165800a20d464c8ad90a560a0c67a81578c0204ae0028b3f033d04a60028093005a04a426b84d102ae12940954157800a03cc0e98b6b110a220c41881ed14b20f0421682b11ac904a60028093005a043c252849902521084095d24514b237d45b48aac82530014294837115b2336c65c83cd0bf1043e00280f303a6382c6778b6b00ee22144418831092503c600280f30095024e04986390879034637d8c5d043207847184093812630a2054c9b71871024e04989a51871024e002809301e212ac016845115aa04a2049c3970d9200f4002802d09be49ec03382b1077209cc22982af1b2900f64d28d72805b00b401e8005012620e400580f52345024e1168c28807b001401680f5012620e401e804917ae) (ReplayFast.packedGroup 6 0x23ac0de88a720d2156a075c0f3002e01ec04381fd019206cc21b81dd00ea01ac101815901621e243c2824311060dc45b58b6315ba264429582c709320e9407583f7026e0ada121c0f3002e01ec04381fd019206cc21b81dd00ea01ac101815901621e1436387b70f66092c15b80bb017e04dc5c28b8f17e6307c56e8215025606f4163834b0cea289a09bc0f3002e01ec04381fd019206cc21b81dd00ea01ac101815901621e1447586ad0d720f444538b7316e22b94534855b069609c4121815a816310dc0588137171632e4178824f110502c6149824f05e22dac35680b08527220c7e78b6b0d2a02c656e80b0826f23ac35686b9026e07bc178879d16c2307c0da4137849e220c7e78b61047a307c09b827f83a604aa127c85503a620240e8c1d11109080e21b81fd142a285c66d8df5183e29dc4c88ad916d20b0c16380a105e2220c42a86b90f6e1ecc15b8b5511d507760ae8b411cda285c6fa81ef03a629dc5b482a710a906ce21b81fd01e6077417888851106074c42a87b7036601d413f803704062cec53e8add049d09fe21b8a1719b629dc56c824f856e14ac8758c528367057487982a68193093c043c07b13360e4c00b80c9010e03cc26e91731811032600b8087019201ec32585fa8193002c03e843b01e605340ae907d142a285c6fa828b05120a345f98a3914ee2da443f81ef0392074c4bf8b431826073451786c10d6a069c58881e70123090410a408780f60244432864b13361d5c043848b0b123c3c1b0902c8123024400b843700f6266c07987570c66021c2678dab00ce1de4245871f0659024603d8503010f21d4048407b802e03cc03d808703fa1b1c005843709be2cbc65887370e762b6435c89f519b605b2043c01700f6068c04384df19622b6465c8e5d0c6610f2043c07b03460f4a03dc01700f607f404380c9086e069413f814b036509fe21b81fd01e614ac8d38d648367125425481df182a1f4c1988e93022e0d7c13f41a58e7e201a064c41500f5021e0fe80f30d8e002c21b808701920574182815900d606942958ad515b22fcc65c821905e20a4c44141a581e607f4363800b019205740358159060a129424c81a5159207cc60280bf036613b40f782f103a3359c09541b391063f3c5b091b3183e19a40de41a5886e489426d88c115ae0dac65689910d5a1ae40f787371c6e23aa064ccdb1bea2b6459a8b6919621dc44b5888280f701ec325843d00f603244d881210952005c2708cb115b2336c56b899115a6326c56a8e3d17e610dc32580f3060a00dc0ac8b99023604b460a87fd034a1bec120827d0ef227d439a88bf12e2387c47541a59506127410c82e903ce08a41a4890907fa304a090c1df1ef503264d8864b10a20e3c2808dc903661e0a03dc01701e601ec04380c9002e10dc079814b01a61c7c62e832d1b96434a064c0f31d1e129424c80c881a718cc47040c9886e01f47378dab1682212c42384db03de35da043c43709c20dac6588dab06e207bc0e98ad900ea212c66d8065182501ee079800b136a051421d807d1cde41f4024815d168221144258847050e0e042608a1703de2b1c5618d1d147229dc5378a65057a095c1998d9505da32440888bd10022225c1a58e352095005e00b8c2e80532f7474882ed0221005e079802903fa01ec06481a5002e2b5456c8bf319b6087410c815d02b2004c05d81210012021a00bc01703de034c07981fd082a43e4163852709a229640f688831f9e2d845b58bf3143a08640ac80bb0769005e07981fd082a2cfc0ae8159023a048467590a90a4e30141a780170799069606980f303fa105425281a503de074487c84d708422b5456c8cad1b562fcc66d86ad0d720564593811d02421b6c739821483a303cc0fe8415093212940698ac914b22ca40f688831cda3f3c5b08b6b17e628740ac811d02421ab473987490db608520d2c0f303fa105459f815d02b2047409081a521f22b543638c1f010e005c0da41a59592301400b92b90369034e0798369082903260fe8415109e137c06481ef03a627542528499000e034c87c842115a632b464d86b90349034e00381f314b22d0c5ce90a516be3f3c64d87370645032642781fd03a2220439b8ccc80f7034c064802903fa03cc03d84a90392081c0ad8ad515b62fcc71e8c1f1956086418c812b0ee21b6c23b8a3282b712a416385270a5610841d2847308e2309c10c407b93ba0dfc069814b005201ec004913d06ee056a103c4a90392081c5f98e3d183e086418c812b057f11dc36f8a32840f2b545b0824509e1034e0648029069a0dfc069887500120ddc03d815b0a11034e0fe80f30e7e3f2c2708cad07922cc459d86c708422fcc60f8a6315ba48040c38527010e2b24009801715fa08540da81bd03ce074c2df40c9882a00a607980d3019200a410382be854343e4163852909a207ca103c2a1108a137c6f492b1040d0b1e21684a50a550a8615082bf93360e4a150c4cd0c66137c6f4820715b2336c0ac81190c4e162462e88e0840f18cc93a852911c2106c43b8c5c8123266c147407b86fe024469382a5040d00a6064802913ba01ea0dbc37f057d01ee0a582a1227900a6069802910ea0f92014c1c901a612a4079807b108a00a203dc1c901a612a406484cd029618cc07986250b620b1c267850d231233a470583c107be)) (q (ReplayFast.packedGroup 6 0x5c65b80d500d601a406d80d50161036e00580c9910a01ce25680d502de2d845b58bf3183e324c56e83c7043204ac49f8c690a56017c061847b0dc201ca035c0d500d6002c256806903fe027650e8add006e05e2039c3ef198101ae06a80b100d3005c63b4057801e0a8c207401d8286015a00bc0f3019201a40908017003a035408291ff23c605640ae811b00e61f2c58f89cb010e2be45708b61183e01ac3c3809d0b7e04ac1349176813b195c11088ff063d01ae035809d00d20074090810523fe057403981590236272c57080c90f96021c5b08c1f002e035419f8c131da204c4110884b0799034e0a181bb001d032607980d300d20484004863313521d5c0828bbd02b2302408c92af0192140c62c86250b8e1ba440d80db05a9034e0798121003a01a400b80d501a6478c67584390a560ba493a406981e601a2082c01701a60072034c121002e05bc035801d01aa051c0ad818502b20574004811900e601a431984cd032a22041e68b6117e6307c09585b1017e2d3c4ef810515ce0784112831f11fe04da0cac4cd0c6621144278627070e14048f385890b1a374469381b8830b035450a8df5183e2da40958009110216c431984cd0309056e00b801d0242051c3b480090c66054e4d48780828f05bc06a8439095a14ac6b28ad515b201cc0348bf3183e324c66d8cb9043204ac14d81591102030c125413793be33ec5738131042e45da098c6690ab5048600b816f003a005c00580d5110a2d845b58c9315ba04844748d968243002c256894281a7035459f406b80d601f400e801701aa03cc5a0406b81e6007400b80d5110a2d8460f806b001604c406986fb02560e4c4e08120826303544428b6b15ba287401b836b05d23752090c5b1002e00740358633001603544428b6b026e1182035c0d5110a2da46558b6b143a2d8460f82050d721dc4182815d02b204ac356806b047902c603e8b40803b0074058812103462142090c4150c6a13343f441058c4a09343109273026102c66178017024220dc25580f5016210dc0a38c150ffa054c2958ad517e638f414b831902de0864082811f00d637120a9cc1510ce192c266814b0c4a189c40f858d05de224493c4147802e048400e81a3053104866178017095a05bc07980b1003a10dc6ea8ad515ae2b645f98c9314ee264466d821d04320a6c09081a31c06078c00e8017182a1ff43368daf11d622740a381530576046492c414780d639ca090c64b099a04840ef88670296189c2c68dbf05dd048626680f3002e05bc2568dd515aa2fcc10c81e1043a05ec56b8a7715a6331c21b84df182a1ff44bf806700fa01d40358cf71446075c231819507760f044f985172422094408c83511c1e07a479240b1803a005c05884ab106e0c8c1d982d88163007400b89c30242007400b89c3040a0ee426f8529195a2b6439b873b19b618d45f886b9060a27d432482fa803b005c00e800b0162192c0a3815b185e214441b84b502de03cc09181d5142a2fcc71e8c93043220ac19d906b0d6a1a820adc64b0eb61fa20a3c9a7073640b2058c415003b03cc00b84ad016200740a3809515aa22846174095906e05bc5f98e3d1926380c6a784b906320cec04a86ec828f20dc256816f01e637c43e68ad515b22fcc71e8c9319b608747018319063a0cec83581470dda3afc709401d802e02c441b801d134a05bc07982b510ca144c0ad8d7115aa23ec649833a856b02c400b8c2f053320dc256816f01e6228456a8ad917e638f4649800519b6086414b833b1dd219243708a4724d902c600e89a5002e12b40b780f3185e375456a8ad315b22fcc6498cc719b6010410c829b072607940f1812309ba30540a987fd00d601d487f40418c962694948401d802e12b40b780f3008220dc15a832302b20574193801d02b647d4874401d807e20dc256816f15aa2fcc71e8c93043a007402f8e728083005c25680f3008241cc0588c2e852705fc60c40b1886e08c40584041802e0a4c256816f01e60ee4020852b05322b546568bf304321ae436d86ad164d051e07a88371c7a0c7418c8c93024620ac76b82dd02a63ba43e5806900e62e6c5358d5b04de0ec444e814712861b4c3764323840a285466d8c9315b2250c474852a856b20dc25580f5040a0ad42958ad515b2307c66d812b02b216c431a8c631ea90a4e289829285d3129c1fc42a1863a0c4c0ed82db1b5e0c8a149c1df10ce052c8db424f8626076c17442438d5a1ae44fd8b10840722140f78400836f2b640d9ccb9014105b61bf886d036e3fea075cdf516d20282064c7571a81021e8528086811b429403d8880810f221403dc1ef03a6304a00bc017010e07f406486c701d604dc59d87710d5a1ae403d80f315aa2b645f98cdb02da0574182815913ea01ac08e86db24a901ee03d808d010e03240fe801701d604dc59d87710e6a266465884cf1b423052075c01700f6021c0648437011a2664058c1fd01e60484254852b15aa2b6456d8bf319b632ac10c81590ee21b6c35686b904522c9a046c0c9002e02c409b8b6b05e2220c04680ea826f10dc0798a1d15ba05b415040eb886e03cc42490011686120465182a08163005c04380c9086e07f403d80f30366077403a806b04060564058878501d629d453d8a7714f2307c6558b6315ae2e2c3b88883058e1ab435c87b3047a) (ReplayFast.packedGroup 6 0x33040fa8a4508462c7a03ec1a314650146036803d801a002c41b8051002d003620a800110e600f477d839b01e601f4000803d04f6002c00b8e211bea2da450b8a77147221cc03f800d10fe035426083cf00f6106c2a08cd91d6a14140b18d490e3e210c492407b83a607bc1648edd048e25fc03d81cd14621acc0d3403d801601f401e92491bea2da40d18001011a0e6c31c8c82811b0534441407d800221cc01e8d1503460e12036c001185100f600088731dee000600b86c3000100b671e8c1f19260c64095907506762404519400181e60004016807d086e005c0408639007a01b46b2403d800200f421e406d895a01f2023c1df010d00b601e8001002e011c01e8017005a00044de81131a2900f60368017007a02049158cdb15b240cc03e403d802e1b0c046806d007a03d46048cdb15b237c403681a300022694904408d802e1b0c03681a3000200f425484b507423cca01ec06d0346000401e406d81e6005c361808d0016000400b806d010210dc0ae8cdb15b2375c8da8b0d0016219c31c92910eae12a429084cf18a236846c3815f0ef21a8c62e406d80020434000806d134a01ca036c08d001612b4048806d23e502ee00b825f0412002c2568aa7228e04b41e38eef02a901b6005842109c205bc256801700da01dc65092328123002c270816f095a005c2928ad515b22fcc60f8cdb0432380c8cd81e3049207ac35886bd053a343c0de408790ce1f42039c38b1c59000e1208b10800303cc03e8001086e005c04090df168205746d581ef03a6285c6fa846914ee2da415382bb057a1e2c1fb83cb14b1000603e8001002e062c56c82c721f2000c6fa8b69065629642688499021d000e87c801704720bd48544001800201f40398017000605745a08e6d19b637d40f781d3108a2b645b480870a261b0c3ad899b1be635c46c38c5102d61a9c3314087858e489485284ed0f1607cc24c82448007005c361801700fe000403980030a26052c4cd875b0361000e00b8001005a0d7c03e80e300e6005c03f806706fe052c15883bb08a6130c1398e1702da21dc1628c410f263a1c62e88b112b100060488b4103a607bc736800110aa01f400b815d19b62b6416390eb142e26444c78a1517e62d040f78a131cda023403987b50f661edc2cf86690176082414a86b10006086491985270446089c4f1400389322b248a392408003005c0ae8df516d2285c4c780bf010e42940008003066902c64cd91f88123005c03b806d011a01f435e86b10162285466d8bf315b20b1c8758c1901ca1264564914701222c42072c5270426134c8a340bb858e14ac4758499182102c600b86b10d7a01f403b80e516d6220c42280bf171e02c40e981ef01c601b403980bb02b20aac5b889f5023604b442a83570482079c3d983c11ce60fe4453920711d6108456440e5802e287456e91f702b243ac09040bf80fa138405881d303de42940438b43025a05646778cdb094a12640e340b180fa005c11f8885094a12645b58a1d15ba02ec876407381e601f406a888500e60354046800b110a2dac56e90eb0162039407781170f5604b48fa80be822f43ac00b806d035633ec05fc32f21d102c6046800b002e03544428b6b15ba43ac50e823f017602c2053c0a7002d02ee00b81590236338a053c0d523450236364801680fb08b400b407580ea381c62e8ccb18b613e46828a1b061901d67a38475088a234c204901880d7087485581b480d312cc2718f25041a301200cc319146604aa00bc0f3002e006465b403f9b6e302200cc017007e01d403e8069001201ac04680a70ed20b341568997099e142c6ce87e311f2006466584890ff60ce2053cc0920e6336c6fa84a509322b645b4804306c90236046834d0ed2144c156408d90ea02344cb8c2b11aa24346a48489224d02364cb8fbf0fc6006203ec00b00c601d600b806b007e265c3ab86330ef2122c38f85890fc621bc0fd890d02bd00fe00b803f196d0196892913922f500fe034811700ea019400b803f001237d45b490a505e2336c59a8ad9142a307c5f981fd0ee22cfc39d873703a62c5c3c5866d0cd2447466a8215037a126425284db0186330201fc069022e01d4032815902ba0c1401f807d014e213c08e8c050119029e01f80a7017607f405f813715aa2b6456d8bf3197232ac10a90a50ee219b40ad4137817e074c0f781fd017604dc10c911d14a61e2c65c90a4826f02fc0e981ef03fa02ec24c84a5026e147c20e8cd51592051c0f940bf83fa02fc0e8413783fa02ec05f813715aa2b6456d8bf3183e32e46558215037a04ac85287710cea056e8d9807a826f07f404e85290a56136c25281f314b204dc0f781d3028f13b43c590a51f9e2d848d98bf303e104de0fe812b160e295c6a982148263130c89e411780d6005c4d68065072502360468b6b15ba4494098809d8a5214ac26d8ac880eb002c031806500d60f4a032c069002e045c2708c2b0ffa01d40f7809d00ca336c6fa8ad916d233548914065860a019204ec07509c201ec852884b16d60dc404e8131883a2b2203ac88516822dac03a8a1d15ba02740ac8043024304b45644117802e01ac59e8c77001601f4024801718ee13041c08c2b1af2324408b833706660d7c3c88278820b16c409540db89560c7201bca1d15ba027401b80430163126c25381f280d7)))) (q (q (ReplayFast.packedGroup 6 0x400787e500b1004600681cb03e613b4441400f806e003c07a80170102057466d8b3515b228545f98011001a010c0238e0b16b6134c52c92bd03fa08ac10c403780da0044006834d001d004600780f50022302466d8ad920520032008c05b000200f401b89ad0c72219c0088757087e1de401f803a8023016c31c8047001e015407a80170102057466d8ad9142634a450a8bf3000200f401b89ad001a13844f48521083a018424e81e50df6084c3bc817b0e6a3ae46aa8187181a00441574061801a003c07a80170102057466d8ad909c2148420e89e9142634a450a8c1f1c7a2fcc1db8aa714fe098c08f811b016e4524127405b801e015407a8017010203ac0ae4055800200dc614800f001a12a402a87d911aa24344d688751f7e121202ac00f001a060400b403d801a005c01e843501e2011e00784a9001900f60008c29002e00f4007403f921a3efc62e4037801a003c07a84ab20e600dc006800f095620dc07a8017007e02040ae8a1519b62fcc71e8c1f15b2036c18c82e100aa148420e800f01ea05bc25c804680ab00fc01b800d09b2134c00780f5002e02040ae8a151c7a0b8441b84ab0632036c60f816f008f02ec1cb403f8002003400784ab01ea005c6148181014202545b04037801a003c255883701ea005c03f8039142a284c71e8d29006e048c26e8ed71a3e0eac0e286bf0d6608ec22d8232806f005c0078055000230a400780f5002e003401c8a151c7a0b8466d8ad9095610d429084d909a633fc5b684cf106e036c12e805500fe00dc6498bf3000226dc62c88fb000205bc29783c6806f003400784ab01ea47ca007c0f3001a00fc02d8429083a005c040815d142a307c5f9804703fa1aac00782190b56078c0f28343154d003e01b8061001e0004640890d0fba011c01f810b001a005c04087fb079223b4346405b806e018400780011902243442b8017007e0204006815d19b62b64085805109ba011c290849512ae254c33d88ed06ba2ff2028c1df10ca016c640403781e60004007803f0216011c0068261002e02040ae803719b62cec56c836f0d56010c35b813f0cb5011e0798001001e00fc085806100a2005c04080472456336c56c8a15183e2fcc00684dd00ea05bc25684b91c06086494789e903c60edc05d8af9036a06f40f585be80a301446404075802e003401f808109ba340c9154061801e068c000803f0216005c04080470e7e0f2201fc00f00d900960b784ad09ed003e079800f002e003480a8845010205746fa8b6906b6009402e83eb007d0176006801701024054422815d1bea2da41ad83eb03b900ee4d0850908ae22b43d1400f8076017400780171812284c6638a15183e00340c58b3515b21374091800103fa245c3b886ab06da0d6435b8310801f0094030805d00760dfc000899708be13940a481431ac6003c3ec88d504ea24346488a5f05ae1034626406180ba009406a8061167e3022030c00109ca2cfc155405d801200ee012803b00021f64028c90d134221a43ab898b1f7e0a9462e88c68077003401d8025035e035400082f309c900ee00b807f0092029c006815d19b62b64736803b09ba41cc0f6852909320eaa01dc845001a000401287571326133c28485290986385c41d4025804a03cc00b8081001a13848f98dab009240541e1841d09da12640f9402581e600ec0d1837f001a13840008017004a05748f98049142a284c6fa849517e6307c6948b691682074c1718263023204b4008802910da0c2c00782ed00a10096000802508be00ec0d1800d09c2019c00087d919220dfc006816d00a204640698cef04ea1254199405186fe1fb420685c6804b0034270801700fe05748f98dab142a284c1e1841f1a52012460f8bf3002e01fc00684e109322b240f9826314d204b41358209004901260f78b408077035400684e1002e03cc0b78c69075e12b417c8ad511fa23fc6778077183e3b44095400d80160024000803b001a012431c8f78801b000401d804900ba0144091800d01ea005c005807f1852057450e89af142a38f419e8a17131e29dc5098cc717e601d40ed8061051a0b2415d82b904b60c3c18483550f6a065c2cf82952465018600b800b18260184120827d1dcd018600680f5002e002c03f815d142a2fcc66d849d0dc6018203ac0010076012402e8051001a03d400b800b00fe30a40ae8a1d135e285471e833d246e003407a8017001601fc0ae8a151c7a3b540818123142e29dc5098cc719b63c9403082c90572096c35f807d032e01d48a485ff13c901f63da80b480eb002c00680f5002e01fc0ae8a1714ee0b2450a8e3d1daa040c5f98a13032e1acc07f4061802e00043c58b4314b22dfc05c86b311910146432805080bb0004024803b135e068c1c7808680a326bc03a81f700c2234c6658c5d0385012600b800d001600f603f80488077002c004800d022620dc00b816f01ea002c03f84b500a200f4036815d142a307c0da8549015e2fcc10e817b1c7a0c7412b803b0432078402e85050eb6131a02ec00d01ea20dc00584b500a200f4036801700fe057450a8e3d063205bc60f812b10222fcc10c86df0186284c3b582bf0b6218e43ab8c630b7e017457f405182de003425a800b106e03d400b807f00a205743b58a15142e2fcc71e8c1f14ee086417083190256030c23b86df00fa) (q (ReplayFast.packedGroup 6 0x229202ac00102de003c2568011009a138406a852515aa2b6460f8c93197241d449186bf0d66343c4fa81bf04220312029c001001e004402680d509c212b40128051886a33ac292402580023c4c09a83831d66132a00dc00101462fb2008c01b00220094361804f8002193a012c011001e012c36180248097035426f884f07a90096000801b070600440048718802300040078011095a009400d89d50ca20e743648eaa80230004025801b02720e0c0b7800f095a00443288f151e2e05d404c843701be3c4c76d852500a60dec126404b801e006c008800102720e0c3288f1502ea02647898edb008f014c636401180020e0c00d80110c763aaa012c0010036003c327864d0092035478b84df109e10dc22e401b801e41640008047073a194478586c9001e12b40b784e10872149456a8c9305362b5c4c88a7717e62b6c023801b185e305435a82470ffa009407480f9009e383c4e588bd056e299447583d104e1006e000839d0035012600083830035011e00080d5001e138402386c90c763c2c1b58394808f0004007816f095a2704270864d0022028c302850f0f02213c52d87350dca0ebc56a8ad3055223f447f8c931936199414d8daf12e9004606a800f02de1ad40a7400f8002002c084800107320044328800f1e2a026476d87e8801f000400889bd001e0f6a008c0010732004409d863b099a05dc78881751e26005e0298aaf22c21bd4126401181aa05bc008800b002e09ec021884f09de011c041888311762d845b58bf3192629f44a1893f0592240402480e901f23014553828307a23932024c3cd043208741048292802f005c023401b8002193401d810100363c4a008c00100160424000801100920e641168036809300041cc88731df500a60748c04802300040088495073200a46978547235a0cdc1998107059e0f6475440298002004427784a102de12541cc800b109e0354014802710e6151c8d6841b0086020c4418e4d11762d845b58257183e29f462f82c90576037c17f81b5025608240344047800218ec7848f0d06c5010e00080ac807f000409e863b02e900ee000864d20fd00de000864d1e310046000800b002200a6000800b0d9208d200bc0010ff208d2008c10904f5003e000800b0d9202b2006c001027a18ec7844001800203d400881fd001a12a400b800f0226024c04082d9142a2fcc10c8cdb15b204a40218e0b16b6107401b8473074900060008029007600de0068017010200dc008800f01e607f41e4815d142a2fcc60f86ab0d6e2c9c36d86d7043208540de84a5093208248a3841d007d00ee021802880030034014801701020044007800101e607f41e4815d142a2fcc35586b70076010c593899f00a21b6c25682188087004400b800d010203cc0ae8cdb0d6e1aac56c83c90e6e46cc32d809d224a147c66a403b8022005c04080f302ba1adc6fa8b690792017444290a502b500a60008c29002207f40068029002e003c04980df000200dc22f818b14a62ed456c8b3503221dc425684a509321adc39a819e805300a401b800f0002052c2724029800230a40088017056600a4007814b001a024c06f803706be00ec02180671ac6026c1e48e0b0196033c18b873505fa133c12a80458d4a495a021c00f0296000401b845f02da04c40214029801e052c24a837f001a005c0498037002212b402180671ac6026c18b802910d9010e007814b06fe000401b845f001a005c049816d227a1154139808f005e03b400e8110807f135c6d5403780120042018c83701b5004600780010152010c01b8011001a12a4018803e8087003c008800d002e044c049403d836e148a01cc4ab24ed00de00680110952005c01c8cdb15b2003c0899277012500460078001015200dc008803d008600c6000800f002e0204079815d142a37d45f98b6906b639743ad803107ba1bec06881ad0a22115c06e4043892a00f40008011001e005c01b800d010203cc256815d135a3de46fa91c916d231743b98e5d059a332c1f9403d802200dc01e803f801a005c040800f000203cc0ae8df516d20d6c8f880aa807b004401b8001001e005c006808101e612b40ae89ad0156285466d8df52392133c2898c1f15b22da437d90a506da0b0c0d04011801a00dc00b8435002201140088037001a10d400b8081001e03cc71084a50932285450b8df5183e28e453b8b6900f60b240b44011801a00dc21a80170102003c07980f71c42285c53b82bb050e00f4008800f0a261d6c00089ad10ea052c2de88931cea374462e8321188d00f600b800d010203cc7108a1714ee402421a82bb1472285460f800f094a12643598db3039a05f4107836d04e2314c5328a6d08460a444e5878b041a09fa01bc0011852003400b800f012600dc000820108be00f401dc00d002e003c04980df01aa032201bc0011852003400b800f0126037c01d801100fe05746fa8b6900020d6c01b815702cd0046006801700fe05746fa8b6919b62b64705804b0092135421580108077003400b800f0126000401d845f040212b401ec9ad2392003c0008f790eda31743b98d45035a4784126403b800230a40068499094a005c007809301be00ec006801700fe05746fa8b69031e135c1b2403b86fe003425684a50932386c0068017001e024c06f807f02ba37d45b48cdb15b200dc0248010806f) (ReplayFast.packedGroup 6 0x9c63b841f0856213c277888313aa2dac5af84991592298c4f88c9b008a019411782370d7e1acc91f4065824a41e2029c05300af16340894055804a10e4013c00d115e009600780b9004e00944d98e2c808b049c9274027882a003442780b9001e26d402281c901fa015401384951e8e0fb443e8b6117e638f460f8ed5063a01ac37d80ec80ab003c4da80b51e8200ca022c00f136a003405c84c1235a3a82012c889216d00360068099001e386a006c00d03fa009407e800f008a051425482070012027422f8a2302f60874025c1b314a50116006802500870d3420a402580860094034800f0132043c04d82ed008a012c152404581360bb40348099060e12fc03b404380860034361800d013200240804043801a07f47e58b351972003436180b300890036007800d021900b618a80fb04dd0036006800f005a010c25483388097349c75987ec808b0294085805d00aa02643ed88831922015a016c099136a00b40c18c7b177d010e267800f013200b42708039813200fc05a80e1022e032c04d402d936a15148dd84411e8d008e41b829705c240840da8c0710b100860b2831d036a1e7c339802304de43c42ad40118e7e1384657400f801e12d40218021008a02ac02180450022003c025802102de02340168ad5166200e4032877105ce0402025c043001e20dc022804b005a04245b080c51101011620a80428043010c0b7800f096a008439f8889232a24d40168b30808705bc00784b501fa004441b80b5008a010c06484cd0266022c26f849f015210dc2918ad515a62b5c71e8c1f1926326c170906d105604ac83a906b0b6216fc687862515f2211414083b6811702d40468867007e016431280cf05c9010e022816f001e12d407e8011106e010c1bc84e115aa2b4c384809f17e638f460f8c93005a326c6a7821d052e20ac0da812b12860b4433b85bf1a1e2be457e87430d222b7c0e78ec90311010e00580430d9203ba022c045009600b45b0808a805b05bc00784b501fa20dc016408b8142003a022c0210022003c0b784b501fa20dc0058045093e213c44083cd16c22d8c71e8c1f19260a5c170906d105604ac83a89430b7e19cc57c8aff15be0edc0ce89f30649011606480b50a0201b48e6809100b2032c1724021804213840844021801e05bc25a80fd106e002c0218885013e2d845f98c1f192608746a7812b1286248c33b86b31a1d004602280cd0022003c010808b0157394456a80090009022e010800f0156219c04080c901d6045c172808b031a0292055c021008a033400780fd040a081c08484cf001202ac22f80ad018b003c4b2896b06762fe449a40ad813a031c0628a23085e4782010c045019a003c07e8205002220dc39f809f232a24d45988bf31c7a307c649821d1a9e12741d6812b0676017c01082d1146627f4533831a808b044406484cd016a003c0908097015a0164172808b014a032c0678ebb049a0114310412182de003c07e80cd002220dc09084df1a6e213c5b08b6b079a38f460f8c9315ba0b448368031105604ac83a8523078a370a090c111016a03340078099007e045c17280cb0212133c0704111819a0044007883701fa05bc04f81111ca22b545f98e3d183e324c10e8d4f006220ac095894300be1e7c00f8d748223033427080b5021230bc61486c9013a045a084c00f106e33ac63440cd8016018c05c800b001e02d408480cd099a032402c82e50116032c06791cd049a188427e9002819b02e40668a5d0016003c07e8011106e027c0b78033109e22041e68b61041208445f98e3d183e08746a7882b063a04ac0bf8d74819b00cc00580cd1d3a1b2422680b50172009c43983e30f060a7c0ec40cd816a0424007811705ca033403480b905960dca008c4b5001f003c008804780120132007c011001e26dc088400f808e213c00780d509be0f5208fc19703c63012023c0110176011c31c905a80030004721411d8002487a08dc001092100ce0008032810b000404241198002087a08bc00115dd044e0008f12822300041ed404d80020132087c0011309042e0008574821300041b140e78002039a083c0011f550406000871881ef000490c40f58002489a079c001244503c6000869a81df00047f540ed800222e2075c001025d03a6000901e81cb000478840e380023c2a06ec0011e29036e0008eaa81a7000478b40d180022cda064c001027503160008c8a8113000404440c3800231c205fc001072902ee0008382817300041cf408b8002022a051c0010145029600080a4816b000431d40b3800218da057c00118c102b6000851c815700045a240a78002307204ec0011865026e0008c84813300041c4409780020e8a049c00102e102460008174811b00041c84081800218f203fc0011a3101f6000839c80f700045ed40778002331203ac0011bbd01b6000838c80d3000409e40618002058202ec0010201016e0008c6680b300040bb40558002041a029c00102e501460008be8808f014c06a8011001e12b40008383009a18ec266803f004a3c54789804700a1014e000804900a6003c008804d01aa13842568051070618ec2ba8c85012e02cc176805500b22d841a9840f0862349c160851908fe331202cc00100220134007842b02de12b406a8c1f192641d4491893f128624041d58aff16ea16fc0df821104be))) (q (q (ReplayFast.packedGroup 6 0x1e02010c0070002025c05f8099001e18cc00f875b00421dec00380a50fb60b4c511867d019221a494340218956035421c82848003001c011805f134a003c00084370042266c06a887b16d62b7453e8b61192638f4256816f017a148c4a184d1113a2a9c018906d226601c405b4031800e017c4cd89a501aa003c256853100a9008e00080210082001c3ad814b0a26094c12886c903521d3406b80c3016a0162000c00700be269400780230042266c06a887b16d62b745b08c931c7a2fcc020875b095a02f401880d30a620184000803902261444229842e80730274000825304a200de02e80f68047001c02080388043001c020805f1336269406a800f006e12b40b780fd007600841a98b6116d638f460f8c9315ba3b544a180bd0045008601b80fd001e05bc25680d506a62d8471e8c1f192600844a1403b800e18cc3ad8513029600ec12880590196041a020c00700be26944cd800f16ce001c007805f1336269406a804110f62d8402d86c900a90106023800700be01044cd405f80be005a030c141074e01840c9405f800e017c3ad806500e61fe41c94065800e017c3ad806500e718e43c0406580be003c03284ab00e601fe0508b6116d62fcc71e8c9315ba02f4018c4ab01aa05bc07e833b079a250c17b8ed5063200c4855889d0dba104410d4073800e00e6289803880cb017c05a80d280bf003c02f8065010e01cc03bc83700c501ce032800700fd01ae0038375131a361c1758f6c80cb003c02f80d510f62dac56e8dd680bf003c032806b0c722fc400fc007095620dc0b7902901fa2b543e68bf31c7a324c10e8e03105600c419d914500be007c137890b17222992035c00f16ce0196039800f01aa21ec5b0806500b7001c255805a80cb0354007887b16d62b745b08c93016a001c06a8085095a05bc21c893f0a4a23ec2678c5880c7001c255843709ba148c56a8e3d20da0a5c5698cc719262fcc0b780fd067645143e68819105638ec485812713a50106003800f095a375456a8ad919720d4c020805b81fa0252024c007014a18cc0578057014d011e31980a5022d004605a8010804b001c281806d1b910046003875b02a5003e003800d9352046a003c00f004a001c02d804d0092003400880191ca22b5456d8bf31c7a32ac0fe87710e761cdc35b8ab319a6291450f80fd043a0864709831305b60b740fa401989520132008c025000e016c026804903fa12a4008400f804a001c02d804d001e009c050801916d62b74674804c80330094024800700b6013407e84a903fa13540e480a116c238f460f83670e6e0062013c081011a38e2006c00d000e32da006c063008e0124012800d00b60ea4013810080c700340128047016601240038cb700d2072402d80a3060607f425480630a4e2b5456c8bf31c7a32e410c87750632473c85280c108ee3b62031c007009232dc0068025008e016c0e480690166028c181870903fa136c26a8aa706ce25ac8d986690799016e0048048808f012400380468093001c0078048809f0b7c0ed8318809302d461d403f894a18c2015c49909610096003800b001e018c4d78017816a2f3a003c025000e07f4006802b09be32c43618ad319362b5471e8bf3007e005c21b800f0d8e2cbc35c801b0e761cdc8d98ab319a627d402780df1736291450f84a9043208749368e1303b607e482082a0807f00940068437115e00ae01586c3000d00ae00b814b007e023431a802b0146016201fc007004a005c0fe802b0036040406f8207017500ae0048006802f001c0fe8007004a003421b81a4800f001c00789b10c722f3a003c00d004a10dc0078007007e00ac00b84a901422dac56e8523099e052c26680b521a6016a00bc007002d00fe003802502a2005c019c4a9039214c200bc0bb0296133405a80e5007e037400b8112800f001c0068025086e1384457836b039202d405d86c90109001e006800f000e00cc051863311c21c7c1968c5c806700340128437001e13842948ad515ae2b645f98e3d132232e4015804901fa12a40e481030eea0c6443e84ed108e212c5b88033048209f43389162806703f424e8d4f1db100ae006802b0049001e319800d004a10dc0078007006612a40e4852b15b232e443e80c9099a2114313858900b731743bd4033804a003421b88af0091001e012800d086e003c8da8ad515ae2b645f98e3d132232e435a803301fa12a40e481030eea21f4276884716e21b0445389f511d6090424e80068067003401291b515ae29dc21b8033108a213c05d804500ce041c02d82bb05da199a022c0690216044c2cb83288067003401284e1086e0dc2012c00b00c6002c364800f1eed00360068c29001a3864006800f00c90036006884f004a003c019804500d601340e4888116c22dac5f98add009a002c07e84a903fa0642035c00f004a00cc0048045816a3de2019c0250066002c00684df109e01140e48881100a2daa022c0bf01b6046436180b4806700340a886c9006500960128c29008a009404b800f0102389c71440659362025c7164045804a30ba013c1c901ce1e34473826c804b003442780251bfa009c05f80450e7e015605a80e2808b009c0268025001a213c457888316be326c4739154804f003442780251bfa0154012800d004e1d0c3a08c77115e107c4ea91911591009e006802500aa) (ReplayFast.packedGroup 6 0x8405980110026002c02a401381fa00e403d8ad517e6022c10e8d4f093a2b5c53b8009006e445c0098047009e014c4fa825920aa33ea008c00104062dac56e807900fe0262004c00916622cec56e8011003201b45f9804d01fa086401981e1099e0472008c011009a009402d8026802301ec0264009809a004401c8008802300640118011005231da008c04d002202140318cb68023013400881c901422d845b58bf31c7a2b74836809501fa086476a8103076a00aa008c049007e01b4026807301fa00ac04886d90db608645f98a5515aa2ea4019833b099e024a001c0030021002e00f800a80b7016c00540198016000c00c409b858e002a00dc003003502668bd800a8003090c000408f8006023a002c00300090256947800a800f001c1ab4093800e10fa026c003009902460038b26811716ac00040899592002a043c2310001021600181008107000c078407fa1f2002a03dd029001501e6854800a80ef40cc0054073800e267a038c00718c501be003887480db001c3b4406b800e144a033c00308a5019600180c280c70ea40054061800633da02fc003014501760038bfc80b3001c72d40578006027202ac00700f5014e5628000809f1ab4000404b800e2432024c6b70001011e35c800080871264005403f8d56000201ec4d1001500ee216800a807312a40054037886e002a01ac1fd000100ce293800a806314a4005402d89ba002a015c771000100a60008003000e0024026809d08be30a40e480fd0ee21aac35b8a23164e05ec36b821d1b5204aa004c003009a002465b802580860002004c00300160004011804d1be22b6465c800915ae29dc5698cc715aa307c71e8bf30d561adc3b8800b0002000c39c865b145227d426e80fd1a9e087410c804f1a1e384c1148345037a0c4c28d82090682491c15b4009800600240264023800e000c0268069004a144c3b482510046078407e804b04310096000800b000601341a68023800e020401c40218d86000200acdd50015003e00380030a26052c07a80bb01e600dc129400d800602740a5809900b1002e001800a801302846144003801200060038001134a00ea000c007001e000405a8015108a03a42d8800301fa0bda001c0070006000405a8015108a003c0648f0f00160044256800c8023015c00d400d801e0034001800b016a034c21b801501aa22140188b6b099e3382007c0030016003c26e80b5002a00442558023004210dc01e4021800e000c000800f004602d400a800b002212ac3ab84dd01422d845b58e3d19262b7429180bd085a00848a286fb0ef5008606a81ed14da296416d802d1dad005600385fa80230004007800300aa02fc026800b01aa10dc4248dd702de12b456a8ad717e6324c53b8943053622740f6900114da00441458f25005212e2008c2bb056e0054138400f800e000c005801101422d8402d800e8023000c05d80548007000c0088007000600040068845016a03a40648f0f0eb600cc06486c90b1216340898093020e0364938400d800e02d43b34003800e008c0008845001a000c4d4814d004a140c036854507ae11941de840708163c8401a898d103a0c0403584c08007008c006843b00020084426804920662b545698ad717e629dc123803f008e000c07e802a808f001c011800d087600043ab8021009240cc56b8991007e29dc1238a3915aa307c5f9884d108a126425284ad13360a3c0298aa7154229640238b7903da07bc5c686590cae233407f88eb0f3a0702029c00709ba0fb40cc82890a2a28144888bfe8057014c015403f800e0172015c4dd087600fc10e821900562a9c0f381e303320a2462288c31409014e0038aed0b0a014c02ec6fb02de02c2029c21d043205f408f4003800e0034011843b004240cc56b8a77048e2b6465c8ad31a522b545f9800100921374424884d05e2080c5768b29005216140018079180a047c09282190482066a001c43b048e00a44bf86c10d6a000c10e4021800e0004011800d016a1d5c21d8845015e014c2678021036e30b2010c0690c4a02ec00e8b4b0042374408982d50f9e042c3308595020d014e011800d20a22b5c53b81b7016a00044228069087602ec02982bb050e1fb417686c9020e0112029c0670106014a023c20b005201bc2dd402981f200a2006c007001a001c0118001008e137493a8ad515a638f460f8d2900ba072407e84a906320c741a3805f0f4209941338fd90d6a1b044a286d70482070202fc0070046011c02e801f1336137493a8ad501fa12a45f9800120021ad436091f916221bec6dc405d809202fc08c4053800e02d4000884500a63c3a024c6c90045011e01180330d920122020cda90431008e0038022807718e45a64039811a320a000c0070002008e4d0811a8043001c435901c802f001c13a827704e63c9c43883568003001c000800f9336005a000c00700461d6c00089a500e50006010800f0002008c01c8437095a03541a9853116c22dac56e8523099e00ec1d48031800e1d6c05a80310186022454a403b800e307c0b780bb01fa02d40828460807312b404b809900fe02fa011c00f0002008c04c801f017d008600380211336348a018c0c901a2094c0d481128047375c56c8cb906a601f403b808c8043001c00780210c6600042568dd515b232e41a989a500fa023441b80630eb6)) (q (ReplayFast.packedGroup 3 0x2cc03680c9000602fc7d08626800f2cec59a8add1972026c03f8365007a010c01940058002020c03680c900e202043128059001200e4010805f010a006c2c4858b012e033c00a811515aa00bc0028891182a012c03088dd00b90006004800100de002c01080b300be009402280bb00de01a402b8017000e019c04780750546044c05380b30fe21e9c6ca805107c2308a005c001001202040468021185e021c6e34001801200b40008b3b166a2b7465c800b00fe00cc018803b00860d92005c00900022cec56e8077004230ba000c0090042002c008800104062dac56e807900fe0222008c07d185e021c7bd400b8012) (ReplayFast.packedGroup 2 0x6a00040018005019201b4035825103c2002401c80fd04322fcc56a8015004202cc006400580d601bc03680bb001e00740324003800a00040048007004200ac023801b009e037c04886db0dae000c0e48039008204aa001c08500be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700171 : (runProg 6 (evenMask 217) (s700171,get4 s700171 0) p700171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  intro h14 h16 h24 h39 h40 h44 h64 h80 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2686 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u14 Z676 14),Z3361,(R u14 Z676 14),(R u14 Z676 14)⟩,(R u25 Z1357 25),(R u103 Z2007 103)⟩,⟨⟨Z160,(R (R (R Z2864 u24 24) u40 40) u64 64),Z160,Z160⟩,⟨(R Z932 u81 81),Z3522,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1478 89),(R u105 Z2152 105)⟩,⟨⟨Z276,Z3109,Z276,Z276⟩,⟨(R Z1093 u81 81),Z3672,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1587,(R u14 Z2333 14)⟩,⟨⟨(R u14 Z472 14),Z3249,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1229,Z3856,Z1229,Z1229⟩,(R (R Z1786 u33 33) u39 39),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2731 u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z735,Z3413,Z735,Z735⟩,Z1401,(R u103 Z2025 103)⟩,⟨⟨Z184,Z2964,Z184,Z184⟩,⟨Z967,Z3555,Z967,Z967⟩,(R u14 Z1510 14),(R u105 Z2209 105)⟩,⟨⟨Z306,(R Z3154 u121 121),Z306,Z306⟩,⟨Z1123,Z3738,Z1123,Z1123⟩,(R (R Z1627 u16 16) u24 24),Z2363⟩,⟨⟨Z530,Z3296,Z530,Z530⟩,⟨Z1245,Z3874,Z1245,Z1245⟩,(R u116 Z1847 116),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2754,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z763,Z3441,Z763,Z763⟩,Z1425,Z2068⟩,⟨⟨(R u1 Z211 1),Z3006,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1018,Z3586,Z1018,Z1018⟩,Z1541,(R u44 Z2239 44)⟩,⟨⟨(R u103 Z341 103),Z3183,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1161,Z3769,Z1161,Z1161⟩,(R Z1655 u80 80),Z2398⟩,⟨⟨(R u44 Z569 44),Z3312,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1288,Z3901,Z1288,Z1288⟩,(R u103 Z1899 103),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z898,Z3465,Z898,Z898⟩,Z1441,(R u105 Z2106 105)⟩,⟨⟨(R u14 Z249 14),Z3052,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1050,Z3632,Z1050,Z1050⟩,Z1563,(R u41 Z2295 41)⟩,⟨⟨Z383,Z3224,Z383,Z383⟩,⟨Z1182,Z3827,Z1182,Z1182⟩,Z1750,Z2424⟩,⟨⟨Z618,Z3328,Z618,Z618⟩,(R u89 Z1320 89),(R Z1947 u40 40),(R u116 Z2667 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2693 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u14 Z681 14),Z3378,(R u14 Z681 14),(R u14 Z681 14)⟩,(R u89 Z1370 89),(R u103 Z2013 103)⟩,⟨⟨Z172,(R u116 Z2872 116),Z172,Z172⟩,⟨Z941,Z3528,Z941,Z941⟩,(R u89 Z1485 89),(R u44 (R u41 Z2171 41) 44)⟩,⟨⟨Z286,(R Z3130 u57 57),Z286,Z286⟩,⟨Z1102,Z3697,Z1102,Z1102⟩,Z1594,Z2340⟩,⟨⟨(R Z483 u9 9),Z3256,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1233,Z3861,Z1233,Z1233⟩,(R u103 Z1796 103),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z739,Z3420,Z739,Z739⟩,Z1405,(R u103 Z2029 103)⟩,⟨⟨Z188,Z2983,Z188,Z188⟩,⟨Z981,Z3561,Z981,Z981⟩,(R u14 Z1514 14),(R Z2221 u108 108)⟩,⟨⟨(R Z322 u39 39),Z3163,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1129,Z3755,Z1129,Z1129⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2372⟩,⟨⟨Z543,Z3300,Z543,Z543⟩,⟨Z1249,Z3878,Z1249,Z1249⟩,(R u116 Z1856 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2791,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z769,Z3447,Z769,Z769⟩,Z1429,Z2072⟩,⟨⟨(R u65 Z221 65),(R Z3020 u57 57),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u116 Z1024 116),Z3596,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R Z1550 u78 78),(R u44 Z2243 44)⟩,⟨⟨(R u103 Z345 103),Z3191,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1165,Z3776,Z1165,Z1165⟩,Z1712,(R Z2408 u39 39)⟩,⟨⟨(R u44 Z581 44),Z3316,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u25 Z1292 25),Z3907,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1906,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z146,(R u103 Z2827 103),Z146,Z146⟩,⟨(R Z904 u17 17),Z3493,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u25 Z1448 25),(R u44 (R u41 Z2119 41) 44)⟩,⟨⟨(R u14 Z256 14),(R u44 Z3068 44),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1068 u17 17),Z3644,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1570,(R u105 Z2308 105)⟩,⟨⟨Z391,Z3230,Z391,Z391⟩,⟨Z1187,Z3831,Z1187,Z1187⟩,Z1755,(R u103 Z2428 103)⟩,⟨⟨(R u14 Z626 14),Z3333,(R u14 Z626 14),(R u14 Z626 14)⟩,(R u89 Z1324 89),Z1955,(R u116 Z2671 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2700 49),Z35,Z35⟩,⟨(R u14 Z691 14),Z3390,(R u14 Z691 14),(R u14 Z691 14)⟩,(R u89 Z1380 89),(R u103 Z2017 103)⟩,⟨⟨Z176,(R u116 Z2884 116),Z176,Z176⟩,⟨Z945,Z3534,Z945,Z945⟩,(R u89 Z1492 89),(R u44 Z2177 44)⟩,⟨⟨(R Z295 u78 78),Z3135,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1115,Z3704,Z1115,Z1115⟩,Z1598,(R u14 Z2344 14)⟩,⟨⟨(R (R Z506 u73 73) u78 78),Z3261,(R (R Z506 u73 73) u78 78),(R (R Z506 u73 73) u78 78)⟩,⟨Z1237,Z3865,Z1237,Z1237⟩,(R u103 Z1809 103),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z744,Z3428,Z744,Z744⟩,Z1409,(R u103 Z2060 103)⟩,⟨⟨Z193,Z2990,Z193,Z193⟩,⟨Z992,Z3572,Z992,Z992⟩,Z1518,(R u44 Z2231 44)⟩,⟨⟨(R u103 Z330 103),Z3175,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1142,Z3759,Z1142,Z1142⟩,Z1637,(R Z2380 u78 78)⟩,⟨⟨Z547,Z3304,Z547,Z547⟩,⟨(R u25 Z1256 25),Z3882,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1871,Z2575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2802,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z774 u80 80),Z3454,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1433,Z2076⟩,⟨⟨(R u65 Z231 65),Z3031,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u116 Z1031 116),Z3613,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1555,(R u41 Z2281 41)⟩,⟨⟨Z354,(R Z3205 u118 118),Z354,Z354⟩,⟨(R Z1169 u24 24),Z3787,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1729,(R u103 Z2413 103)⟩,⟨⟨Z594,Z3320,Z594,Z594⟩,⟨(R u25 Z1297 25),Z3914,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1922 u97 97),(R u116 Z2659 116)⟩⟩,⟨⟨⟨Z151,Z2831,Z151,Z151⟩,⟨(R Z908 u17 17),Z3503,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1458 25),(R u41 Z2123 41)⟩,⟨⟨(R u14 Z261 14),(R u116 Z3083 116),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1076,Z3654,Z1076,Z1076⟩,Z1575,(R u105 Z2315 105)⟩,⟨⟨(R Z401 u80 80),(R Z3234 u64 64),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1192,Z3847,Z1192,Z1192⟩,(R Z1759 u97 97),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z633,Z3339,Z633,Z633⟩,(R u25 Z1343 25),(R Z1971 u118 118),(R u116 Z2675 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2720 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u14 Z695 14) u16 16),Z3395,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,Z1392,(R u103 Z2021 103)⟩,⟨⟨Z180,Z2957,Z180,Z180⟩,⟨Z955,Z3540,Z955,Z955⟩,(R u14 Z1503 14),(R u41 Z2184 41)⟩,⟨⟨Z300,Z3145,Z300,Z300⟩,⟨(R Z1119 u24 24),Z3729,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1602,(R u14 Z2348 14)⟩,⟨⟨Z518,Z3292,Z518,Z518⟩,⟨Z1241,Z3870,Z1241,Z1241⟩,(R u44 Z1820 44),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z748 u16 16),Z3434,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1413,(R u103 Z2064 103)⟩,⟨⟨(R u1 Z200 1),(R Z2997 u121 121),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3579,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1530,(R u44 Z2235 44)⟩,⟨⟨Z334,(R Z3179 u64 64),Z334,Z334⟩,⟨(R Z1146 u118 118),Z3763,(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z1647,Z2386⟩,⟨⟨(R Z562 u73 73),Z3308,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1272 89),Z3886,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R (R Z1892 u33 33) u39 39),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u103 Z2816 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,Z3460,Z894,Z894⟩,Z1437,(R u41 Z2090 41)⟩,⟨⟨(R u65 Z238 65),Z3043,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1042,Z3617,Z1042,Z1042⟩,Z1559,(R u41 Z2288 41)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z3209 u118 118),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1173 u24 24),Z3814,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1734 u33 33),(R u103 Z2417 103)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3324,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u89 Z1316 89),Z1932,(R u116 Z2663 116)⟩⟩,⟨⟨⟨Z155,Z2840,Z155,Z155⟩,⟨Z926,Z3512,Z926,Z926⟩,(R u25 Z1465 25),(R u105 Z2148 105)⟩,⟨⟨(R u14 Z265 14),(R Z3101 u108 108),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1083,Z3665,Z1083,Z1083⟩,Z1583,Z2326⟩,⟨⟨(R Z405 u80 80),Z3240,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1198,Z3852,Z1198,Z1198⟩,Z1765,(R Z2482 u108 108)⟩,⟨⟨Z659,Z3345,Z659,Z659⟩,(R u25 Z1353 25),(R Z1975 u118 118),(R u116 Z2679 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2687 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u14 Z678 14),Z3366,(R u14 Z678 14),(R u14 Z678 14)⟩,Z1366,(R u103 Z2009 103)⟩,⟨⟨Z161,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z161,Z161⟩,⟨(R Z933 u81 81),Z3524,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1479 89),(R u105 Z2153 105)⟩,⟨⟨Z277,Z3115,Z277,Z277⟩,⟨(R Z1094 u81 81),Z3675,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1588,Z2337⟩,⟨⟨(R u14 Z476 14),Z3250,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1230,Z3858,Z1230,Z1230⟩,(R (R Z1787 u33 33) u39 39),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2736,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z736,Z3415,Z736,Z736⟩,Z1402,(R u103 Z2026 103)⟩,⟨⟨Z185,Z2965,Z185,Z185⟩,⟨Z968,Z3557,Z968,Z968⟩,Z1511,(R u105 Z2210 105)⟩,⟨⟨Z308,(R Z3156 u121 121),Z308,Z308⟩,⟨Z1124,Z3741,Z1124,Z1124⟩,(R (R Z1628 u24 24) u64 64),Z2366⟩,⟨⟨Z531,Z3297,Z531,Z531⟩,⟨Z1246,Z3875,Z1246,Z1246⟩,Z1848,(R Z2548 u52 52)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z765,Z3443,Z765,Z765⟩,Z1426,Z2069⟩,⟨⟨(R u1 Z212 1),Z3009,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u116 Z1019 116),Z3589,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1544,(R u44 Z2240 44)⟩,⟨⟨(R u103 Z342 103),(R Z3184 u64 64),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1162,Z3771,Z1162,Z1162⟩,(R Z1656 u80 80),Z2401⟩,⟨⟨(R u44 Z574 44),Z3313,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u25 Z1289 25),Z3902,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R u103 Z1900 103),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u103 Z2821 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z899,Z3467,Z899,Z899⟩,Z1442,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z250,(R u44 Z3055 44),Z250,Z250⟩,⟨Z1051,Z3637,Z1051,Z1051⟩,Z1567,Z2300⟩,⟨⟨Z385,Z3225,Z385,Z385⟩,⟨Z1183,Z3828,Z1183,Z1183⟩,Z1751,(R u103 Z2425 103)⟩,⟨⟨(R u14 Z620 14),Z3330,(R u14 Z620 14),(R u14 Z620 14)⟩,(R u89 Z1321 89),(R Z1948 u40 40),(R u116 Z2668 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2694 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u14 Z688 14),Z3384,(R u14 Z688 14),(R u14 Z688 14)⟩,(R u89 Z1371 89),(R u103 Z2014 103)⟩,⟨⟨Z173,(R u116 Z2873 116),Z173,Z173⟩,⟨Z942,Z3530,Z942,Z942⟩,(R u89 Z1486 89),(R u44 (R u41 Z2172 41) 44)⟩,⟨⟨Z289,(R Z3131 u57 57),Z289,Z289⟩,⟨Z1104,Z3699,Z1104,Z1104⟩,Z1595,Z2341⟩,⟨⟨Z499,Z3258,Z499,Z499⟩,⟨Z1234,Z3862,Z1234,Z1234⟩,(R u103 Z1797 103),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z740,Z3422,Z740,Z740⟩,Z1406,(R u103 Z2057 103)⟩,⟨⟨Z189,Z2984,Z189,Z189⟩,⟨(R Z986 u81 81),Z3564,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1515,(R u44 Z2228 44)⟩,⟨⟨(R Z326 u39 39),Z3164,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1133,Z3756,Z1133,Z1133⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z2377 u78 78)⟩,⟨⟨Z544,Z3301,Z544,Z544⟩,⟨Z1250,Z3879,Z1250,Z1250⟩,(R u116 Z1860 116),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2792,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z771 u80 80),Z3449,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1430,Z2073⟩,⟨⟨(R u65 Z225 65),(R Z3023 u57 57),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u116 Z1025 116),Z3608,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z1551 u78 78),(R u44 Z2245 44)⟩,⟨⟨(R u103 Z346 103),Z3194,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1166,Z3778,Z1166,Z1166⟩,Z1723,(R u103 Z2410 103)⟩,⟨⟨(R u44 Z585 44),Z3317,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u25 Z1293 25),Z3908,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1907,(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z147,Z2828,Z147,Z147⟩,⟨(R Z905 u17 17),Z3495,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u25 Z1452 25),(R u44 (R u41 Z2120 41) 44)⟩,⟨⟨(R u14 Z258 14),(R (R Z3074 u52 52) u64 64),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1070,Z3647,Z1070,Z1070⟩,Z1571,(R u105 Z2309 105)⟩,⟨⟨Z395,Z3231,Z395,Z395⟩,⟨Z1188,Z3832,Z1188,Z1188⟩,Z1756,Z2431⟩,⟨⟨(R u14 Z627 14),Z3335,(R u14 Z627 14),(R u14 Z627 14)⟩,Z1340,Z1957,(R u116 Z2672 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2705,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u14 Z692 14) u16 16),Z3392,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,(R u89 Z1381 89),(R u103 Z2018 103)⟩,⟨⟨Z177,(R u116 Z2885 116),Z177,Z177⟩,⟨Z946,Z3536,Z946,Z946⟩,Z1497,(R u41 Z2181 41)⟩,⟨⟨(R Z297 u78 78),Z3139,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1116 u24 24),Z3706,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1599,(R u14 Z2345 14)⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3262,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,⟨Z1238,Z3866,Z1238,Z1238⟩,(R u103 Z1810 103),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2747,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z745 u16 16),Z3430,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1410,(R u103 Z2061 103)⟩,⟨⟨Z194,Z2991,Z194,Z194⟩,⟨Z997,Z3575,Z997,Z997⟩,(R u14 Z1519 14),(R u44 Z2232 44)⟩,⟨⟨Z331,Z3176,Z331,Z331⟩,⟨(R Z1143 u118 118),Z3760,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1641,(R Z2381 u78 78)⟩,⟨⟨Z548,Z3305,Z548,Z548⟩,⟨(R u25 Z1257 25),Z3883,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1879,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2805,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z775 u80 80),Z3455,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1434,Z2082⟩,⟨⟨(R u65 Z232 65),Z3032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u116 Z1033 116),Z3614,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1556,(R u41 Z2282 41)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3206 u118 118),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1170 u24 24),Z3791,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1730,Z2414⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨(R u25 Z1298 25),Z3915,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1924,(R u116 Z2660 116)⟩⟩,⟨⟨⟨Z152,(R u103 Z2832 103),Z152,Z152⟩,⟨Z920,Z3505,Z920,Z920⟩,(R u25 Z1459 25),(R u41 Z2125 41)⟩,⟨⟨(R u14 Z262 14),(R u116 Z3087 116),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1077,Z3656,Z1077,Z1077⟩,Z1579,(R u105 Z2319 105)⟩,⟨⟨Z402,(R Z3235 u64 64),Z402,Z402⟩,⟨Z1195,Z3848,Z1195,Z1195⟩,(R Z1761 u97 97),Z2463⟩,⟨⟨Z634,Z3340,Z634,Z634⟩,(R u25 Z1344 25),Z1972,(R u116 Z2676 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u113 Z2724 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u14 Z696 14),Z3397,(R u14 Z696 14),(R u14 Z696 14)⟩,Z1394,(R u103 Z2022 103)⟩,⟨⟨Z181,Z2958,Z181,Z181⟩,⟨Z956,Z3542,Z956,Z956⟩,Z1504,(R u41 Z2186 41)⟩,⟨⟨Z302,Z3146,Z302,Z302⟩,⟨Z1120,Z3732,Z1120,Z1120⟩,Z1605,(R u14 Z2349 14)⟩,⟨⟨Z519,Z3293,Z519,Z519⟩,⟨Z1242,Z3871,Z1242,Z1242⟩,Z1822,(R u49 Z2529 49)⟩⟩,⟨⟨⟨Z87,Z2751,Z87,Z87⟩,⟨(R Z749 u16 16),Z3436,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1414,(R u103 Z2065 103)⟩,⟨⟨(R u1 Z205 1),Z2999,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3581,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1535,(R u44 Z2236 44)⟩,⟨⟨(R u103 Z335 103),(R Z3180 u64 64),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1147 u118 118),Z3764,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1650,Z2388⟩,⟨⟨(R Z564 u73 73),Z3309,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1273 89),Z3893,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R (R Z1894 u33 33) u39 39),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z895,Z3462,Z895,Z895⟩,Z1438,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z239 65),(R Z3047 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1044,Z3618,Z1044,Z1044⟩,Z1560,(R u41 Z2289 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3210 u118 118),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1176,Z3821,Z1176,Z1176⟩,(R Z1736 u33 33),Z2418⟩,⟨⟨(R Z615 u108 108),Z3325,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u89 Z1317 89),Z1941,(R u116 Z2664 116)⟩⟩,⟨⟨⟨Z157,(R (R (R Z2861 u40 40) u52 52) u64 64),Z157,Z157⟩,⟨Z927,Z3514,Z927,Z927⟩,(R u25 Z1466 25),(R u105 Z2149 105)⟩,⟨⟨Z266,Z3105,Z266,Z266⟩,⟨Z1084,Z3666,Z1084,Z1084⟩,Z1584,Z2329⟩,⟨⟨Z459,Z3244,Z459,Z459⟩,⟨Z1199,Z3853,Z1199,Z1199⟩,Z1773,(R (R Z2483 u80 80) u108 108)⟩,⟨⟨Z660,Z3347,Z660,Z660⟩,(R u25 Z1354 25),(R Z1976 u118 118),(R u116 Z2680 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2688 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u14 Z679 14),Z3368,(R u14 Z679 14),(R u14 Z679 14)⟩,(R u89 Z1368 89),(R u103 Z2011 103)⟩,⟨⟨Z163,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z163,Z163⟩,⟨(R Z934 u81 81),Z3525,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1480 89),(R Z2169 u108 108)⟩,⟨⟨Z283,Z3121,Z283,Z283⟩,⟨Z1095,Z3677,Z1095,Z1095⟩,Z1589,(R u14 Z2338 14)⟩,⟨⟨(R u14 Z477 14),Z3252,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1231,Z3859,Z1231,Z1231⟩,(R (R Z1788 u33 33) u39 39),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z61,Z2737,Z61,Z61⟩,⟨Z737,Z3417,Z737,Z737⟩,Z1403,(R u103 Z2027 103)⟩,⟨⟨Z186,(R Z2970 u57 57),Z186,Z186⟩,⟨Z969,Z3559,Z969,Z969⟩,(R u14 Z1512 14),(R u105 Z2211 105)⟩,⟨⟨Z314,(R Z3157 u121 121),Z314,Z314⟩,⟨Z1126,Z3750,Z1126,Z1126⟩,(R (R Z1629 u16 16) u64 64),Z2367⟩,⟨⟨(R Z536 u9 9),Z3298,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1247,Z3876,Z1247,Z1247⟩,(R u116 Z1850 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2787,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z767,Z3445,Z767,Z767⟩,Z1427,Z2070⟩,⟨⟨(R u1 Z213 1),Z3017,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1020,Z3591,Z1020,Z1020⟩,(R Z1547 u78 78),(R u44 Z2241 44)⟩,⟨⟨Z343,Z3188,Z343,Z343⟩,⟨Z1163,Z3773,Z1163,Z1163⟩,(R Z1657 u80 80),(R Z2403 u39 39)⟩,⟨⟨(R u44 Z575 44),Z3314,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u25 Z1290 25),Z3903,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R u103 Z1901 103),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨⟨Z139,Z2822,Z139,Z139⟩,⟨Z901,Z3488,Z901,Z901⟩,Z1444,Z2117⟩,⟨⟨Z251,Z3056,Z251,Z251⟩,⟨(R Z1065 u17 17),Z3639,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1568,(R u105 Z2303 105)⟩,⟨⟨Z386,Z3226,Z386,Z386⟩,⟨Z1185,Z3829,Z1185,Z1185⟩,Z1753,(R u103 Z2426 103)⟩,⟨⟨(R u14 Z621 14),Z3331,(R u14 Z621 14),(R u14 Z621 14)⟩,(R u89 Z1322 89),Z1949,(R u116 Z2669 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2698 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u14 Z689 14),Z3385,(R u14 Z689 14),(R u14 Z689 14)⟩,(R u89 Z1378 89),(R u103 Z2015 103)⟩,⟨⟨Z174,Z2875,Z174,Z174⟩,⟨Z943,Z3531,Z943,Z943⟩,(R u89 Z1490 89),(R u44 (R u41 Z2173 41) 44)⟩,⟨⟨Z292,Z3133,Z292,Z292⟩,⟨Z1105,Z3701,Z1105,Z1105⟩,Z1596,(R u14 Z2342 14)⟩,⟨⟨Z500,Z3259,Z500,Z500⟩,⟨Z1235,Z3863,Z1235,Z1235⟩,(R u103 Z1798 103),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2744,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z741,Z3424,Z741,Z741⟩,Z1407,(R u103 Z2058 103)⟩,⟨⟨Z190,Z2985,Z190,Z190⟩,⟨(R Z988 u81 81),Z3569,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u14 Z1516 14),(R u44 Z2229 44)⟩,⟨⟨Z328,Z3165,Z328,Z328⟩,⟨Z1135,Z3757,Z1135,Z1135⟩,Z1634,(R Z2378 u78 78)⟩,⟨⟨Z545,Z3302,Z545,Z545⟩,⟨Z1252,Z3880,Z1252,Z1252⟩,(R u116 Z1863 116),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z772 u80 80),Z3451,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1431,Z2074⟩,⟨⟨(R u65 Z226 65),(R Z3025 u57 57),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1027,Z3609,Z1027,Z1027⟩,(R Z1552 u78 78),(R u44 Z2247 44)⟩,⟨⟨Z347,Z3200,Z347,Z347⟩,⟨Z1167,Z3782,Z1167,Z1167⟩,Z1724,Z2411⟩,⟨⟨(R Z586 u16 16),Z3318,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u25 Z1294 25),Z3910,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R u103 Z1911 103),(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z148,(R u103 Z2829 103),Z148,Z148⟩,⟨(R Z906 u17 17),Z3496,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1453 25),(R u44 (R u41 Z2121 41) 44)⟩,⟨⟨Z259,(R u116 Z3080 116),Z259,Z259⟩,⟨Z1071,Z3649,Z1071,Z1071⟩,Z1572,(R u105 Z2313 105)⟩,⟨⟨Z398,(R Z3232 u64 64),Z398,Z398⟩,⟨Z1190,Z3842,Z1190,Z1190⟩,Z1757,Z2435⟩,⟨⟨(R u14 Z628 14),Z3336,(R u14 Z628 14),(R u14 Z628 14)⟩,Z1341,Z1959,(R u116 Z2673 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2718 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u14 Z693 14) u16 16),Z3393,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R u89 Z1382 89),(R u103 Z2019 103)⟩,⟨⟨Z178,(R Z2890 u118 118),Z178,Z178⟩,⟨Z953,Z3538,Z953,Z953⟩,Z1500,(R u41 Z2182 41)⟩,⟨⟨(R Z298 u78 78),Z3140,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1117 u24 24),Z3725,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1600,Z2346⟩,⟨⟨Z512,Z3263,Z512,Z512⟩,⟨Z1239,Z3868,Z1239,Z1239⟩,(R Z1815 u97 97),Z2522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2748,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z746 u16 16),Z3432,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1411,(R u103 Z2062 103)⟩,⟨⟨(R u1 Z195 1),(R Z2994 u121 121),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1003,Z3577,Z1003,Z1003⟩,(R u14 Z1520 14),(R u44 Z2233 44)⟩,⟨⟨Z332,Z3177,Z332,Z332⟩,⟨(R Z1144 u118 118),Z3761,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1643,Z2382⟩,⟨⟨Z556,Z3306,Z556,Z556⟩,⟨(R u25 Z1261 25),Z3884,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1880,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2813 u39 39),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z776,Z3456,Z776,Z776⟩,Z1435,(R u41 Z2085 41)⟩,⟨⟨(R u65 Z233 65),Z3034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u116 Z1034 116),Z3615,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1557,(R u41 Z2283 41)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3207,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1171 u24 24),Z3803,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1731,Z2415⟩,⟨⟨(R Z612 u80 80),Z3322,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1314,Z3916,Z1314,Z1314⟩,Z1929,(R u116 Z2661 116)⟩⟩,⟨⟨⟨Z153,(R u103 Z2833 103),Z153,Z153⟩,⟨Z921,Z3509,Z921,Z921⟩,(R u25 Z1460 25),(R u41 Z2126 41)⟩,⟨⟨Z263,(R u116 Z3093 116),Z263,Z263⟩,⟨Z1078,Z3660,Z1078,Z1078⟩,Z1581,(R u105 Z2320 105)⟩,⟨⟨(R Z403 u80 80),(R Z3236 u64 64),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1196,Z3849,Z1196,Z1196⟩,(R Z1762 u97 97),Z2464⟩,⟨⟨(R Z644 u9 9),Z3341,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1345 25),(R Z1973 u118 118),(R u116 Z2677 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2725 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u14 Z697 14) u16 16),Z3399,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,Z1399,(R u103 Z2023 103)⟩,⟨⟨Z182,Z2959,Z182,Z182⟩,⟨(R Z960 u17 17),Z3543,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u14 Z1508 14),(R u105 Z2207 105)⟩,⟨⟨Z303,Z3147,Z303,Z303⟩,⟨(R Z1121 u24 24),Z3733,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1606,Z2357⟩,⟨⟨Z520,Z3294,Z520,Z520⟩,⟨Z1243,Z3872,Z1243,Z1243⟩,(R u44 Z1833 44),(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z88,Z2752,Z88,Z88⟩,⟨Z761,Z3437,Z761,Z761⟩,Z1417,(R u103 Z2066 103)⟩,⟨⟨(R u1 Z206 1),Z3004,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3582,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1537,(R u44 Z2237 44)⟩,⟨⟨(R u103 Z336 103),(R Z3181 u64 64),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1148,Z3765,Z1148,Z1148⟩,(R Z1653 u80 80),Z2389⟩,⟨⟨Z565,Z3310,Z565,Z565⟩,⟨(R u89 Z1277 89),Z3896,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1896 u33 33),(R Z2600 u52 52)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z896,Z3463,Z896,Z896⟩,Z1439,(R u105 Z2101 105)⟩,⟨⟨Z244,(R Z3049 u121 121),Z244,Z244⟩,⟨Z1045,Z3619,Z1045,Z1045⟩,Z1561,(R u41 Z2293 41)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3211,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1177,Z3823,Z1177,Z1177⟩,(R Z1737 u33 33),(R u103 Z2422 103)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3326,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u89 Z1318 89),(R Z1945 u40 40),(R u116 Z2665 116)⟩⟩,⟨⟨⟨Z158,(R (R (R Z2862 u24 24) u52 52) u64 64),Z158,Z158⟩,⟨Z928,Z3515,Z928,Z928⟩,Z1471,(R u105 Z2150 105)⟩,⟨⟨(R u14 Z267 14),Z3107,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1090 u81 81),Z3668,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1585,Z2331⟩,⟨⟨(R u14 Z470 14),Z3245,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1200,Z3854,Z1200,Z1200⟩,Z1774,(R (R Z2484 u80 80) u108 108)⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3351,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,(R u25 Z1355 25),(R u103 Z2005 103),Z2681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2692 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u14 Z680 14),Z3375,(R u14 Z680 14),(R u14 Z680 14)⟩,(R u89 Z1369 89),(R u103 Z2012 103)⟩,⟨⟨Z165,(R u116 Z2871 116),Z165,Z165⟩,⟨Z936,Z3527,Z936,Z936⟩,(R u89 Z1484 89),Z2170⟩,⟨⟨Z285,(R Z3126 u57 57),Z285,Z285⟩,⟨Z1101,Z3679,Z1101,Z1101⟩,Z1593,(R u14 Z2339 14)⟩,⟨⟨(R u14 Z478 14),Z3253,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1232,Z3860,Z1232,Z1232⟩,(R (R Z1791 u33 33) u39 39),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z738,Z3418,Z738,Z738⟩,Z1404,(R u103 Z2028 103)⟩,⟨⟨Z187,(R Z2971 u57 57),Z187,Z187⟩,⟨Z979,Z3560,Z979,Z979⟩,Z1513,(R u105 Z2212 105)⟩,⟨⟨Z317,Z3158,Z317,Z317⟩,⟨Z1127,Z3753,Z1127,Z1127⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2369⟩,⟨⟨(R Z538 u9 9),Z3299,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1248,Z3877,Z1248,Z1248⟩,(R u116 Z1854 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2789,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z768,Z3446,Z768,Z768⟩,Z1428,Z2071⟩,⟨⟨Z218,Z3018,Z218,Z218⟩,⟨(R u116 Z1022 116),Z3595,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z1549 u78 78),(R u44 Z2242 44)⟩,⟨⟨(R u103 Z344 103),Z3190,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1164,Z3774,Z1164,Z1164⟩,(R Z1658 u80 80),(R Z2404 u39 39)⟩,⟨⟨(R u44 Z580 44),Z3315,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u25 Z1291 25),Z3904,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1905,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z141,(R u103 Z2823 103),Z141,Z141⟩,⟨Z902,Z3491,Z902,Z902⟩,Z1447,(R u44 (R u41 Z2118 41) 44)⟩,⟨⟨(R u14 Z255 14),(R u44 Z3062 44),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1067 u17 17),Z3641,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1569,(R u105 Z2307 105)⟩,⟨⟨Z389,Z3227,Z389,Z389⟩,⟨Z1186,Z3830,Z1186,Z1186⟩,Z1754,Z2427⟩,⟨⟨(R u14 Z622 14),Z3332,(R u14 Z622 14),(R u14 Z622 14)⟩,(R u89 Z1323 89),(R Z1950 u40 40),(R u116 Z2670 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2699 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u14 Z690 14),Z3388,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u89 Z1379 89),(R u103 Z2016 103)⟩,⟨⟨Z175,(R u116 Z2883 116),Z175,Z175⟩,⟨Z944,Z3533,Z944,Z944⟩,(R u89 Z1491 89),(R u44 (R u41 Z2174 41) 44)⟩,⟨⟨(R Z294 u78 78),Z3134,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1113,Z3703,Z1113,Z1113⟩,Z1597,Z2343⟩,⟨⟨Z501,Z3260,Z501,Z501⟩,⟨Z1236,Z3864,Z1236,Z1236⟩,(R u103 Z1808 103),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z742,Z3427,Z742,Z742⟩,Z1408,(R u103 Z2059 103)⟩,⟨⟨Z192,Z2989,Z192,Z192⟩,⟨Z989,Z3570,Z989,Z989⟩,(R u14 Z1517 14),(R u44 Z2230 44)⟩,⟨⟨Z329,Z3167,Z329,Z329⟩,⟨Z1138,Z3758,Z1138,Z1138⟩,Z1636,(R Z2379 u78 78)⟩,⟨⟨Z546,Z3303,Z546,Z546⟩,⟨Z1253,Z3881,Z1253,Z1253⟩,(R Z1866 u108 108),(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z113,Z2796,Z113,Z113⟩,⟨(R Z773 u80 80),Z3452,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1432,Z2075⟩,⟨⟨(R u65 Z227 65),Z3030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u116 Z1030 116),Z3612,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1553,Z2276⟩,⟨⟨Z353,Z3203,Z353,Z353⟩,⟨Z1168,Z3783,Z1168,Z1168⟩,Z1725,Z2412⟩,⟨⟨Z593,Z3319,Z593,Z593⟩,⟨(R u25 Z1296 25),Z3911,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R u103 Z1912 103),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z149,(R u103 Z2830 103),Z149,Z149⟩,⟨(R Z907 u17 17),Z3500,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1454 25),(R u41 Z2122 41)⟩,⟨⟨Z260,Z3082,Z260,Z260⟩,⟨Z1072,Z3651,Z1072,Z1072⟩,Z1573,(R u105 Z2314 105)⟩,⟨⟨(R Z400 u80 80),(R Z3233 u64 64),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1191,Z3845,Z1191,Z1191⟩,Z1758,(R u44 Z2436 44)⟩,⟨⟨Z632,Z3337,Z632,Z632⟩,(R u25 Z1342 25),Z1968,(R u116 Z2674 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2719 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u14 Z694 14) u16 16),Z3394,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,(R u89 Z1383 89),(R u103 Z2020 103)⟩,⟨⟨Z179,Z2946,Z179,Z179⟩,⟨Z954,Z3539,Z954,Z954⟩,Z1502,(R u41 Z2183 41)⟩,⟨⟨(R Z299 u78 78),Z3141,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1118 u24 24),Z3726,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1601,(R u14 Z2347 14)⟩,⟨⟨Z517,Z3291,Z517,Z517⟩,⟨Z1240,Z3869,Z1240,Z1240⟩,Z1818,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z747 u16 16),Z3433,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1412,(R u103 Z2063 103)⟩,⟨⟨(R u1 Z199 1),(R Z2996 u121 121),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3578,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1528,(R u44 Z2234 44)⟩,⟨⟨(R u103 Z333 103),Z3178,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1145 u118 118),Z3762,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1645,Z2385⟩,⟨⟨Z557,Z3307,Z557,Z557⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3885,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1881,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2815,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z883,Z3458,Z883,Z883⟩,Z1436,(R u41 Z2086 41)⟩,⟨⟨(R u65 Z237 65),Z3042,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1036,Z3616,Z1036,Z1036⟩,Z1558,(R u41 Z2287 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3208 u118 118),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1172 u24 24),Z3810,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1733 u33 33),(R u103 Z2416 103)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3323,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u89 Z1315 89),Z1930,(R u116 Z2662 116)⟩⟩,⟨⟨⟨Z154,Z2835,Z154,Z154⟩,⟨Z922,Z3510,Z922,Z922⟩,(R u25 Z1464 25),(R u41 Z2127 41)⟩,⟨⟨(R u14 Z264 14),(R u116 Z3096 116),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1082,Z3661,Z1082,Z1082⟩,Z1582,(R u105 Z2321 105)⟩,⟨⟨(R Z404 u80 80),Z3237,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1197,Z3850,Z1197,Z1197⟩,(R Z1763 u97 97),Z2475⟩,⟨⟨Z658,Z3343,Z658,Z658⟩,(R u25 Z1352 25),(R Z1974 u118 118),(R u116 Z2678 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u113 Z2726 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z724,Z3412,Z724,Z724⟩,Z1400,(R u103 Z2024 103)⟩,⟨⟨Z183,Z2963,Z183,Z183⟩,⟨(R Z962 u17 17),Z3553,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1509,(R u105 Z2208 105)⟩,⟨⟨Z305,(R Z3152 u121 121),Z305,Z305⟩,⟨Z1122,Z3735,Z1122,Z1122⟩,Z1607,Z2358⟩,⟨⟨Z529,Z3295,Z529,Z529⟩,⟨Z1244,Z3873,Z1244,Z1244⟩,(R (R Z1841 u40 40) u52 52),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2753,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z762,Z3439,Z762,Z762⟩,Z1418,Z2067⟩,⟨⟨(R u1 Z207 1),Z3005,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1017,Z3585,Z1017,Z1017⟩,Z1539,(R u44 Z2238 44)⟩,⟨⟨Z340,(R Z3182 u64 64),Z340,Z340⟩,⟨Z1160,Z3767,Z1160,Z1160⟩,Z1654,Z2392⟩,⟨⟨Z567,Z3311,Z567,Z567⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3898,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R (R Z1897 u33 33) u39 39),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u103 Z2819 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z897,Z3464,Z897,Z897⟩,Z1440,(R u105 Z2102 105)⟩,⟨⟨Z247,(R Z3051 u121 121),Z247,Z247⟩,⟨Z1046,Z3620,Z1046,Z1046⟩,Z1562,(R u41 Z2294 41)⟩,⟨⟨Z382,Z3223,Z382,Z382⟩,⟨Z1181,Z3826,Z1181,Z1181⟩,Z1749,(R u103 Z2423 103)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3327,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u89 Z1319 89),(R Z1946 u40 40),(R u116 Z2666 116)⟩⟩,⟨⟨⟨Z159,(R (R (R Z2863 u24 24) u40 40) u52 52),Z159,Z159⟩,⟨(R Z931 u81 81),Z3521,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u89 Z1474 89),(R u105 Z2151 105)⟩,⟨⟨Z270,Z3108,Z270,Z270⟩,⟨(R Z1091 u81 81),Z3670,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1586,Z2332⟩,⟨⟨(R u14 Z471 14),Z3246,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1228,Z3855,Z1228,Z1228⟩,Z1775,(R Z2485 u80 80)⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3352,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,(R u25 Z1356 25),(R u103 Z2006 103),(R u49 Z2682 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700171 ok700171)
