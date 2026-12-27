import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s697827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144046262788374758) (lf 57349) (lf 57349)) (node (lf 981886983818403978) (lf 3309863) (lf 981886983818403978) (lf 981886983818403978)) (lf 12819325083) (lf 48933972287513)) (node (node (lf 79791760605864921497911300) (lf 1117028512710705334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613383) (lf 3260747) (lf 56627600613383) (lf 56627600613383)) (lf 21475369016) (lf 68725718556749)) (node (node (lf 2080497675) (lf 9445872513900345000124) (lf 2080497675) (lf 2080497675)) (node (lf 11142328842320922066958) (lf 3309941) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 119310502109321) (lf 141302345490653)) (node (node (lf 87421443301511) (lf 3285391) (lf 87421443301511) (lf 87421443301511)) (lf 12819308727) (lf 745557) (lf 16712081577))) (node (node (node (lf 4630683653) (lf 141303419363505) (lf 4630683653) (lf 4630683653)) (node (lf 120958896808084) (lf 3359023) (lf 120958896808084) (lf 120958896808084)) (lf 1135011022429913244) (lf 136904298930389)) (node (node (lf 110512261177481) (lf 16712130745) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833174565) (lf 3342675) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 139103322218653)) (node (node (lf 783713206178758790) (lf 14093884494345342271550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751733905) (lf 3162491) (lf 106114751733905) (lf 106114751733905)) (lf 129207314784459) (lf 876647)) (node (node (lf 48929945346057) (lf 3178765) (lf 48929945346057) (lf 48929945346057)) (lf 66524279136297) (lf 5704818709) (lf 109412288176133265261412394))) (node (node (node (lf 4764852231) (lf 13724936101521842143284) (lf 4764852231) (lf 4764852231)) (node (lf 87421577519247) (lf 3178809) (lf 87421577519247) (lf 87421577519247)) (lf 69823216672815) (lf 8255152219)) (node (node (lf 13624270987) (lf 67627146502203) (lf 13624270987) (lf 13624270987)) (node (lf 11342749833) (lf 3440993) (lf 11342749833) (lf 11342749833)) (lf 117111747289221) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 141304359002361) (lf 46731190542357) (lf 46731190542357)) (node (lf 12483739828) (lf 3383707) (lf 12483739828) (lf 12483739828)) (lf 114362968260804) (lf 1876133)) (node (node (lf 119309428007063) (lf 3162391) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 7986683991) (lf 7584194661))) (node (node (node (lf 40133315338247) (lf 69826975162455) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 16846119115)) (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 128655344124075) (lf 3539303) (lf 128655344124075) (lf 128655344124075)) (lf 126458200121478) (lf 140202833862815)) (node (node (lf 954848893111279748) (lf 141303956250849) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12148056213) (lf 1966192) (lf 12148056213) (lf 12148056213)) (lf 1504262754990080014) (lf 16577847527)) (node (node (lf 50031738707979) (lf 3326235) (lf 50031738707979) (lf 50031738707979)) (lf 9150418326558640242840) (lf 14967038103) (lf 69826572574767)))) (node (node (node (node (lf 1138821) (lf 1144045712696983726) (lf 1138821) (lf 1138821)) (node (lf 51129237069845) (lf 3424553) (lf 51129237069845) (lf 51129237069845)) (lf 16845856923) (lf 66526963769369)) (node (node (lf 110510650499207) (lf 66528440164409) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144912193109417990) (lf 3457357) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 141300197744825) (lf 105181121517887267174711324)) (node (node (lf 3154239495) (lf 2089087) (lf 3154239495) (lf 3154239495)) (node (lf 7010555477762724118670) (lf 3228023) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564270217) (lf 123709890961617)) (node (node (lf 118207768879239) (lf 3350935) (lf 118207768879239) (lf 118207768879239)) (lf 12819292327) (lf 1794261) (lf 1117024664420122792))) (node (node (node (lf 13221568645) (lf 1153054011731607728) (lf 13221568645) (lf 13221568645)) (node (lf 52228882915351) (lf 3506479) (lf 52228882915351) (lf 52228882915351)) (lf 35738356244511) (lf 136903762026649)) (node (node (lf 1138699) (lf 17249018073) (lf 1138699) (lf 1138699)) (node (lf 10920724715757726105608) (lf 3211609) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734143692805) (lf 139103053652125)) (node (node (lf 97316511015049) (lf 140204578889951) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912512144) (lf 3244411) (lf 864788446912512144) (lf 864788446912512144)) (lf 1679437) (lf 1925351)) (node (node (lf 48932092846101) (lf 3375377) (lf 48932092846101) (lf 48932092846101)) (lf 66524816023605) (lf 14564368581) (lf 16846250187))) (node (node (node (lf 79187223900077411688054791) (lf 136905641074869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 122606218076303) (lf 3391803) (lf 122606218076303) (lf 122606218076303)) (lf 96114251522628260181950494) (lf 6376087579)) (node (node (lf 909820593553129611) (lf 140204713140459) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 6789194545579406164104) (lf 3539297) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964839556) (lf 8523604059)) (node (node (lf 10182836931263069331460) (lf 141304358969585) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7852204085) (lf 3506559) (lf 7852204085) (lf 7852204085)) (lf 6375956551) (lf 1892455)) (node (node (lf 972878684850667668) (lf 3293463) (lf 972878684850667668) (lf 972878684850667668)) (lf 136901614297241) (lf 7986733143) (lf 68726792429645))) (node (node (node (lf 13745036271621) (lf 13798705064517816729654) (lf 13745036271621) (lf 13745036271621)) (node (lf 55528894308389) (lf 3342661) (lf 55528894308389) (lf 55528894308389)) (lf 140200551768223) (lf 1810525)) (node (node (lf 9887797112474236436484) (lf 14020088513050675347548) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 892971) (lf 3539307) (lf 892971) (lf 892971)) (lf 48933166964745) (lf 1008928926708973726)) (node (node (lf 17044108140551) (lf 9482770506747171700960) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 114912724066449) (lf 16175128777)) (node (node (lf 10404369013426501148682) (lf 3522845) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4228341803) (lf 9076798002144061472918) (lf 7449960495)))) (node (node (node (node (lf 73733) (lf 202317723713644) (lf 73733) (lf 73733)) (node (lf 103914386186389) (lf 3260715) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021021) (lf 103972048106303450790821912)) (node (node (lf 84122371432581) (lf 13872496543863466033208) (lf 84122371432581) (lf 84122371432581)) (node (lf 100616656707719) (lf 3457359) (lf 100616656707719) (lf 100616656707719)) (lf 141300197728433) (lf 139103053766861)) (node (node (lf 96216999387275) (lf 69827243532351) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 3342711) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7181279307) (lf 9445746397716005191888)) (node (node (lf 963857191877664902) (lf 3514795) (lf 963857191877664902) (lf 963857191877664902)) (lf 16577388711) (lf 6241853525) (lf 7449976939))) (node (node (node (lf 882795696851320965) (lf 68727597867061) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 34636696838159) (lf 3227955) (lf 34636696838159) (lf 34636696838159)) (lf 69823350956087) (lf 136903761928345)) (node (node (lf 614411) (lf 69827377979499) (lf 614411) (lf 614411)) (node (lf 1333096278779002888) (lf 3359067) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 11953940565911115726917) (lf 9298154428528259072156)) (node (node (lf 96766755192968) (lf 140204310388959) (lf 96766755192968) (lf 96766755192968)) (node (lf 1080969475564830864) (lf 3375485) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 6241755211) (lf 7315693637)) (node (node (lf 84628054252196339615170568) (lf 3490065) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953443865) (lf 14832803989) (lf 68727060930667))) (node (node (node (lf 10134610055) (lf 1117027413064843444) (lf 10134610055) (lf 10134610055)) (node (lf 122608365592727) (lf 3350935) (lf 122608365592727) (lf 122608365592727)) (lf 106115691372719) (lf 104576584825608357357895706)) (node (node (lf 237579) (lf 139105067163835) (lf 237579) (lf 237579)) (node (lf 7181033515) (lf 3260771) (lf 7181033515) (lf 7181033515)) (lf 4899528711) (lf 6376054815)) (node (node (lf 86321931657349) (lf 141304358904001) (lf 86321931657349) (lf 86321931657349)) (node (lf 11363716797751741415444) (lf 1277980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 7449862215) (lf 7986798663)) (node (node (lf 1269787) (lf 3473689) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 7986667543) (lf 1957999))) (node (node (node (lf 40133852209157) (lf 140204444672183) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229469349) (lf 3342663) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588483047582) (lf 68725718605901)) (node (node (lf 1140973579) (lf 1711436585663037532) (lf 1140973579) (lf 1140973579)) (node (lf 34637770743847) (lf 3441009) (lf 34637770743847) (lf 34637770743847)) (lf 12101460469257547055112) (lf 1843297)) (node (node (lf 30238650327047) (lf 9482761497348356702400) (lf 30238650327047) (lf 30238650327047)) (lf 7986421815) (lf 132506252353737) (lf 15503794345)) (node (node (lf 102814874558603) (lf 3490079) (lf 102814874558603) (lf 102814874558603)) (lf 8254873643) (lf 53332287348761) (lf 8523735087)))) (node (node (node (node (lf 172037) (lf 17248952559) (lf 172037) (lf 172037)) (node (lf 103364630364308) (lf 3391789) (lf 103364630364308) (lf 103364630364308)) (lf 139100905971869) (lf 136903762043081)) (node (node (lf 110511187370117) (lf 16712130805) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035923583082487942) (lf 3195219) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1153027620231151800) (lf 139103322218709)) (node (node (lf 96217938911371) (lf 69826438225983) (lf 96217938911371) (lf 96217938911371)) (node (lf 132503030849705) (lf 3449251) (lf 132503030849705) (lf 132503030849705)) (lf 6107521035) (lf 1153045214564909264)) (node (node (lf 13745439023113) (lf 3522823) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558569) (lf 6241820741) (lf 7449960523))) (node (node (node (lf 2617319431) (lf 68727329300533) (lf 2617319431) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 3473717) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 34638576082975) (lf 9150562459341049888920)) (node (node (lf 5033385995) (lf 68727732002875) (lf 5033385995) (lf 5033385995)) (node (lf 12416524455) (lf 3211615) (lf 12416524455) (lf 12416524455)) (lf 117111747322053) (lf 69825498701915)) (node (node (lf 114361021636744) (lf 9445881521099733975230) (lf 114361021636744) (lf 114361021636744)) (node (lf 168229171806260) (lf 3473789) (lf 168229171806260) (lf 168229171806260)) (lf 12249124504285601153092) (lf 6778560549)) (node (node (lf 101715094462613) (lf 3227925) (lf 101715094462613) (lf 101715094462613)) (lf 94298575369917379513745432) (lf 9003002018649834291348) (lf 8389501035))) (node (node (node (lf 7305658333200028598407) (lf 69827109511255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 999903581552459926) (lf 3473729) (lf 999903581552459926) (lf 999903581552459926)) (lf 140200686117039) (lf 14832853147)) (node (node (lf 139269) (lf 140204578660539) (lf 139269) (lf 139269)) (node (lf 10994736881380318601226) (lf 3424613) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 6912925767) (lf 140202833862875)) (node (node (lf 117108257235077) (lf 141304224751809) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443187381) (lf 1572928) (lf 16443187381) (lf 16443187381)) (lf 1504262754990112838) (lf 1958119)) (node (node (lf 50029725442059) (lf 3195163) (lf 50029725442059) (lf 50029725442059)) (lf 136902151184553) (lf 16577667287) (lf 69826572574823))) (node (node (node (lf 40134926016521) (lf 140204310323383) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724216359) (lf 3490121) (lf 30239724216359) (lf 30239724216359)) (lf 175926223028280) (lf 53332555767837)) (node (node (lf 25840603766799) (lf 141304224522429) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 3539313) (lf 34637770711055) (lf 34637770711055)) (lf 14027399367) (lf 193520556818524)) (node (node (lf 10256632915856673923078) (lf 3219847) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 3691307031) (lf 1080987069898653896) (lf 16711983305)) (node (node (lf 120407194820747) (lf 3326245) (lf 120407194820747) (lf 120407194820747)) (lf 12685107371) (lf 53332287332425) (lf 132507192058031))))) (node (node (node (node (node (lf 90119) (lf 1080995317913796782) (lf 90119) (lf 90119)) (node (lf 981886983952621706) (lf 3326247) (lf 981886983952621706) (lf 981886983952621706)) (lf 16845889723) (lf 66526426865689)) (node (node (lf 79791760605869319544422404) (lf 1144050110474928310) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724199943) (lf 3293515) (lf 30239724199943) (lf 30239724199943)) (lf 106115691421873) (lf 68725718556701)) (node (node (lf 3154239499) (lf 1153060609606779068) (lf 3154239499) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 3342709) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 13490495625) (lf 123710025179345)) (node (node (lf 100615985504407) (lf 3293443) (lf 100615985504407) (lf 100615985504407)) (lf 12416639143) (lf 745559) (lf 16174882985))) (node (node (node (lf 4630814725) (lf 17248952529) (lf 4630814725) (lf 4630814725)) (node (lf 1302559) (lf 3408175) (lf 1302559) (lf 1302559)) (lf 1135012671898681500) (lf 123709622493337)) (node (node (lf 110512261243017) (lf 16712114393) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 3391829) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 1187857) (lf 141304358985951) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 3187075) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221707) (lf 194620672491620)) (node (node (lf 48932092846103) (lf 3244301) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136281) (lf 7852433429) (lf 16846282987))) (node (node (node (lf 2617434119) (lf 139104933028069) (lf 2617434119) (lf 2617434119)) (node (lf 105014032031895) (lf 3211577) (lf 105014032031895) (lf 105014032031895)) (lf 69823216672799) (lf 6241869851)) (node (node (lf 11476885643) (lf 13946306041455445885018) (lf 11476885643) (lf 11476885643)) (node (lf 12416589993) (lf 3473761) (lf 12416589993) (lf 12416589993)) (lf 125907840311429) (lf 8523620447)) (node (node (lf 46730922074117) (lf 141304359002353) (lf 46730922074117) (lf 46730922074117)) (node (lf 1482805) (lf 3408255) (lf 1482805) (lf 1482805)) (lf 120960239378634) (lf 16443547845)) (node (node (lf 119309428007061) (lf 3211543) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184567) (lf 5973401623) (lf 68727060930637))) (node (node (node (lf 22541666164743) (lf 69826975162423) (lf 22541666164743) (lf 22541666164743)) (node (lf 3557105701) (lf 3195205) (lf 3557105701) (lf 3557105701)) (lf 105015642808479) (lf 14698504347)) (node (node (lf 237573) (lf 68727732084829) (lf 237573) (lf 237573)) (node (lf 128655344099466) (lf 3359083) (lf 128655344099466) (lf 128655344099466)) (lf 1646665) (lf 140202699612319)) (node (node (lf 954862087250813060) (lf 141303956250817) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16443154597) (lf 2031736) (lf 16443154597) (lf 16443154597)) (lf 12322920488879004368910) (lf 16040911015)) (node (node (lf 10404224882845128286218) (lf 3391773) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 9150449853405433495704) (lf 16577650887) (lf 7584210991)))) (node (node (node (node (lf 1138823) (lf 1974385) (lf 1138823) (lf 1138823)) (node (lf 6241361947) (lf 3457321) (lf 6241361947) (lf 6241361947)) (lf 9224227824150619963546) (lf 66526426767385)) (node (node (lf 92919001325703) (lf 66528305946681) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059377319) (lf 3539277) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744817) (lf 123709890977997)) (node (node (lf 3154370575) (lf 69827243729007) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715651750) (lf 3252619) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (lf 12819292311) (lf 1794263) (lf 1080990369708572840))) (node (node (node (lf 11074183301) (lf 2007157) (lf 11074183301) (lf 11074183301)) (node (lf 34636696870927) (lf 3522863) (lf 34636696870927) (lf 34636696870927)) (lf 69823350956091) (lf 136904298930377)) (node (node (lf 122891) (lf 17249018041) (lf 122891) (lf 122891)) (node (lf 1333096278779019300) (lf 3277145) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 55530236715013) (lf 9298167940976811344076)) (node (node (lf 114908697059465) (lf 140204578889919) (lf 114908697059465) (lf 114908697059465)) (node (lf 1080969475564880040) (lf 3277179) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 51132458688581) (lf 15705358564)) (node (node (lf 10330428896601853558792) (lf 3408145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638497305) (lf 14564368533) (lf 16846250155))) (node (node (node (lf 9597689991) (lf 139104664461493) (lf 9597689991) (lf 9597689991)) (node (lf 122608365592731) (lf 3473723) (lf 122608365592731) (lf 122608365592731)) (lf 106115691405487) (lf 8255135819)) (node (node (lf 1946296331) (lf 140204713140443) (lf 1946296331) (lf 1946296331)) (node (lf 1400875) (lf 3162467) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 6376087583)) (node (node (lf 10182981046451145187332) (lf 141304358969569) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3557072917) (lf 3539327) (lf 3557072917) (lf 3557072917)) (lf 5033746447) (lf 7986864231)) (node (node (lf 7969822186296669536392) (lf 3326231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 6376054807) (lf 8389501029))) (node (node (node (lf 22541129293829) (lf 13798732086115580952630) (lf 22541129293829) (lf 22541129293829)) (node (lf 55528088969221) (lf 3211591) (lf 55528088969221) (lf 55528088969221)) (lf 9371810785588751548590) (lf 53332555817037)) (node (node (lf 1171471) (lf 1711436586065756268) (lf 1171471) (lf 1171471)) (node (lf 892965) (lf 3285391) (lf 892965) (lf 892965)) (lf 1477229061188665412) (lf 1144037465621479582)) (node (node (lf 30238650343447) (lf 9482770506747171700928) (lf 30238650343447) (lf 30238650343447)) (lf 4228325431) (lf 132506252353741) (lf 16175128745)) (node (node (lf 87421711769739) (lf 3359007) (lf 87421711769739) (lf 87421711769739)) (lf 4228341787) (lf 1777753) (lf 8523735143)))) (node (node (node (node (lf 1409359877) (lf 202317723713644) (lf 1409359877) (lf 1409359877)) (node (lf 121506572230805) (lf 3309867) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138589) (lf 123709622509769)) (node (node (lf 92918464454789) (lf 13872496543863466033208) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875314855) (lf 3490127) (lf 127005875314855) (lf 127005875314855)) (lf 141300197695665) (lf 121510733389981)) (node (node (lf 87420906365063) (lf 69826975227999) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 3375481) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 5167996939) (lf 1013431976714764496)) (node (node (lf 963870386017198214) (lf 3547567) (lf 963870386017198214) (lf 963870386017198214)) (lf 16577388695) (lf 5973385285) (lf 8255283307))) (node (node (node (lf 1105927) (lf 66528306045013) (lf 1105927) (lf 1105927)) (node (lf 52231030431759) (lf 3277107) (lf 52231030431759) (lf 52231030431759)) (lf 35738356146207) (lf 9150593986187843240136)) (node (node (lf 2885804043) (lf 69827377979483) (lf 2885804043) (lf 2885804043)) (node (lf 11342766245) (lf 3391835) (lf 11342766245) (lf 11342766245)) (lf 11953868503918762827780) (lf 9298167940976408625308)) (node (node (lf 114358941237384) (lf 140204310257855) (lf 114358941237384) (lf 114358941237384)) (node (lf 450613) (lf 3391869) (lf 450613) (lf 450613)) (lf 6241755205) (lf 7315693605)) (node (node (lf 10330573028832560988168) (lf 3522833) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524816023593) (lf 16443416773) (lf 62129722712141))) (node (node (node (lf 11208351879) (lf 1135041811574325428) (lf 11208351879) (lf 11208351879)) (node (lf 122608365592719) (lf 3375425) (lf 122608365592719) (lf 122608365592719)) (lf 106115691372703) (lf 14967087323)) (node (node (lf 5167620107) (lf 139105067032763) (lf 5167620107) (lf 5167620107)) (node (lf 7181000715) (lf 3309923) (lf 7181000715) (lf 7181000715)) (lf 56630687899719) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 141304358772929) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685090997) (lf 1294366) (lf 12685090997) (lf 12685090997)) (lf 6375923727) (lf 7986798631)) (node (node (lf 17044376608779) (lf 3490073) (lf 17044376608779) (lf 17044376608779)) (lf 136901614280873) (lf 103367511432038939215052822) (lf 69826572574827))) (node (node (node (lf 40134925950981) (lf 136905775440055) (lf 40134925950981) (lf 40134925950981)) (node (lf 125355601207428) (lf 3375433) (lf 125355601207428) (lf 125355601207428)) (lf 9371806279240076607646) (lf 68725718605853)) (node (node (lf 17043571204103) (lf 139105067245789) (lf 17043571204103) (lf 17043571204103)) (node (lf 25841409253391) (lf 3457393) (lf 25841409253391) (lf 25841409253391)) (lf 1477229061188665352) (lf 1585320401457348696)) (node (node (lf 47830836371463) (lf 3162371) (lf 47830836371463) (lf 47830836371463)) (lf 4228309031) (lf 123709085524113) (lf 16712081637)) (node (node (lf 120407060603019) (lf 3522847) (lf 120407060603019) (lf 120407060603019)) (lf 8254873627) (lf 66526426882121) (lf 140203907735787)))) (node (node (node (node (lf 303109) (lf 16175194321) (lf 303109) (lf 303109)) (node (lf 120956816408724) (lf 3457325) (lf 120956816408724) (lf 120956816408724)) (lf 864795044787683484) (lf 119311441666201)) (node (node (lf 110512261111941) (lf 136905775554777) (lf 110512261111941) (lf 110512261111941)) (node (lf 1035927981128999046) (lf 3227987) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1153027620231151792) (lf 123709890928797)) (node (node (lf 96217938911367) (lf 14093884496544902529118) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783057) (lf 3473785) (lf 106114751783057) (lf 106114751783057)) (lf 7181262859) (lf 1153045214430691536)) (node (node (lf 31337759301653) (lf 3178761) (lf 31337759301653) (lf 31337759301653)) (lf 35737953558553) (lf 7852499029) (lf 8255266891))) (node (node (node (lf 4764803079) (lf 68727329169461) (lf 4764803079) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 3522869) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 69823216705583) (lf 1794139)) (node (node (lf 5033517067) (lf 68727731871803) (lf 5033517067) (lf 5033517067)) (node (lf 11342766217) (lf 3318163) (lf 11342766217) (lf 11342766217)) (lf 125907840344261) (lf 53332690034719)) (node (node (lf 1220629) (lf 9445881521099197104318) (lf 1220629) (lf 1220629)) (node (lf 1499317) (lf 3506557) (lf 1499317) (lf 1499317)) (lf 121510062301387) (lf 13134604257418382180388)) (node (node (lf 119307280507029) (lf 3277077) (lf 119307280507029) (lf 119307280507029)) (lf 94300641436780481776877592) (lf 1761367) (lf 7315742797))) (node (node (node (lf 1122313) (lf 69827109511223) (lf 1122313) (lf 1122313)) (node (lf 999903581552459918) (lf 3506497) (lf 999903581552459918) (lf 999903581552459918)) (lf 140200686117023) (lf 14967070923)) (node (node (lf 5167521797) (lf 1144052860663316666) (lf 5167521797) (lf 5167521797)) (node (lf 102816082649227) (lf 3457381) (lf 102816082649227) (lf 102816082649227)) (lf 5839052807) (lf 123710025195679)) (node (node (lf 117110136316053) (lf 141304224686305) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058213) (lf 1638472) (lf 12685058213) (lf 12685058213)) (lf 1504253957554880526) (lf 2023655)) (node (node (lf 32437673615371) (lf 3244315) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184537) (lf 14564384919) (lf 7584211047))) (node (node (node (lf 40134926082057) (lf 140204310192311) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841275035655) (lf 3539273) (lf 25841275035655) (lf 25841275035655)) (lf 175926223028280) (lf 68725987057741)) (node (node (lf 2080514063) (lf 139104664395965) (lf 2080514063) (lf 2080514063)) (node (lf 61026049777679) (lf 3178869) (lf 61026049777679) (lf 61026049777679)) (lf 14027399365) (lf 193520556818520)) (node (node (lf 10256777044239291973655) (lf 3227907) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 7986405415) (lf 1080978823225868432) (lf 16711983273)) (node (node (lf 120409073901723) (lf 3162407) (lf 120409073901723) (lf 120409073901723)) (lf 12685107355) (lf 66526963769429) (lf 140203907735727))))) (node (node (node (node (node (lf 141837671120900) (lf 1144046262788374702) (lf 141837671120900) (lf 141837671120900)) (node (lf 1286173) (lf 3375401) (lf 1286173) (lf 1286173)) (lf 12550758555) (lf 66526963769417)) (node (node (lf 84122371432583) (lf 2039929) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628003266567) (lf 3342667) (lf 56628003266567) (lf 56628003266567)) (lf 141300197744829) (lf 68725718491165)) (node (node (lf 25840603750407) (lf 1139548161054572732) (lf 25840603750407) (lf 25840603750407)) (node (lf 11142328850567594819598) (lf 3162487) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14564335817) (lf 141302345490649)) (node (node (lf 118208171548823) (lf 3318163) (lf 118208171548823) (lf 118208171548823)) (lf 12416639127) (lf 185823505596500) (lf 16711753897))) (node (node (node (lf 10000343173) (lf 17248952497) (lf 10000343173) (lf 10000343173)) (node (lf 17044242358287) (lf 3440943) (lf 17044242358287) (lf 17044242358287)) (lf 1564735) (lf 136903762026697)) (node (node (lf 7379454313395251101828) (lf 16712114361) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174537) (lf 3359063) (lf 31338833174537) (lf 31338833174537)) (lf 55530505183301) (lf 121510330736797)) (node (node (lf 1140973577) (lf 141304358953151) (lf 1140973577) (lf 1140973577)) (node (lf 132503030800529) (lf 3195259) (lf 132503030800529) (lf 132503030800529)) (lf 129206375243915) (lf 1892581)) (node (node (lf 31337759285257) (lf 3211535) (lf 31337759285257) (lf 31337759285257)) (lf 35737953542185) (lf 102762974726248130400518164) (lf 16040943819))) (node (node (node (lf 4764917767) (lf 139104933028053) (lf 4764917767) (lf 4764917767)) (node (lf 122606218076311) (lf 3309881) (lf 122606218076311) (lf 122606218076311)) (lf 69823216607263) (lf 6376087627)) (node (node (lf 13624369291) (lf 13946297033705294348346) (lf 13624369291) (lf 13624369291)) (node (lf 11879653513) (lf 3490145) (lf 11879653513) (lf 11879653513)) (lf 1026937276964864197) (lf 6510338079)) (node (node (lf 46732801155093) (lf 141304359002337) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639461) (lf 3441023) (lf 3825639461) (lf 3825639461)) (lf 120960038027460) (lf 16443547813)) (node (node (lf 828746454143238280) (lf 3227927) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107875993) (lf 52232775720983) (lf 8389533805))) (node (node (node (lf 40133852209159) (lf 69826975031351) (lf 40133852209159) (lf 40133852209159)) (node (lf 2751766533) (lf 3260741) (lf 2751766533) (lf 2751766533)) (lf 140200551833775) (lf 16846119067)) (node (node (lf 630789) (lf 68727732019293) (lf 630789) (lf 630789)) (node (lf 352293) (lf 3391851) (lf 352293) (lf 352293)) (lf 48933166964805) (lf 140202699579551)) (node (node (lf 954862087519248516) (lf 141303956119745) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16443154581) (lf 2064508) (lf 16443154581) (lf 16443154581)) (lf 123709085556937) (lf 16577781927)) (node (node (lf 10404368998033204142090) (lf 3473693) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 9150449853405299277976) (lf 14430036119) (lf 8523735147)))) (node (node (node (node (lf 9262121092) (lf 202317723713644) (lf 9262121092) (lf 9262121092)) (node (lf 6241361941) (lf 3506473) (lf 6241361941) (lf 6241361941)) (lf 106115557187741) (lf 103971162662587912732344344)) (node (node (lf 110511187370119) (lf 1693419988264583256) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218610196615) (lf 3359055) (lf 96218610196615) (lf 96218610196615)) (lf 106115557171377) (lf 139103322218715)) (node (node (lf 81604190059559036492267526) (lf 69827243728959) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 3277175) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1663051) (lf 141302345474257)) (node (node (lf 118208171532423) (lf 3449251) (lf 118208171532423) (lf 118208171532423)) (lf 16577454263) (lf 14631485652) (lf 1117019166727536808))) (node (node (node (lf 13221666949) (lf 68727597867109) (lf 13221666949) (lf 13221666949)) (node (lf 52228882915343) (lf 3162419) (lf 52228882915343) (lf 52228882915343)) (lf 35738356211759) (lf 123709622395033)) (node (node (lf 221195) (lf 9445854497302812229816) (lf 221195) (lf 221195)) (node (lf 1333088032240467976) (lf 3293529) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 55530505150469) (lf 8265136760400524181660)) (node (node (lf 114910844559503) (lf 140204578824415) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080961229026295952) (lf 3309947) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 59928551710789) (lf 1876069)) (node (node (lf 10330573011789929414664) (lf 3440913) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524279119913) (lf 14832804037) (lf 15772246187))) (node (node (node (lf 10134560903) (lf 139104664330421) (lf 10134560903) (lf 10134560903)) (node (lf 105014031999119) (lf 3211583) (lf 105014031999119) (lf 105014031999119)) (lf 106115691405471) (lf 6107521051)) (node (node (lf 139275) (lf 140204713140411) (lf 139275) (lf 139275)) (node (lf 3959808043) (lf 3195235) (lf 3959808043) (lf 3959808043)) (lf 5839069255) (lf 69825364451359)) (node (node (lf 10182981059645284720644) (lf 141304358969537) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7852171301) (lf 1179664) (lf 7852171301) (lf 7852171301)) (lf 7449862219) (lf 7449927751)) (node (node (lf 972878684850667656) (lf 3408153) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288703129) (lf 7986667591) (lf 7315693645))) (node (node (node (lf 40133315338245) (lf 140204444672231) (lf 40133315338245) (lf 40133315338245)) (node (lf 10773348927599102173188) (lf 3260743) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 9371810785588751548574) (lf 68725987057755)) (node (node (lf 17043571204107) (lf 1711436586065756252) (lf 17043571204107) (lf 17043571204107)) (node (lf 164933992267812) (lf 3375473) (lf 164933992267812) (lf 164933992267812)) (lf 12101460469257547055112) (lf 1144037465621446814)) (node (node (lf 47830836387863) (lf 9482770506747171569856) (lf 47830836387863) (lf 47830836387863)) (lf 3825655847) (lf 123709085556881) (lf 16711999689)) (node (node (lf 102815008792731) (lf 3408159) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 53332287348809) (lf 69826438291503)))) (node (node (node (node (lf 2483101701) (lf 24696987758) (lf 2483101701) (lf 2483101701)) (node (lf 121508719730843) (lf 3326251) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472885) (lf 136904298930391)) (node (node (lf 110510650499205) (lf 1693419988264353848) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617059360903) (lf 3539279) (lf 100617059360903) (lf 100617059360903)) (lf 869299194305118384) (lf 139103053766813)) (node (node (lf 96216999387271) (lf 69826975227967) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783081) (lf 3408249) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060747) (lf 1153045214564942040)) (node (node (lf 963870386419851398) (lf 3358983) (lf 963870386419851398) (lf 963870386419851398)) (lf 9076653869361651826838) (lf 7852466261) (lf 7315742763))) (node (node (node (lf 1006706695) (lf 66528306044981) (lf 1006706695) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 3309875) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 69823350956079) (lf 8265118743802991411352)) (node (node (lf 5033287691) (lf 69827377979451) (lf 5033287691) (lf 5033287691)) (node (lf 97318121824393) (lf 3244381) (lf 97318121824393) (lf 97318121824393)) (lf 11953940565910847266820) (lf 1826911)) (node (node (lf 936845489248256136) (lf 9445881521099734106334) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 483381) (lf 3416479) (lf 483381) (lf 483381)) (lf 7315497029) (lf 7852564549)) (node (node (lf 10330573028832560971784) (lf 3178773) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 66524816023577) (lf 14295802005) (lf 7584194667))) (node (node (node (lf 11208417415) (lf 2023543) (lf 11208417415) (lf 11208417415)) (node (lf 855771350710796430) (lf 3408193) (lf 855771350710796430) (lf 855771350710796430)) (lf 140200686117047) (lf 14832853195)) (node (node (lf 630795) (lf 140204578791643) (lf 630795) (lf 630795)) (node (lf 32438747488267) (lf 3342691) (lf 32438747488267) (lf 32438747488267)) (lf 47833655336967) (lf 8523603999)) (node (node (lf 117108525703317) (lf 141304224751857) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622757) (lf 1376296) (lf 12416622757) (lf 12416622757)) (lf 7449665551) (lf 6912794663)) (node (node (lf 32437673631771) (lf 3522841) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 14967054551) (lf 7584211051))) (node (node (node (lf 22541666230281) (lf 136905775308983) (lf 22541666230281) (lf 22541666230281)) (node (lf 125356406513796) (lf 3424585) (lf 125356406513796) (lf 125356406513796)) (lf 1581121) (lf 53332555767885)) (node (node (lf 25839664226311) (lf 139105067245757) (lf 25839664226311) (lf 25839664226311)) (node (lf 34637770743823) (lf 3482023) (lf 34637770743823) (lf 34637770743823)) (lf 1477229061188648968) (lf 1585320401457348696)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 4228309015) (lf 132505178546321) (lf 16175112393)) (node (node (lf 120409073885339) (lf 3260709) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751532957843482) (lf 48934106505241) (lf 132507192090799)))) (node (node (node (node (lf 565253) (lf 16175194289) (lf 565253) (lf 565253)) (node (lf 990895282651873428) (lf 3506477) (lf 990895282651873428) (lf 990895282651873428)) (lf 1135012671898730676) (lf 136903762043033)) (node (node (lf 92919001391241) (lf 136905775554745) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981531652230) (lf 3277139) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1153027620231119024) (lf 139103322218701)) (node (node (lf 711647915559436422) (lf 14093884496544902398014) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132504104607919) (lf 3506553) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607051) (lf 843877)) (node (node (lf 48929945346069) (lf 3211529) (lf 48929945346069) (lf 48929945346069)) (lf 66524816023607) (lf 6241820693) (lf 8255266859))) (node (node (node (lf 1543626759) (lf 13724936103172250435636) (lf 1543626759) (lf 1543626759)) (node (lf 10551960982613777367054) (lf 3424567) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 69823216705567) (lf 6376104027)) (node (node (lf 10403045515) (lf 69827243630683) (lf 10403045515) (lf 10403045515)) (node (lf 97318121808009) (lf 3375457) (lf 97318121808009) (lf 97318121808009)) (lf 112713432342661) (lf 6510338135)) (node (node (lf 15944596496389) (lf 9445881518900173848766) (lf 15944596496389) (lf 15944596496389)) (node (lf 1532085) (lf 3539325) (lf 1532085) (lf 1532085)) (lf 121509793849541) (lf 2007269)) (node (node (lf 101715094462601) (lf 3293461) (lf 101715094462601) (lf 101715094462601)) (lf 94300641405253634983526424) (lf 6376071255) (lf 68727060930661))) (node (node (node (lf 13745036271623) (lf 66528440279127) (lf 13745036271623) (lf 13745036271623)) (node (lf 999903581552427150) (lf 3522881) (lf 999903581552427150) (lf 999903581552427150)) (lf 105015911243935) (lf 16846151899)) (node (node (lf 237585) (lf 1135045110511911098) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 3359079) (lf 129205167055019) (lf 129205167055019)) (lf 6912794631) (lf 140202833862871)) (node (node (lf 99516339626117) (lf 141304224686273) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058197) (lf 1671244) (lf 12685058197) (lf 12685058197)) (lf 1504262753647902734) (lf 1892551)) (node (node (lf 50029859659787) (lf 3277083) (lf 50029859659787) (lf 50029859659787)) (lf 136901614182553) (lf 14967038151) (lf 62129856897071))) (node (node (node (lf 79790579942186610048679940) (lf 1144050661371723990) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 3195211) (lf 56628003282983) (lf 56628003282983)) (lf 21475369022) (lf 53332555702301)) (node (node (lf 3154255887) (lf 1153060609606975708) (lf 3154255887) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 3195253) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 114912455598217) (lf 193520556802136)) (node (node (lf 10256777044238889312262) (lf 3252619) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 7986405399) (lf 1080987069898621072) (lf 15369576617)) (node (node (lf 981871590655615114) (lf 3211559) (lf 981871590655615114) (lf 981871590655615114)) (lf 16845873339) (lf 53332287332377) (lf 140203773485231))))) (node (node (node (node (node (lf 1106053) (lf 1144046262788341934) (lf 1106053) (lf 1106053)) (node (lf 1946378261) (lf 3408169) (lf 1946378261) (lf 1946378261)) (lf 16845856939) (lf 53332287234073)) (node (node (lf 92918464454791) (lf 66528440393785) (lf 92918464454791) (lf 92918464454791)) (node (lf 10847144912192706764806) (lf 3391821) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115691389105) (lf 105180088500219139439820828)) (node (node (lf 2080497671) (lf 1153060609204125884) (lf 2080497671) (lf 2080497671)) (node (lf 131403519221903) (lf 3211639) (lf 131403519221903) (lf 131403519221903)) (lf 14027399305) (lf 141302345490641)) (node (node (lf 100615582834823) (lf 3326211) (lf 100615582834823) (lf 100615582834823)) (lf 16577405111) (lf 1761493) (lf 1117024664420122824))) (node (node (node (lf 11074084997) (lf 16174948529) (lf 11074084997) (lf 11074084997)) (node (lf 34636696870935) (lf 3457327) (lf 34636696870935) (lf 34636696870935)) (lf 35738356244527) (lf 119311307448473)) (node (node (lf 7379454317793297612932) (lf 136905641107641) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 3424599) (lf 31338833158153) (lf 31338833158153)) (lf 42336097181701) (lf 139103053717661)) (node (node (lf 149534722342920) (lf 141304358887647) (lf 149534722342920) (lf 149534722342920)) (node (lf 132504104607889) (lf 3219847) (lf 132504104607889) (lf 132504104607889)) (lf 128657491845258) (lf 1925349)) (node (node (lf 48929945329673) (lf 3244303) (lf 48929945329673) (lf 48929945329673)) (lf 35737953542169) (lf 14832836821) (lf 16040943787))) (node (node (node (lf 4765048839) (lf 139104933028021) (lf 4765048839) (lf 4765048839)) (node (lf 105014032031887) (lf 3359035) (lf 105014032031887) (lf 105014032031887)) (lf 96114251527134608856891422) (lf 8255168603)) (node (node (lf 13624500363) (lf 13946306040904549089338) (lf 13624500363) (lf 13624500363)) (node (lf 12416524425) (lf 3514795) (lf 12416524425) (lf 12416524425)) (lf 1026937276696404100) (lf 69825498701855)) (node (node (lf 46732801122309) (lf 141304359002305) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825639445) (lf 3473791) (lf 3825639445) (lf 3825639445)) (lf 120960239378628) (lf 15369543845)) (node (node (lf 972861642219094152) (lf 3277079) (lf 972861642219094152) (lf 972861642219094152)) (lf 136901614297257) (lf 6376054855) (lf 7584194637))) (node (node (node (lf 40134925950983) (lf 13798732086666477748278) (lf 40134925950983) (lf 40134925950983)) (node (lf 6778331173) (lf 3293509) (lf 6778331173) (lf 6778331173)) (lf 140200551833759) (lf 9224371956933029609626)) (node (node (lf 630813) (lf 68727329366109) (lf 630813) (lf 630813)) (node (lf 7315218469) (lf 3457387) (lf 7315218469) (lf 7315218469)) (lf 40136939708425) (lf 1144037465621479638)) (node (node (lf 1237015) (lf 141303419248833) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 2080894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 132505178579145) (lf 16712081639)) (node (node (lf 10404369013426366930954) (lf 3490077) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1531963) (lf 16577650839) (lf 69826438324271)))) (node (node (node (node (lf 1089541) (lf 202317723713644) (lf 1089541) (lf 1089541)) (node (lf 1279072873654468628) (lf 3522857) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 139101174472891) (lf 103972048137830297584173080)) (node (node (lf 110512261111943) (lf 1693419988264583224) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005338443943) (lf 3408207) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 123709890977949)) (node (node (lf 87420906365067) (lf 69827243663423) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 3309943) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6107537483) (lf 141302345441489)) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (lf 12282290327) (lf 1744981) (lf 1925227))) (node (node (node (lf 13221798021) (lf 68727597867093) (lf 13221798021) (lf 13221798021)) (node (lf 52231030431771) (lf 3195187) (lf 52231030431771) (lf 52231030431771)) (lf 35738356211743) (lf 136904298930329)) (node (node (lf 352267) (lf 2056315) (lf 352267) (lf 352267)) (node (lf 1333096278779019272) (lf 3342681) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 55531042021381) (lf 9298167940976811344028)) (node (node (lf 114910844559497) (lf 140204578693311) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564880016) (lf 3342715) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 5167996997) (lf 7852630117)) (node (node (lf 10330573028832560988180) (lf 3457297) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524279119897) (lf 16443482325) (lf 1126030764498567338))) (node (node (node (lf 11208302727) (lf 1135043461982748884) (lf 11208302727) (lf 11208302727)) (node (lf 122606218043535) (lf 3309887) (lf 122606218043535) (lf 122606218043535)) (lf 140200686117051) (lf 8255135771)) (node (node (lf 5167521803) (lf 139105067163867) (lf 5167521803) (lf 5167521803)) (node (lf 3154468875) (lf 3228003) (lf 3154468875) (lf 3154468875)) (lf 6912811079) (lf 8523604055)) (node (node (lf 10182981059645553156100) (lf 141304358904033) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 7852171285) (lf 1245208) (lf 7852171285) (lf 7852171285)) (lf 6375956495) (lf 7449927719)) (node (node (lf 972878684850651272) (lf 3424537) (lf 972878684850651272) (lf 972878684850651272)) (lf 136902151184565) (lf 5839052823) (lf 8389501005))) (node (node (node (lf 22541666164741) (lf 140204444672215) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517145063557) (lf 3293511) (lf 99517145063557) (lf 99517145063557)) (lf 9371810785588751483038) (lf 53332555816989)) (node (node (lf 25839664226315) (lf 1711436586065690716) (lf 25839664226315) (lf 25839664226315)) (node (lf 1433647) (lf 3408241) (lf 1433647) (lf 1433647)) (lf 1477220814650114056) (lf 1144036915530088606)) (node (node (lf 47830433718279) (lf 9482770506746634698944) (lf 47830433718279) (lf 47830433718279)) (lf 3825655831) (lf 132505178579089) (lf 16711999657)) (node (node (lf 120407194837147) (lf 3473695) (lf 120407194837147) (lf 120407194837147)) (lf 3959775259) (lf 66526963769431) (lf 7449927727)))) (node (node (node (node (lf 4630585349) (lf 24696987756) (lf 4630585349) (lf 4630585349)) (node (lf 121508719730837) (lf 3375405) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472861) (lf 123709622509721)) (node (node (lf 92919001325701) (lf 1693419988130136120) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875364007) (lf 3162451) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 123709890928845)) (node (node (lf 96217938927759) (lf 69826975096895) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524493969) (lf 3424633) (lf 97318524493969) (lf 97318524493969)) (lf 7181393995) (lf 1153045214564942032)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 5973385237) (lf 8255299691))) (node (node (node (lf 1543577607) (lf 68727329300565) (lf 1543577607) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 3326259) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 69823350956063) (lf 9150593986187843240088)) (node (node (lf 2885902347) (lf 68727732002907) (lf 2885902347) (lf 2885902347)) (node (lf 11879653543) (lf 3342685) (lf 11879653543) (lf 11879653543)) (lf 11953940565911115702276) (lf 6510338139)) (node (node (lf 114361021636750) (lf 9445881521099734106302) (lf 114361021636750) (lf 114361021636750)) (node (lf 483383) (lf 3441021) (lf 483383) (lf 483383)) (lf 7315628109) (lf 7852564517)) (node (node (lf 84122774184073) (lf 3195157) (lf 84122774184073) (lf 84122774184073)) (lf 66524279021593) (lf 16443416725) (lf 68726792478797))) (node (node (node (lf 13355901063) (lf 69827109511271) (lf 13355901063) (lf 13355901063)) (node (lf 999886538786652302) (lf 3440961) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115691307167) (lf 16846135515)) (node (node (lf 1946296325) (lf 140204578791611) (lf 1946296325) (lf 1946296325)) (node (lf 58827831894059) (lf 3391845) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359175) (lf 105785658228184424664186910)) (node (node (lf 99516071190661) (lf 141304224751841) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622741) (lf 1425454) (lf 12416622741) (lf 12416622741)) (lf 7449862159) (lf 13208400242012120989734)) (node (node (lf 50029859676187) (lf 3162395) (lf 50029859676187) (lf 50029859676187)) (lf 106115288604825) (lf 14564384967) (lf 62129856929839))) (node (node (node (lf 40133852274697) (lf 140204310323415) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 3457353) (lf 1368103) (lf 1368103)) (lf 175926223028280) (lf 68725987057749)) (node (node (lf 1140973575) (lf 139105067049149) (lf 1140973575) (lf 1140973575)) (node (lf 61027123585067) (lf 3506545) (lf 61027123585067) (lf 61027123585067)) (lf 13490512069) (lf 1585320401457348696)) (node (node (lf 47832446984199) (lf 3195139) (lf 47832446984199) (lf 47832446984199)) (lf 7986470967) (lf 132506252353681) (lf 16175112361)) (node (node (lf 102815008776331) (lf 3309861) (lf 102815008776331) (lf 102815008776331)) (lf 12819341499) (lf 66526426882073) (lf 140203907735783)))) (node (node (node (node (lf 2483200005) (lf 141303419363537) (lf 2483200005) (lf 2483200005)) (node (lf 120958896808090) (lf 3522861) (lf 120958896808090) (lf 120958896808090)) (lf 1135012671898730652) (lf 123709622493385)) (node (node (lf 110511187435657) (lf 16712130777) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 3293523) (lf 1384489) (lf 1384489)) (lf 1153027620096901296) (lf 123709890863261)) (node (node (lf 783705509597364358) (lf 14093884496544365527102) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849681) (lf 3539321) (lf 132503030849681) (lf 132503030849681)) (lf 12175328519691929477130) (lf 876645)) (node (node (lf 31337759301641) (lf 3260681) (lf 31337759301641) (lf 31337759301641)) (lf 31339772715033) (lf 7852433477) (lf 7181262891))) (node (node (node (lf 2617368583) (lf 13724918087123332661300) (lf 2617368583) (lf 2617368583)) (node (lf 86441664369572064459407374) (lf 3522871) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 34638307647519) (lf 6241869899)) (node (node (lf 11476787339) (lf 69827243499579) (lf 11476787339) (lf 11476787339)) (node (lf 11879653541) (lf 3408225) (lf 11879653541) (lf 11879653541)) (lf 125908377247941) (lf 69825498701911)) (node (node (lf 29139004497941) (lf 9408965512754617893054) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532087) (lf 3359103) (lf 1532087) (lf 1532087)) (lf 990906280989769924) (lf 1876165)) (node (node (lf 119307280507017) (lf 3326229) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 5973401671) (lf 62129722662989))) (node (node (node (lf 22541129293831) (lf 66528440148023) (lf 22541129293831) (lf 22541129293831)) (node (lf 8191210140077751713934) (lf 3547567) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200551866543) (lf 14967070875)) (node (node (lf 5167620113) (lf 1144052309766652090) (lf 5167620113) (lf 5167620113)) (node (lf 129204361715851) (lf 3424615) (lf 129204361715851) (lf 129204361715851)) (lf 12027736550504451858438) (lf 123710025162911)) (node (node (lf 117108525670533) (lf 141304224555201) (lf 117108525670533) (lf 117108525670533)) (node (lf 16443220149) (lf 1835104) (lf 16443220149) (lf 16443220149)) (lf 1504262754990112782) (lf 1892519)) (node (node (lf 50031738740763) (lf 3293467) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433594024) (lf 16577716439) (lf 8523751535))) (node (node (node (lf 79791760533807327459983364) (lf 1144050661371723958) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 3244363) (lf 56628540153895) (lf 56628540153895)) (lf 175926223028280) (lf 68725987057693)) (node (node (lf 25840603750411) (lf 1153060609606975676) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594852390) (lf 3277173) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14564270277) (lf 123710025212113)) (node (node (lf 10256777044239291965446) (lf 3260675) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 93696104730989123407757334) (lf 712789) (lf 16712081609)) (node (node (lf 981886983952629915) (lf 3260711) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325099) (lf 66526426865737) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p697827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c48f4c8f8782062c63a4c8796a21a3c34d858d0b76105c5b2869f16ba1f3c209840d06820da4334813b07160e042288455090612145ab8b6718ea2d3c6418c87191b23bc48f8c8b966232265a08b3e990f1f443f08c8596c215dc4144c83916a193c0f389db12fa28c454d8339028a161263ecbe918ad31d630b81c898bb04ec5a881d1043619a410c841716ca104c206834116be31d429483c1190607240e285eb0b4e027c355858b18ba18cc5b3887118f9320e09d8b5103a2086c3348219082e2d94209840d06822d7c63a87cf07820e4c63e8b631902320c24e87cf18ba2d9c379895115862d844c78af3102d320e1938c6916c132062f58605039e31fe04f8b5a98fb14a45af8b650cd231f42f585a70d56194c32b8c5d16ce253449c4c7d96ca1f3c3348c5712c625345b08c7b96ce205c6128c7995de31de59a8b3298eb0f0409d838b08aa07245b385eb18b931ce4d089a312ea25f44eb89b90292052c19a8c718b02079a62ec7cf18b931be347869b0b1a063c36f825898db2afc4c58b3311de23c41f98831183f307c0f14c6b812a2d6a631c4530cd2074424e831b064e2d5c5b087c518d609641c98c6298d719a435a8c69902e319e3798c6595e62bd45614c638fc6204c577898b166623bc61288af18bf24e45b34c5b96be2d4409d81d10432104c206834108a6086c6308b510276074410c8413081a0d041e18453082e2d9410d866918be12741938b610f8a315c2d3858d0ca6195c49c8b67184a1b0c62d4b9f973e2cca630c39310e2096432986e698bf2d4409d81d10432105c5b2821b0cd2258c4a68b6116ce1b0c3e28c5d984a316e5998c5993162afc3794c57915a16bc39e885298ab114c0c183c104b20724629c6530b4e31462ea858c989f060c62780850226071c2ea8256989f060c62585d504b2095c1c0810f038a3136048800c9897060c0e481c70702024412a810f001931261cb83b318620712623c875079218744564a1b969a2d4c47084750276081c5a881d10432086c33480ad003203a429487cf132a25d44da814902960d0c1a3834f0696163c2cb841d11e21aac1fe83f716662ce4329898b131e096c52a8aef162a286c08b8b5705da11e421a82f716ce204c5b08b8f129224e449d886d188b1fcc621c7730e5526563e7852916a62d3c5af88e108ea19a40e889731382275c582800503c60794019833707ce0fbc1f983eb0b0618ec324864d02f6107447786ab06760d4c1af8b3116662ce42c385a70392073c4cb898b131e016c048809f013a265459f8a55157e2bbc50d8a89001a2d6c5aa810f0de614e41768479102e181427282a116c22d8c0248c3f12922d9c620c91d123e1d2c4344c3f806622b43b3877311060a6c39587f3187e09440848b57063e0c4261fc25b08d204245ab4c3d884a096261dc43516ad30e65998b3514a930de27a8b5a986b0e041a04c33872e0e640e78c31813a2d52617c8ed11de1cbc41f4c2d89a2156a615c7c3102d30a626884ec984f2d5c08b825a984b23bc47888b511660d3c611c5a31843079c60fc14f183b275c59189b49837109421b8b53022e097260cc8ad0eb21cf43954c17870e0e0449c4c158936127c2268453079e0d02609cc130e321c5c3468be898271b6c36f8be9181a1c6a603c87110de21b41a0858d180e1caa608c845108e210c2c683410ffe1b74437846512792fd622f8bf4981f2db429380c7062530064658c00981b1a64346858c98171b74604c86f1271300e4218c030ffe21bc49b4c0786ba1cfc2dc4c0588be233449c4c03908a210c2c687ff18031b6449d4bff883210441a04bfd82ce04ec0cc8bfb838a2d3a5fcc7fd119224da5fbcbe90e06232c49c4be98c2a2fa25fac46506812fce09e814117512fc60f9821a97df129c2518ba9800a2ea42c24bed90de17a25f5c7170e36175436c8be98c4216325f3c115022200325f2c0eb0daa08ea5f1c2d501fe0c0a5e0c7770eea2f025f0c78316a92f7e3ac85430a8e1e9439f872a97bb2f4c5aa4bdb864a1dac41487f317b31ddc3954bd78ef21db439547ff8ffa1ffc3954bd594aa12025e9c78116c52f465b18bcf8efe1e045e04bcd84da2f2e4168896979323c444b8bc796662cd458a4bc58062003222cc45916ad2a1e59a8a8693cf279c59dcac716752f0e3b5876917832d5403d8b5a977f20a45b04bbd96c21fec4144bbb8ed21caa5dcc6c50de92ede569872297170b341814b7f8cfe2e2c5bf8a9716462bea5dac78516b52ece345858c976300144c28982975f1b1c37d4bad8d8a1bea5d5cb8b000a2ea654e8ba795d625fa5d2c855174724d45b34ba1877e0f2c1a04b9b841e2e6c37e4b9f966a2afa5cec7f516ad2e6e55f89e3966a278a5ccc8290eee1dac39587f516ae1b14085823b172f1bec5cac9eb16822af25c9c7fb16cd0f4e1e983c706812e462908542971f225c5b14b8d8c26187c2c64b8b8cde19e42c24b898cfe1bda5c3c42716ad2e1633f86fc97071d2c1be85d10b0a2a6454e897913022c1c568886b0fa61c8a5c0c62b0c5e2d6c5a7807b03692dfe2cd884096fb18ac4ab871a96f710a435d81df047208ec01e817c96f30e4c0c2888096ef16dc1b2885096eb18144464b738d6e1af42c24b718c0a13aa5b7c5690976151a5b6c0c10a4d2dae3e3881696d3225c446837110d5) (q (ReplayFast.packedGroup 6 0x25345b386c318c733246124c6188a607441c283c304b22d8c35a860919ca1bdc1f98b3b958a2cec4774c3b8276074462a8b4f08a62d945af822916c61824631422998c2315a0a2cb4d0276081c5a881d10432086c3348b5f015a00645ac822906760cfc6738b650d4e1aa447c869511ee23ec5ae858d028a30ec2128437045e10cc5b38b5710f624dc3e887fb16c233be3e38ce99026319437c4c458fee3112668c8ad0baa1d9c3b9893518ff1fcc3954c3b82762d440e8821b0cd22d640a28cd10b7604ec5a7818b188e2d8c624847b14ae296c4c68991162e2b1461d814b136a25d454b85850d761bdc2f5860518fe071a61dc597160b168c44b414583a22d4c0c78145084a096412a86e5022e30ec5b34145827607445a98c4f169e16ec1b48b0513ae27644ed897512f225f44da8b0714622a6c6748339068e051423d858514b61924676c991158a1be2674c13b03a2313c5a7818f0b760cd41f9814f0bfa33a412c82550d6a1b9408b86f716ce2d5c55e87f1132e2cfc48f4ce988ce33a43618b66960b04ec0e88b53189e2d3c0c785bb03c6079419a83ef07e61604324814f136a25d45828ce904b2095437280eb022e2d9c5ab87f10df20c0c55e8ceb96822882674c36908ce118c5b38b5708fa294c52d899713222cfc562891d123e1bdc3f6860910d1339e09d820716a2074410c8cdd91c2107265bccb708f52f56049800c932b297437c8993159108a65ac813b040e2d440e88219043619a4056801917fe2d94114839706a610741f383f7132a2f542c3858b0d5614a407489a1134625d44be89d71372079c2c0864f029e12041a78cb794ba32544764bd58276081c5a881d104322ffc1a9841d07ce0e5c5b28b59043619a4056801917aa1f3c5ae86a50d2616325eaca1b085e2f544c58b3311de23c4327834f03ce32ae19c89db161628c250dc47b19ae29544c58b3311de32dc47849958276081c5a881d104322ffc5b28b4d043602b400c8cb901d2286c2948197132a328e2c3858b0d5508a65af8b590276081c5a881d104322ffc5b2821b0cd202b400c8ca30452161c2c586ab0a5203a44d0897513ae28b465c8cab07d610bc11781e70672193c1a788ed19932ccc4c58abf0df102565ad809517cd32ae0568019040e14a407489a112ea25cc0028c7319722d4409d81d1043619a46648b6302d2081c5a8813b03a208645ff8b65043619a4056801919ba1f146554cdd96a22ffc5b28cd719b932e64d1897d137226844ba89d703c6079419a8581029d08a61038b510276074410c8b5f17fe2d945a6821b0cd202b400c8cb9032e265411483eb044e10bc1178ce70b1a18ec34981e716ba276c3e7897d14622a6c19c834f028a23c42c28b330be23162673c66916a2163c3528b5d0f9e33945e78b6299cb182437b8abf13162ccc47788f11843193c4188c20979f2f3c5b08ce38df23386632881699bf2bd45794bcf979e1dfc3c08b5b16aa181c1d886f70366336e6528ac0845304ec5a881d1043619a410c8b5f032e2654114858d0d2633445ae422982762d440e8821b0cd208645ff8b650d4a2d743e78cd719b608a466eccd3195732ac5b04cdb99922d8a4cacb5117fe2d9433481d116a630e4329858d0b1e1a945ae89950f9e0fac0f189d712ea26d40a78347069e33664788b3313162f5261cc25904b6044c0c949958cd22d44352899516ba0d1c1a787cf187132e65af813b040e2d440e8821917fe2d9410d8669015a00645a78c7301d2286c3e7822319aa17ac2d3858d0c7632e41f5822f03ce1bdc4eb8abf12ea262c4da8b3302920d3c4784cb99972335e1a3834f187311ec61c88f099ab07240e7804d032925264a48b6299a71f1423e8a5513162ccc47788f107e632de3278c22994704ec1038b5103a208641fb8341068610945ac8bff16ca086c33480ad0032328c2c3858b0d5614a407489a1134625d44be89d71372053c2c085a303ce0fcc650cca111d9328e09d820716a2074410c83f706820d0c2128b5f16b22ffc5b2821b0cd202b400c8ca3196e163431d869316ba1f3c65c8cd18452332465a8b62999f17ac666c6f719972b144c88a5b08f933261da8609198f11ec662ca5b1987264456286fc845308a40cd819d198311ec65fc6f7197b296c65dcac7158932e60a489b512ea275c0f383f3194223ba65bc2230276081c5a881d104320fdc1a08343084a2ffc5b2821b0cd202b400c858f0b4e1a940a78b5d136a1f3c4ba897313ae0014019819503922d3c0b48cb516c60ed423d8a5513162ccc47783f30c9e079a65accab16c232ce5b58cb188fa32be5798cad95ea2962655cbcf0f021dfc5aa8b5b0762181c23e8ca98366329e52b8ca59632273a651c13b040e2d440e8821907ee0d041a1842517fe2d945a6821b0cd202b400c89950b1a18ec34981e516ba275c3e78975136a053c2d188f119432ccc4c58c9f94aa11f24cacb5f0cd22d4409d858f0d4a053c5ae89b50f9e25d44eb899503c607941f9864911de2ccc4c58a55157e11ec0d486f6990b1f443ef8c84993b1b7464dc939127a1e8c46e4c9997d2324a64bcaf9055e283e4c98a0e992b264c59e4c9390ea315a648c13b16a2074410c8413081a0d0410d868f0d3616346478b4f0b76105c5b2869f16ba1f3c1b4866912a6259c5b38b61190630945988997167e) (ReplayFast.packedGroup 6 0x308c5b186090dfa2afc5608ac3131626344c78b33139e26bc112805d000a25cc4bd897f12ea25f44c089b513b62a7467c85810b4634940f34225824e03cc1128005036625cc4bf834712ea26044da8a3319e534961f988ec984719a45b28b510d4a1a4c2c68cfd0786308c64985eb0c321bf45ad8ac300ee348e4c789af1a4303ec0934cfd8b7604ec5a783c1031607140e4805b0bb2347c5608ac3131a263c50489af169e0f0409380f301f200145ab897308a225d41ca89b504ee0a2c0a48b5506960ab2676c20716a204ec0e8821b043203845ae86a50d2616342dd840d08260d041b48d0b16ca19a4056801908a631540c78b4f04b2095435a86e501d62d9c64186f9157e2b0c4c5898f166626bc476834f0b46049c0a7805d198b26ec4f8cba7000918de52d823d045b26444f8422b96be04ec1038b5103a2086c0a28b590c6e33f4334822d0dfa2b144c88a5b090211f40d2822b198908b60d481a70902331452d822d19d933f631b8b5f16b2081c5a8813b03a2086c33480ad003233f45ae86a50d26163460b85bb14b626445628d1e97771dd45dd4171885e05c411e4d1f8dfa1be42cb86bb02962f662c287f9936a2c8c54b47f58ff21fd45ec4d1d838e0e140e74c17982e120423e858103be0d1c1b5814b067226d468dcb23145934663fc87f50e55305e240847d068e0fac60b4d1781462d5268ac78116a9331609389af131e2964561847d045e1be231bcb5f16b2081c5a8813b03a2086c0a28d0b0cd218dc6628d0916c52ae65938ab8998b2d7c5ac820716a204ec0e8821b028a342c5b28637003202b433488851a2a33140f14cab8efe2d6a0f1c48108fa0e6c1d383eb1956078a68ac5fd0352120452a898b1666345419a834f03c623b44ed864f12fa2a6c6894d15829e26d44de8975130a275c58081e307e630ba689c5f10bfa1612688cc6d08f9343e2408d0d995e205a685c6a903c934261da86091a09341e0b381b29a0b1bf4681cac51322296c2404c6392121b9a31bc20716a62d640a2813b16a2074410c821b0cd22d7c5a786371a060e5c1a980e116ba1a4c2c6841d090206146314d03828a18dc5a7820716a604ec5a881d1043633f45ae86930b1a06140e481c50baa016c12c8257084a03ac680c47d19ff31b40934cfd81c2051231bc13b040e2d440e88637043533ee355847a99f316140a78cf78c9e0d3c4764cf58bce177c12c4cf38672053c1f98cf18b4623b2673c6fd19cb049c65ccac3195b2bd44d74c73824e1204636ccad135d318e52d83f7132209645628c618d6a1be2610cccb0df9307623e86ab9326297231bc6a503cb03845ae4145840e2d4409d81d104320514206841306820da420b8b65169a086c3348b5f015a00640f28c210c6e162c2dd86ab0a5203a44d08c7312ea25cc5168acb000a30746308b630c121bf455e8abf132e262c59f8b3318da1f143dc87cb16c21c8c4a88b670d8e320c42b88ed123a20c41f5833898c304ec5a881d10432105c5b2821b0cd2308e4b1894d16c22d9c3e28c62983b05a41a0866918462d8c3048c1d18c212741cb83bf16aa018c0d989cf131a2b045dc4c6186360c845ab8b55076e3176031827b036630ee15789d114172bd45054c23806619a443a83c318ae17ac2ed8c1d093a0e5418d83210ebe0a6260ec42508a211545ab8b67020a1b1c11e8b950ded18de6108b510276074410c841716ca086c3348b5f0b1a18ec3498b5d0f9e18dc2478ce516c6307430486fd157e262c59988ef11e20fcc4188c22983b33945b1813b169e320437e8abf13162ccc47788f107e620c460bc1e7183a052231bc13b16a2074410c841716ca086c610858d0d262d743e786570ca6103420983410cd22d7c61d8b4f18ba32e45b186370c12318437e8c17157e2d9c4c58b33184932e662e8b650cd20f0c24e832716c232e42f586fd157e2b0c4c5898f16662bcc612881316ce1f4449d4cb998ba0f0c6304c5d96ca19a41c08455071a2d9c3638c251666262c55f86f70bd6182462dcc5716c530ee5a8813b03a2086c2c6869316ba195c3298219081a104c1a08b5f078231743638b6708aa24e41c988710392071404f863298432d4409d81d10432105c5b28413081a086c3348b5f0b1e169c3528b5d0f9e30ec62d8cb919ca2d8c30486fd157e262c59988ef11e20fcc6104ce5929a2d9c631c6c718c532e61a08b650cd231841e18b630c121bf455f898b166623bc61288af07e62d9c67286b5182d3186334849d064e2d846308b630c1231ee67086fc98c32d943348c5710e231ea62dcb510276074410d86a516ba163c5af8b4f029631744da86bb0d8231664ba8a970b0930ee5a8841716ca1a945ae87cf0b4e103420983410cd204ec1c5838108aa12141c681c916ce315c5a786c7184a2d8c599860918b1079609d820716a2074410c8145082e2d3410d80ad003232e40748529194604ec5a881d10432105c5b287cf0a52086c206841306822d4c62a8b4f08a60da43348b5f18c21aac31d865303ca09644ed838512fa28c462d8c3b19ce2d8c30486fd157e262c5998c6d91de23c41f988310671316e09d81d116a2086c10c840d08260d0462a85eb18b618da630c13b16a2074410c841716ca1f3c10d840d08260d045a98c55169e19a45af858f0b4e318461d8ce716c6182463686fc99cf))) (q (q (ReplayFast.packedGroup 6 0x2bbc40b4b1591de0fd45988b41148d273616582cd16ae11a418446ff860a089e409820794422d04576414b826e04e40878c4c828b1f3c4778b311666265c4c58a4715de0fd440b82cd1ab22d8204ac01902760744056820716a205140a5821b043219a434786a10d3e1a6c6a2858d16ca2d741b48c8f0b7603843e78b4f169a2f1c5a98c23182e089c4b2895309221c344788b6316ce04dc09c8b3300b6262c4e686d5012a3242113c13b16a2074410d868f0d4208642098d450d3616346128b63183e2d9c5e38b53191e2d3c5b2869f16ba1f3c33488f116622ccc4cb898b167e27345778b1518e21bfc09b813900b6310c04ac227088a06cc5ab860b01291bfe37f8d63112d31c618d832716ae2d84637c7e1101d310e09d8b5103a2086c34786a10432104c6a2869b0b1a2d942dd8c8f169e0da460f8b6719062f1c5a986d5190a247a612cbe90786324a60fcd4910f634da60bc1d116a204ec10d82191a8a2f1c5a98369068e31c41f58c1712a62d9c36a8c90982f0e5c0e88b510276086c10c8d45178e2d4c34d868f0b1a323c5a784130d4232645b183b716aa0c8424e8c8708aa1b545b34bc788a631ba50dc7671885277e1fe83f7126d274e093830319d626a23facb6110522d5c3fa8b548e032c742b8cac713a5078e55d89de833315c45ad414b829605141038b5103a204ec10d869f03c9052e5ac8145040e2d4405681d1003204ec10d86690d1e1a8434d858d16ca16ec0cc814b03c61c045b3843714360e6c6118c831941286e1038b51028a04ec0e8821b0d361a3c2c685bb0d3e2d743508b650cd202b400c8d408e0304ec5a881d104361a6c347858d0b761a7c5ae86a116ca19a44a5894f16c62d841da87c3143610bc6118cd883c7081c5a881450276074410d869f16ba1a845b28669015a00643e787011666262c52a81e28e0323c4477834f0b460fcc60f414b8276081c5a881d1028a2d3410d87010d361a3c2c6869f16ba1a845b282190cd202b400c8b4f0f9e2f1c5a9814b16ce3094599898b14aa305a0a5c7cf003202b410381451212253c5b08c1714aa262c599814b19ae334a5e3cc4f030a31d412c83530c6f0fdc1a04199840e2d440a2813b03a2086c34f8b5d0d422d943348b59015a00646ab819916c21f0c31b8b67184a2ccc4c58a55178e325621b847c978f081c05681e28c6f081c5a88145027607445a6821b0d3e2d743508b6503322d843e1869b0d1e16342dd82190cd202b400c86dd0c6e35845b183b51ac6286c212842f1a6e308c42a88f1178e224250dc47b1436297464a8d3c9ac717ac30587190ae62d6a6b0cbe910de32dc69b8c3586a60fdc61a4637840e2d440a2813b03a2086c34d868f0b1a1b7434f8b5d0d422d940cc8b610f8619a4056801916a6078c52a898b166623c4477834f115e334c2128cf5127106660a28b4d0aee081c5a8813b03a2086c34f8b5d0d422d9433480ad003206645b183b50c6e35845b3843708f629544c58b330f9e30926b0c1450aee081c5a8813b03a2086c34d868f0b1a16ec34f8b5d0d422d9410c8669015a006436e87190bb234dc2128d4188f629544c58b331a7a1f3c50d4d378dba24e41fe8c9c8c6f081c5a881450276074410d869f16ba1a845b2869b0d1e163433480ad00322d4c36f87190f9e176c12c842508f6286c52a83f313162ccc47741998aee2d4409d81d104361a6c347858d0b761a845b282190cd22fa438c86b50dbe1b742ef8b5316ce10dc6ad8cb7072e11ec5298637132e066469b4cb798ae0d7c4564637886e18dc5298a57132e26344f589cf047a35040cd8c23196d18de0d4819d0c6e11ea6afca531abb2d044f54d5b81d6042c09b8d59863e2d5a6abc20716a2051409d81d1169a086c34f8b5d0d422d9434d868f0b1a08643348b59015a00645a786170f9e355c38c857716c235645a98c1714aa262c59988f1069e334c612814a9ab306140e3812b04ad355e5b28b5902761b7c36e85e116a62d9c63a8437072e0d4c50d83e7083934ae0f38d2b0b0935561ca8d5396aa0a2c5ab4d518dea2af45608997131a27ac4e78d409a9f1f442af4cab89ea32aa6a6c27b05f9352e45688f5126d25ee4bd800498db049c63684769a93113c22a8340971f1dfc5c74d478f26231a69ec3371a7934a600281e71a5225ea672cce50df5351620684130681350e0f389e1931227826a0c16b047a0dac0d94d3f956a1a2267bcb0b1535275e1da847a82970fac21789d712ea26d40a4814b069e160447888ed03ce1edc4f088c713122cba4ebc9d7145a079c67b83389a7b0fcc61188ec9a771fec5fa830a9a731ddc3b5872a9a6f27ac11e4d1f9a3e1b0437c4d35951a2d045394d3397ea1fec1884d318c0e1824693cd2716b534be5b08d2d876a0ec45ee4cb7886e320c65b4d1580f606ca63fc3b11a291fde3fb8c7e9a27344c0f38d2b953634a658589da9a4f1dfc5b14d25934203a2685c6f919fb32f423f4cf99846225a2bac57516b530de3c28c3699e72ed45aa4ced945a0ce2638c339145a28c44ba897d136a276c638814e845717f42d182258dfa2e7c478414596be0514112822a98470d3c2d1814f136a25d45168a970672077c2c24225803202b4103813b16a2074410d82191a161034209834101c22d746768b530cd22d945a886a50d26163467e85bb06d2) (ReplayFast.packedGroup 6 0x107c1b3874104e5310e5b08c3f8dfa2b04561898d131e29d45798535986e14d440b4c3d8e4626d45918aca828b2d640a28b5f03520ed45b183b116aa19a45a88c3f0d5231fc61e8b5c987f2d7c3348c3396ca2e563c08b1596c21f1463d47378d8e10dc37b841d972a08e20a2c347003205244da8975145a25cc5a68b51169e2d7c5ac8145044619a41cb813b187e1cdc3638437162a162c34986950cb22d7410c841d186529261fa89ed166a2922619c223012a006409d8cd50bd61bdc06a8abd000a265c4f5823b007a08e258acb51169e0e5c09d8b1518860cec2d38c750726072258ac347003205244dc897d134626d44ba8a2d169a2d3c1cb813b08d618740e481cf186606242f3809106722c544564c3f96be2d64334839716c60ecc1ce8b550672027421481cf0d8a333a39bcb6716a22d3c0a28223072e2d7c5ac813b0e6e086432c8c3f067621c463a8c438b1a18740c581c8987f0d1c00c8149137225f44d189b512ea28b45a68b4f072e04ec235861d10de07240e78c33115a06240488339162b00341f380a9068203a4423852919451cde5b38b51169e088c334839702762c5431d86930d2a2d7439b8b64964302146264737910a0d1c00c8149137a261458089b512ea2c843e78d1f0e6e2afa58acb150d4e2ffc47d8c470b192c5658a858d08d6169c4388cb6962b18744378cb688d7310c66a422998462d3a0a2cb4d16a22d4c334839716be2d6409d8145045208640f58659189e2d8c5c38b4f076206a45aa846b162a1aa461f8b5c989709dc1824c3f8f0230f65b08bd58dfa2f3e561898f15e62daa58ac33b169a2d440f5813b072e19646278b63170e2d3c0d4866916be2c542c6818f10ea324c2ea8bcf01d6045c1238b57072a10d436187f104ee1bdc55e899714420c125e7c93104b92c560cd839b16a20d1c00c858f0d4a053c5ae89b512ea28b419c842b196911ae10c81eb052607b432c8341179e11ac4238367057e09bc09889cd82260032235c58d052624243348b5f16b22d9458a8131062e273423585d50bb609724e6c9cd0bbe30fa58ac669022e2d5c21a86c319992736098831708d609742f38c3e8527021c5ea422992122d44334834716b2025400c813b042a08a41da83b3073a313c5a7814916aa194c3498695189226d404e8b5d16ca060c4ba8c85145a045c19c8b570f9e10ac45a82cd162908a65a8821512120e5c5af8b5916c60a4c0cb819b07622d544e685890b16194c34a8c3d04521e1431a4c3d98720fdc2358117062e095c098804d0325273610a8b5f16b2273420e86a70d5223ec2c68b5d031e21d44568cb50baa30f220ec33f06761072114c33b192632dc1c68228939b08545ac8bff139a321c65b85db0baa312c12c4c8799ea179c2ef8c4b87ee11ac08b825685272d8c5a88215121219a41a38397003204ec5a78149136a26f44ba898512e628b454b8b01052618ec32a86930d2a2d745b28b4f16c60d1c5ac8095003204ec06a87cf000a00cc62585eb0c622d6c37e8abf1582262c4c68b3314ea23c42d1883f0b0a1cd426a84ea989730cc625842b0671321612d813107ee0c5c2354c4b872e073c61980910672003445a8b15021e0b0616580c88527308c5c3858d0016169c2d78c4b115a1d6c441414596a22d4c1cb8b5902762d9c0a2821903d619640f68c4f16c62e1c1608b4f06820ec4233887116aa31d42c686e5031e24e449e83950f460a4c641c77b0e5531d62d386a718ad313e1cb83b507662d3c5aa8c49013a06140e78c438b4e1632160c13b043207b432c81eb0cd20e5c5af8b87169e0ec40d48b55179e163462182190cb20e5c0f58b87169e0ec45aa86a9108e31fc1608366988721bc3728931193530fe456878110562d843e28224979f16bc35283670f020b063c282bf058215e409c4b87984616342d381c9039e0604626414596ce2d445a9839716b208540a283b5033606a45b18b8708ce21c45e78cb70b4e30942c686530cae24e2612c4670dca063c12c4bcf8d4e1a5447b858d0dca24e25c3c197042a2d7c5ff8b87139a194c3498c3916ba109465a49cd939a16343528b5c970f19a4372886f196e176c4988258939b2d940cb866916be14a43e78ca3179e32d435a8425187105165a88b6716a619a41a3839716be2d6400c813b169e05244da89b7137a25d44bc898512e628b45908a43160205144428c49076632040c28b55013a073c2d3858d0ca6195c5bc8931884a30820a2c13b072e2d9c10a8b4f184a2ffc5b28669068e2d8c61181450b1a18ec329869316ba1f3c5c3414596c604ec1cb8b67042a2d3c6128bff16ca19a41a380950b4e1a940e481cf186632dc5ae8181013a0ce443687cf028a0a6c097812b139a30fc212842704b62d5c4988310987f11f458a8a5511761cde4c58736828b2d9409d839716ce2d3c6128669068e2d7c04a80190a5203543e78ca3000a00cc0a581450b1a18ec3298b878e6e262c52a847d084a0dac12d8339022e2e1a39bca19166623bc47885a3107e1c7c39b88c707e20bb20a2c7cf16c62d3c33483970b4e16bc0e481cf186602740948339077a051421283ed04b623bc35a8cc8828b11f40a28cb314a60fc45b08997063e30fc5108d4d16ad3096627818308ce072412c85a70dc616325bcc93912761d845bc4c238c3a305e0c281c8978f)) (q (ReplayFast.packedGroup 6 0x1bf45608ac3131a263c53a89af024e334c0a685a109ea2d6c5eb8507011a026428185410a4a0032669c9b512ea25cc07b8004998b2d541d98b63169e18742dd8399068e0e5c09d8597029a1acc4da8b5312ea06144b98a97039600142c2805b188532866448a52988703dc35b8793824e32e437c427196aa0e641d98b5f0cd20d1c5b2827118861bf455f8ac3158a262c4c7899116662bcc52d847d0f0205342c085a311e223b43c983ed067228c44be8b29118e243c40a4781936a26f44ba8985145a2c043c04c4396be0ecc5b18669068e2d843bf8b5b00f21bf45608ac3131a263c53a89af09ea13cc09385a100822dee662814c8f031e0419c427196ca2d541d983990cd20d1c2cb814d136a26f44ba8985145a2c0419c8781068e165c0a689b512ea2a5c5af866916e61be201ec3b316c60e645a78b5f068e0e5c04a801902762d440a489b512ea25cc516833904e21a9c354869516ba1634067800500be308c5a9842901e61b14093803d166335744d44271868e0e6400c8149136a25d45168339137a261458083b316be19a45b282710dfa1e0655f8ac5131626445998a5b08fa0fb46788c2e84e30d1c1cc8019029226d44ba8a2d06722d945af89bd130a2c0454b89c116a20ecc5b18b4f0cd20e5c09d859703ca1a94349858d0b76161445d8c2f1662265c4f58b7b18462d4a0a2c66916be2d6400c814504e20ed41d881a9034a05045b18b550f02310a63fc47d1abe08d2604cb670dca30223c0c78116c214a43a6c76f0f0a1dec3958b5b0f1e1bf45608ac3131a263c53a8af3186e13cc40a88170e9a1f04627c723096e2b2c5918a60988719a45af8b5d0f02310a5e9c339131228da5cccb5708471f8c40a4271828a2d64211827089872f4c5b04271994231fc138403d847208ec01e800512e625dc4ba8979136a270c0a6857f02f909c66508b4d09862d545a98b5f169e02741a38397012a006409d80e701a22d743518b990b1a2d8466c8c4f16c60e74359859719a62b0c562898f13222bcc52d847d084a10dc2198b6704e22d5a627c61d0d8a313c0e5847d02ce34f652d822d047133662ea85e1039509c613881cb0bb224f466bc7d1102909c62f3818b127224f460288f711e61ffc1a0827106cd334e33486fc999b19a430e86c5189e3332650cb4d098632845aa4ccf8d8202ac11d4cc98b2e17bc64c4cb58d8a1be2650cb6516a60814334834716be025400c80e701a22d7465086af0c762e645b087c5196a1acc2cb85a311e22ccc59a8abf177132d61a3842f06de11f45298a55132e262c4f58b33047223c436085a319312e66192856f0f021ddc3b5878316c61cac5ad88290c0a1fcc5cc843716cd32865a7809d16a60d1c1cb8095003204ec2c3858f0b4e05340e589b512ea25cc0028033032a0da43594c45988a20a2261c4c31699326e2cb85ed19332f640a64c93957a32465a08a8c991f00144d08c87964625ca627c425086e10cc5b38b5710de2fe44568c1911e624da359c14d0d6626d258acb4114a51ace4ba8973138228b454b8005067210a40b989eb132e1aca0b9c42902e62dec2c246b394a611f22e2c235047617140be41738d8205cc11c44c387662d8c5a78205072e025400c813b189e16242c586530cae31fc261441d8d8e10dc20e86f889872d4c3348b5f16ca1acc62b85eb0986323c58a831f190d323e09b813901222f9c643cb570dfa31d62198cca98af072466a833b0726315a627c3b316c60e645a98b4f0cd20d1c1cb8b5f0276313c2c686ad0d5e18740e481cf02ce06242f085e70316024404f88ad001a211c42188f30682131c1f38339145a25d44da814d0b2e1cdc2618b670a8224d42928c18989f161c2d385af08d607241c988ac88472d3c5a68145040a0e5c5af8b590276108c5b183b3189e32045aa85890b1602740e7863318ea31fe3488c4c98eb19a45af8b650d6615a40a58325062e2d845ab87c518531f8c5c3c6fd126331944094423969e2d343348347072e2d7c5ac813b110a308c211829f013a073c2f585a70b1a194c32c8c21084a0dac12d83bd022e29045ab8975084e33b2211cb4f169a05143348347072e2d7c5ac801902762d541cc8c7f08462e1c32986590d222d7406989310c622d6c37e8ac1158a26344c88a7514b611f4212825b022e2d5c2138339145a28cc4ba8981136a25fc0a680050b42019c6144b8782760e5c5a78c2318ea1632211cc7f169e2d340a282050cd22d7c5b28b870b12194c32a86570cb2108c3594c27902a319437e44c38ade1bf45b08ac3158a263c4c88af314b6321440a847d16ce1f44212893a88472d6464386fd158a264452d847d0846052c5ac842504b2096c0c08117021e2d5c195800d086a2d9c436893b0fe61504261872a8847108c23e8b67084a10d46134c878ade2c52642c56f16c2311e3ef88148297052c0428138884724e4212847c883f108c19e841e926307240e7818101220034087893104b52e1e5ac8b55073204ec1cb8b4f169a308c0a28205068e00642c68b870b1e169c2d78009029a07244da818312ea28b419c83e7188e0d0263fcb5916aa0e6409d8397169e2d346118145040a0d1c5af80190bd6165c0e481cf029a060c048809f136a2d6c4ba85ed145a2a5c19c858507ce18ec1a0858d0b5e311c63ac6a3189b039c5ae4c478276) (ReplayFast.packedGroup 6 0xd1c3c28b5b12fa02bc5aa8b630032268c33b814f137626044fa87c5102e2bbc578898b131a286453a82ed186e1ce413649a3972a2d8a4bec01901d2268c4be89b9029e16742d086fd15a72b0c27a8a77931e29da29ac93916c22d7c5ac8b65013a0ec45aa81a503520ed433d86fd1586263c5798ac1131a29d429a8b6292732d64696809c905300145d38a328e6f0c3c5ab46b38726064a1dec83f11e108ae0f5821a813b00f45ac822b077a2d345af882916aa24e45af8397169e2d745cc8b53013a0d1c04a80190276073c0e285eb0bb62b4c5b1839d0d6608346978b4f02760e5c04e81cf038a176c1a38145086628b45ab8975062e26d409c814d0ad2163c31946b396a604ec5a8873704360884208858d0406163c05486b29733027409d8c4d039e2d442f5820d0dfa2b0c4c78af31732321604e8b93862e346a569c76f0ef618a44518ccf0e5524e65a6813b072e2d3c6a38b530032039c1a38b92926f24dc5b347378c76059c470813b16a2052410d822117fe26e432f866507260e2c4be8939156a2d9c39b859d0d11260e4c18abb15a52e4e0a489b512ea32cc516814490530e645a6834710522d4c5c98c8510522d4c1d98b63169e0e5c04a813b039e07142f5861d0c52228c0b3858d11fa232c3328b6704361cdc1068b50990b2d3c5a6801900b6027c5908b5b015232140a480e913722c2c4d14b9390522d4c5c983b316c62d3c1cb80950276073c0e285eb0c3a18a445181670b1a23f4465866516ce086c39b867d16a1321604a8019041a347c3598ac10b2e16845e7c98d14ea13d25c9cb4f164202a44148b5307320d1c04a80191ab220a45a9834700322f3c68f482982760e5c5a78c4d16a208341d98b63184600646ab8b5d1052073c2f5862911461bf42c688fd1586232c330898f16ce150c5798c84905304ec1cb83b316c62d3c611829f10160d1c02d8085013e2c845ad80a9021e20a40978d4115822b0c562898d131e264453a8af314b6290440a847d0bd61f443f1842503922d5c18881830ebe0a6a414c5430a8e148c39f858d0f1618a4422875b11590ef65b0822b169a00f45ac83bd16ba15bc5c98b55064a2f7c4144d2f9996347a5c9cb5907662d8c2b78543169e0e5c5c949df93be2d9a5c9c13b172532066488a5297272e4c50d81cf0a4a2c821decb61169a039c1de4b938c3a34ba4dbc43708662e4a1decd5716a62d3c1a3839716be025400c813b16a2052410d8221136a26dc1fd8bff12ea25e41b48973138228b454b8a4301aa00140a28c81039e07140b385db07260e2c6b28b55077a0c9444281310efe18cc05e8589040535962f58b4f068e0ecc5b186290b1a197c332893916ce1cdc6acc59d0d6532065a780950032027c5ad8d590b3a14c4362810709a232042ad8d6193de2a4657a8a909ab31b1408384d1047627ac4f78997131e2af45488bb90ab6143c64d4d57969e0e5c09d8d47989a039c5a84d418df21bf435b8c9a9a5f286c31488a3199f163446788fc989b086c3c18220845700f45af8b5916ca31345af8ccf0455347e37c86fd0b7a1aec2cb8c989a37045c0984ccf803208345af83470f8a205c5778af31316263c5998ac311e223bc37c86fd0b4616f43238c98989b2d945a68b59189a333a640c173067131365b0820d0032320423e8d1b189a2d4a68dc347028a10dc2148a2d146225d44be89b5165205342c085970b461bf455f898b166623b46a388f0989b2d3c09d8c4d084a0e5c2b7814b064a0c7c40e8b5516ae150c1d9843516c62d9c50d85250f522c8449d81c5049e04ca678cac119a72c6453a4c81969e0d1c1cb813b14aa296c4c5899116662b1437c86fd0b7a165c0a689b5137a25d44c28a97160216143238c81185d333e5ac8b6504572d3c5a68347072e006409d8b51029226d44dc821b044225d44be8a2d152e268c3c18b53028a11f400c8a5314b6265c4c889eb158a08ac68f478387f607ac0f78b21039e07143c0c181030a060c006858d068216a41ad80308eff1e0c3bf8b5507662d8a115c095003219dc33d866d01d2333c2c2414586d610a419c403d96be2d6400c8669028a00f41da83b1035206945b18b551a5e1bf45608ac3131a263c53a89af15e6049c055822b19a61e02604c425086610d46048b528f032d7c0d28d2f035219a437e8ac3131e2bcc560898d14ea0ec45aa83b516c62d44354853516b908ae5af8b59028a00f40d28d2f035219a437e8ac3131e26bc09380ab15e62b044c68a7507622d541da8b6307360d1c00c8b650f0208ac669c0df0282321e3c28c37102e2d6c3988271096e130e0028c8714c108ae00c814f0f8a08aa0f2cb55076a130a01ecb59028a079401e4ccd80c2331607b812697272e4c5ab486f90de2d9a0f2c0dd03c9305e3618920948313d427985a109a22dea283c3bd0672346c52041e596be0a7c5a78669068e0e5c00c813b16a205244da8975145a079435286930b1a141c5618ac5131e26444d78a5b182e0e7419c847d084a10a42158b5316ce0614372825d038a03ac02d8126982f0d1c00c8149136e25e452183bd06d611f2283cb4f02761bf468f85eb182e2d4a138c06109e60104093403d828a2d7c5ac809500322d5401e80df019609c45aa83b316c62d3c5ae86a30d22163430e8669068e0e5c09d8cc5199a2d4c0c281cb00b6)))) (q (q (ReplayFast.packedGroup 6 0x1b5c55c8a989aef133c2794d758b0a2a74575816912fe00126b9c5611a6a13ca626c55f189a15826b8c98b166623c26b7c5130a1e35b62668ba8920324045b24d6b876612022a3c54716b935a61888b569acf25cc00249a393460c0a053c0090016029a052c0090016029258acb5708ba2c5224dc49b16b135961e483d5068126ce4c989b298e713342f9885909de30dc44a446388c62d5a04dc0fd18e5023e04d808f00190c361868b569ab3182c0da8ca708fd0c4e1898b569aaf14342af4d4784ee21541ca4d41847a08ec0b48d28931b20b4478498193022632697c17f1a5b16144e18d1f964e2a624c1c72313060012650c47b1942321a66bc6b50e25333e07e843518d9326e30584f494072d9c5b288c9120526264c48a02991f28bc59389c2990f247c49088b11166320e42c885712f931362668ad0988b143c5f74c4389e630de53b8b1a984713942ac4bb5867227f45938a2e97330e5c1d983b516aa2d3c0e78b738116025c00641c983922d3a568c50f0a2225f62c2872312fa2a72567c6e112752a5e3f1881094eb24ec5b3487f91420e1c3ad887e94831d542794a2d84f2110418249bd859a10ec18145c5931e10542078341174217124c7c49f093611345d0498d95a21c8a4c2c453078612724bacacf0e451e0626685608eff0f341a0474d889a07b412c45c588a612720b9c40f089a12620a4c1370272043c14940a38d461a442c640998d8e10dc11d408d811a0264006409d930a26f201ecb59007a0ec45aa83b516c606940d4877f16be027400c80a316c2052410680cb02821bf45608ac3131a263c53a89af15e6321a0a4c3b116aa0ed45b181a503520d1c00c8149024e33944d689af131a263c53a8ac30dfa167431e814f136a25d454b85850b8e13cc5da4149834a06a41a38019015605cc0a441c58f8a205a0a4c01903520ec45aa83b516c606943a64145800a29ac593897681472d64696803d81462d7c5ac809d068e0e5c04a801902762d3c01e8b53028a032c0e781c50bd6059c5cc414596a603343c08347003205244da8975145a05144b980950b8a001401b8c7e8f0302ac09285c4807b02745a780a3007a0e5c09d8780946f01e409347818f0203745a847818456086c11081cf038a07b40f78780938328dc2c289891541028e5ac8b5f007a02743bf80a301ba27024f5ca33067127060668b5f0352016c1a38019138205ce2ce814f136a25d44b98a9702e600124e0cb5f1a5a2d841d88b55076a2d8c0d4805b00321d324cbc34117fe211c4834785896e053c6118a648e9b1bf4560898d14ea1d342d08c3682e72dcc07b8ce48147016c5ac8b4f01462d4c0b98b550116025c00680a90b8905ce02d8347012a00641cc81730f0a000c06580ab0292049c67289b513521b044ba8997138228b44f5817d028a08d23c2c05b0b8b0d1c00c80dd029226d44ba8973145a00140a280f31a0105ce1cc8347012a00642cb814d136a25d44b989c1145a2a5c0a283390b8a0014079878502e5171600180ab0b8a1e16598812681472d3c00c813b0f0a022c04b800d04562d441068b4f0116025c00680a901462d6c02d834718861bf4560898d14ea2902621cb4f0116025c00680a901462d6c02d83470b2e326c0a689b512ea25cc62180048f0b2d645aa83b30f0a2d8a611c98113752f3e0938bcf1359288666989ac927b263c4d78cc4905331145b34785969e0d1c1cb8019027603740668b51029208ac61189b5043608844ba81ed03de25cc2c680050c5200cc0e4800d030600a41a0835f0b711dfe070809c8a6b24f45b3428f90520ce20cdcb610efe2d6a04ec28f0a6a2d6404e803d16be34b45b0878503360ec45aa83b516c606940d4839b00322884106814116aa1d345b14a21969a04ec5a8821b044207bc5108b9316ad28865a68b5117fe0d1c1cb80190fc631346418a21084a109c21a833916ce28b44388975136a053c2c7858d031e0adc1ca4c838156042449c4c4d8fc604c40758a210846109c5798339131e28d456189850dfa1bec54f859d16e5288623e8a5314b2265c4c78a2115e630fe18182e910251e165ac8b4d013a0a3c69683b116aa0ed45b181a90f09066e0cd8b528ff32f640a7478596be2d841a380190f0a0c5c5ab80e70f8e1f8c4098af3131e2b0c37e86fb0b3a2dcc3fc814e8f0b14a43c24c3383ee102a4e6c10f13991e1609c87850af1066e36281a903360d1c04a801917321bec0558ac9174f08dc4f9c99313e52e564d18304930f00144c48986851f2d345ac809d07622d5414980a90352066c01e834716be025400c8d2d16c22e545d38b4d07622d5414983b516c606a409d822b021e2d4410686fd15862b144c7899115e6296c619812f051d0c3e26884f2851f11f4212842316ae335c188830f051e0b7c6414c3396ba2d34149847d084a108c5ab831719ae0c3c0638542972b2d645af803d169a02746968b6107622d5414980a90352066c1a3809500322e545d3cb5317331b1437d8abd132e27ac11c8237028a041c414497992f229aa5cac3b116aa0a4c1da8b63034a06a409d822b16a2083461f4b1588c60d024dcc3390e4628cc4becaeb15a124e664780e88a6b14d449c8b6116be2d6404e83b116aa06a41da897d041a30cc5b1497d96b225f45b249a3962a28824bec3b116aa0ed45b181a50352) (q (ReplayFast.packedGroup 6 0x2d4210cc21916a1086e10d8b50843f087c5a842dd85ba2d5a170c2ef05c10b6e16d8b5685bf0b7c5ab4905920a2d9247fc8ff16c923f647e8b6485730ae45aa42bb85762d52146cb57051a2d5214dc29f05350ade15b8b54853b0bbc14e4297852e2d5a148c29116a90a5614a8b5685330bbc14f8298856b0ad45aa447385de088c4848472910322144404195844606520c9c1970325108610288e108412fd65b38bf516ad107e4708475040a107a1f0c885053e065c1f043df910a0a7c23a83de881f2d942078b58980b2d9c5b28c0516ad236646c8b6691a7234c5b241f583ea2d420fdc1fb16a511565ac845516cd092e1258b52890f121c5ac448389062d6222fcb6708be2d5a236c4751212088c236444f96b2113c5b3444b96ae112c5ac445196b211445ab446f85de088c484847508dd09461288b52849b09345a94247848e2d4a129c25316a5122e2458b58891312245ac447185de088c484847508e111a65b38b5308d22d5a231c46316a511865b3846116a511765a9845d16ad116e5ac8b5308b62d9a22ccb5908b22d9a22bcb5916a6115c5ab445396b2114c5a9444d96b211345a944bb96ba12ec5ad44bf897e2d7225ccb5d09722d6a260c4c116b913162718529098912f65ae84bd16b513de27b8b5a89fb13f45ad496991c222143788909101625a2456c8ad16c5073e0e78b4e8397072c5a741cd839a2d3a24ac49516b1127624e8b58920f241c5b2490392062d9224fc49f16b1126624c8b58892f125c5ac457b9016138c29481230af515e637885291016138c2bc457d8de2048c40584e30af902865ad8b4d01422d52095c12b169906fe0df8b4e813f2d6c5a6809f169d31ae6358b4c81232d340488b4e812f2d5404b8b4e857b0af45aa4cdd9a2e2d6a049cb5501262d32043cb4d010e2d52097c12f16990cb6177880b02460a7c196432b853e11d4177880b065509ce14f82728f1b2214271829f0f190f8e14f8475110a065c1f14789853e2214405878897032d7c5c08b628a7b14f45ae45258a4a2d72607cc0f16ad148e2918b5c8a4314845ae4191832e088c0c8411d8246088c08e411f85de048c08f413182622d3212dc25b16a5097e12f8b5284bb09745a9413382662d32264c52909910596102816482c7065c0b14161840a065c0b044c789c6131a30ccb5b0c322d8a30acb5f0c2a2d8a0c6c18d16a5063e0c78b52830b2d4c0c28b4e8ddf242411186ee82430bbc1118120865f0bbc405847502460cba194c2ef08ea0a7c0918328826f04dc5a64135826a2d3209cc139169930565b18b53182a2d622b4cb5b169a15a45ae456d96ba2d7c2b68b4c8acf2d845ad856716b915ae5ae8b610ad62d7a2b7cb61169a15bc5ae4be996c62fa45af453b8a762d72354c6a916a11a665af869916c91a9e5b286a716a11a865a88b650d422d7a606cb65181a2d7a384c70916bd1a465ae869116c91a2e5ae868b16bd1a965ae86a516a11a8e5ae86a316c91a5e5ae869716bd1c363868b5e8d3b2d745af869d16c91ab610285290de21ab2357c6f111c20814357469596ca1a545a8469396ba1a4c5a8469f96ba2d4434f8b5e91f323e45b246dd96ce1b745af46e596ce1b945a946d996ce1b645af47038e062d7a374c6f104461ba2375c6f11212088c3754c638de2318a371cb670dc62d4a127c24f16a51b865af8b670dc22d4a36fcb530dbe2d7a36dcb530db62d7a38dc71b16bd1c4e3898b5e8e231c445af47198e322d7a358c8e1040a14a43584c1388ea33724b7c8e10de211d4405890912dd25ae470888508ea2424405896a92db238448484750de222144b6496596a62d8c5b28c1316bd0c765ab8b59063a2d8218ac31516b10c6e5ac8b4d06362d5a4a6cb6316ce25345ac46e796b22d8c4b28b5e86472d645b0832316a90c9e5b08b4d064e2d6212ac25d04aa197c3734dc9912a371e560893b96322c5a49ac93b071a24d26e2c7c50f8e1aa65b286a916b90c565aa831516ad370e31186170b19370603c807516b618b63168b4e9a97103c20a834110e2352a6dec0fd13790c4618483110f4e36f26dfc3cf07860d026dec7591001347e42c885709be161468f8a6a8517060c14583c5072936ee1e88153039d320e417882d190536e641781410c061c060da8701112d36de13e827b130528ae407898b15f228b44c9c993145536663be8d989b6b10dc6d9c0fb0daa08f20e3c1c7169d36c657b89b1958e26c2599cdab111e22341d786031381262e4078aef13162ccc6d7c8ef11e236b645a88b31b5720bc41889c097671a5c5d94da98eb21d6c49f4da78e4e1ca43c44da58aca1c5c38c868b1719368e6cf805504a927064e083389b43182437d4d9f84aa096c2f0819293a703e422289d29b3b19ec37c4d9b809602fc0064d998ee21caa6cbc0750ddb182467246eb8dd6162c3764d95817e0b8a6c9c3b308fd1dfe1e0877e9b2310942198d8f84aa2d4a699c11903ee117412d43e596ae34cc5b343e387ca0cec1f14d8d836a362e4c989d49b1307540e9828e9b0f05b46ba4a9d953a16126c2ca7911dd095e12b8b5284b309645a94d8392ce1c6268bcd17169d360608781369aff05b42fb81b2931b1f244c64d7d894213d20a5c14b16a535ee52e84f5132629ea53cc8b1116625f24c8c99114f135e6219847c957310d448f46d78b0a) (ReplayFast.packedGroup 6 0x2d823f9cb670fe62d8246bc8d716cd235646a8b66919f233c5b248d191a22d92496c92d16cd23265b288c916cd08461088b50842f085c5a8421384262d420aec15d16a1057e0af8b5090ef21dc5b3492992522d9a495c92b16cd21e643c8b6690e721cc5b1486d96ce21b45b141ed96a207b45a941ef96a207bc5a9489b91362d8a44cc89916c5227644e8b629097212c5b2484396c6210c5b248f591ea2d92479c8f316c909061208b52848b09145a9424384862d4a184c30916ad21ee43d8b6690eb21d45b1487196c621c45b3441996a210645b2484796c6211c5b2484d909a2d92424c84916c5104e5ac841316a1236e470890911b5080e111820282b305645a74151969e05445a84155969e05545a8415396a2054c5a7415b82b62d3a0abc157169d062e0c58b4e83032d3c0c08b52836f06dc5a74183969e060c5a943c596aa0f145a7486f90de2d8a601cb6716ca2d8c5af8c0316ad232e5b388cb16c930465b18b6716ae2d7c6088b64925f24bc5b3493392662d9a466cb67119a2d92233cb6708ce2d4a232cb6708ca2d5a453c8a716c50f065ac83c1169d0f5e5a78b5907ae2d521e3cb63078e2d521e4cb6307922d3a1e6cb4f079a2d621e8cb4f07a22d521eacb6307aa2d3a1eecb6316aa0f745a741bd837a2d3a1e7cb63079e2d621e1cb6307862d620dcc1b9169d07060e08b4e87b72d8c5a783db16b12f7e5ef8b5c913f227c5b148a391462d8a3bccb630ef22d6a163c2c716a91dc65ad877116a91db65ad876d16c51df65ad877d16a91dbe5b1876f16a922864508b62914b22945b1477396c21dcc5b1477596c21dd45ad4bc197822d825e8cbd116c11d9e5b0876716c51da65b0876916b5206e40d8b6097872f0c5b0441596ca10545ac4bff96a22ffc5b2441796ca2d4420b8b5891ef23dc5b248fb91f62d9210ac21516a112362468b5888232d942088b50881b2d442068b588a07140c5ad463196b62d8c3188b4e9863349c5b042b385662d5215fc2bf16a9142e2858b5a8ef72d543bd8b6297e333cc5b142c985922d52137c26f16a90f2e5aa83cb16b10efe5ac83bf16a92e865aa8ba116b10f4e5b183d316a92f865a78c3116990f665b18b5507b22d623bbcb610eee2d525eecbdd16c12f6e5ad8be116c11dae5aa876b16c121165b08b67169a2f6c5aa45418a822d722a2c54516b9061e0c38b4e831306245a7408996b602245a6408b969e022c5aa4085969e02145a641f183e22d420fbc1f716a507e60fc8b5283d72d440f58b52860f0c1c5ab424984922d4a088cb5702222d3208acb57022a2d32087cb4d021e2d4a08ccb5702322d4a08dcb5702362d4a089cb4d02262d4a08bcb5316ae045c5a6469b96be1a6c5a8462996c621145b2462796b6189c5a7462396c618a45a7441b969e188c5af4205840a11d420d47fb96ce2d5c3fd8b60825b04b45a642c5858a2d52094c12916990b0e1618b54862f2d5c5aa83171699209e4138b60903b20745b0431996ae2d8418c8b54864b2d845aa8325169920864108b60863f2d5c5b0831f16990c865ac8b4d06422d52249c49316b112462488b588d1f2d7c3478b5097232e445ae41f383e62d425f6cbf116a1150e2a18b5c8a7f14fc5ae4b6f96b62d345b78b5c96fb2d7c5b18b5b16fa2d925f5cb6716c62fac5af4be796c62fb45b347158e2a2d7a38bc71716bd070e0e18b4e8c5b2d6c3168b5e837706ec5a744ff89fe2d6a282c50516b5186e5a7861b16b518765a7861d16c5185e5af8617169d184e5af861316b52e365ad8b8d16bd14062808b5a8a1314245ad462f96c62d7c3178b4e8c4b2d8c3128b5a8c432d7c3108b628c3f2d7c30f8b5a8c572d6c5af862b16c518d6378819709c618d2319c6f109c62214319468d96ca1a345af44f989f22d6a27dc4fb16b515965ae8b5f0aca2d6a2b9cb5f16b615cc5a6419996be06645b0457796c22d7c2bb8b4c8aeb2d842ba8b4c924b24945b3492392462d9a382c70516bd22a64548b62890b12145ac47078e0e2d7a387c70f16bd208e4118b60903f207c5b0470b8e162d7a247c48f16b122ae4558b62924f249c5b3481990322d824a4cb6112922d9a4a5cb6316be252c5b3495796c62d944ab8b5e928b2d9c5af894516c9258e5b18b6112c62d624b0cb6116c625845af495596c22d8c4aa8b6492832d9c5b1894116c925665b18b6512b22d624a3cb5916ce251c5b2494396c22d9c4a18b6492bb2d845b2895d16b125465b08b6712a22d624a7cb6116ce253c5af495b96c22d7c4ad8b6492bf2d645b2895f16bd259e5ac8b5f12ce2d824a9cb5916be254c5b34825904a2d825bbc88516ed21f6442890910f9213e4708885109d18e644284e3032e18e24b8c88511c2202c23a86f112e11e1e271888510161e1a441cb5717ce2d32198c29f0246202c23a83309003202c484880090072424441478b89c6202c14f878a85df0bbc4058802900f0bbc484880b100d1ffe5b387ff16ad214e470885290a322144284c0196ca2d9c6008b5e86170c2c5ab422184422d425ebcb6317ae2d6a603cb63180e2d9a46ec8e111b9202617789091011201617789091016201246fc90911bd24fe49f8b6698172d8c5b38c0b16bd0806102820083ff081411181fe83fb088c10281fc97f32d5c5b28bf916cd2fde5b18b6516ce2fdc5af421d843a))) (q (q (ReplayFast.packedGroup 6 0x16320f2c47d085610c419c415d8256038409580dd02ba1aa448383650441057619d80dd17fd04ae19d812b057602845f0815d108a11b40f28bdd0c1611fc52b8bbf0fea2c6460f8b17112e1e8c41588fd11fe2ffc0738d650d3911b642284350fe9057640c82bb17c225541da895b02ba250c55c847f14b62b1c56280a10c1609ba15dc15d02562f7423a84c517b6307c15d895b12862064302846d0cd2308455cc425086a10dc08b8d6888db131423a89050f5611b421a8ab89b331b0c30286fa857723fc3d18bbe82bb04ac19d815d0ed60aec6cc87f482bb0aec095833b02ba1dac6ccc29d00a604d2647c6690ded05760ae894312b625545ed8ab98c0a332c137c6c30df505764a1812b086e045c09a412b904615dc0ae857502562f74302856f0cfa1bf455e8b41167e09bc60f881b08ea131447f88af11921eac361846d0d5b1fc455c44c586b20d8c164447586a60d6c164426f8aee05742ba812b17ba18142b7867d0dfa2b2452f8a5d067636641cb83b5191e1ab4137835d08fa10943b58c1f10360a744648bf914ea11d4440426f8d5a323c5ee857702ba15d4302856f0cfa1bf45648a5f14ba0cec137800d08fa1094262876b053913163fd88830e6e0b7c60f426f991e2f746cc83b5072e15dc0ae85750c0a15bc33e86fd158a2b1c58e833b04de055c1b3876b10560a74262888c8d5b36641cb857702ba15d45ee86050ade19f437e8ac914be297423e84350d59323e0958bdd1b320ed41cb857702ba15d4302856f0cfa1bf45648a5f14ba0a3402a8d9f191e368e21a847c9b3f0d745fd4c8f97ba0ed46248365191d36662bb815d0aea2f74302856f0cfa34126c1ca5f14ba12026b2c6c3086a273a4eac3d10c4b054c5fd415d8aea04ac0ae856e898b2154312415d867604c4262835706c2057416488830ed6014c14e44c582620cec5ff833d0432088432c80bd0d4e080c4e6826f00621ddc26249cf99fa1bea095c5770676016c1498be1025633cc6b28bff17ba0ed44ea842508fe295c52d8b19158e273c56281b50dfa04ec6c0c669044127561da89d514be2b246d086b50d8a07ac12d49d594ba275423f81b50276086406181eb136e10cc39b4d658aee15bc33e8be119e62f741da8d049ac724ac47e4d5b8d6a14d26a5cbbf1a931dd468c4d4590ae2482544caf515112d1658b8b19168934e632f8200991f250c47f8bbb9192307a236c33b067a0c2c186846d022d2d9e42b891a96cb23fc483865711bd28be5938a2f06712d8e268817d191e0ce25afca5b19761bea356c7f50ade15dc5af8b65183e2d9c5b1835d11fe241c46785b10d5a0574441813096cf0aec149812b05be0c325b2c81b0fe92d8e3fa881b16be1fd42b7833b183e2d8c0738bfe96c723fc1b387ab056609bc441830c96bf1fd42ba8bdd0aee1814361882b06ca21345b18be116be18cc0e74b5f96c62f845af4b63876a36846e3889696bf073c2ed8bfa8c4b0cec4a187fb108a2f6c3bb8c1f0ade15dc5fc88c90c0a11a45d186c50df62b145638b1d0c4a20ac1af8b77112e240c1da865317c211d4374462591fa23fc3298bff0dd2161c35646198c3218942c64b5986ca16dc0b14b5381c20374484c6a9043d1bc624d849f08962e8212ac9090de209545a94935926a2d9a5a8cdc516a12d3e5a78dc316bd2d5e6e08b5e90172d945b38b631a962d62188c80b16ae24241884b5596c636fc5ac428b969e2d545ab828b16a52d865a88b4f1b762d525adcb6117762d6a699cb5b1b322d5243fc90910fd34665b08d1916ad33665a78d6516c526165b18b53130a2d6266bcb6116b2360c5af408f96b6023c5aa45c596b22d545b285c516a530ce66b8b5e8e9b2d445ac874d16a5307e5b08d3916a91fde5b387f716c12ece6d48b66832f065c6cf8b5296e7065c6d18b52962b2c545a94b5d98662d4a567cb5316be2b3c5b34b4d96ae34cc5a9498f96a636045a6488596b22d4c4c78b54811b2d6c0468b4e82e72d645b2817316a51dfe5a7877f16b1138e5a78b7316a90a7e5ae8bb316bd048e4058885053e369a053c29f09c6065c05340a5853e138c09180a48f072d745af8da516b511ae5a78b53169a1e0c5a84223969e088c23548e196ce23845ac8c1f16bd286e5b08a1b16c526de4db8b6085272d341498b5496432d345908b4e88eb33645a7422b96a608ac5a84149969a2d540a48b52807b1bc423a803c984b2d4c6128b66932f2d8c5a8899716c930266048b6296f32d9c4428b4f16f22d4a0a5cb4f02962d32359c1970d6532165a78b5716aa2d346428b5297272d545ab8b4d17262d4a68dcb4d16ae346c5a94c5796c6088c4708c57169d08a65b1822916a531c65ac8c711699028e5ae80a316c927365a689cd16a520a65b0882916c533565a7822319a934ee5b08d5b169932ae5b08cab16c52e3e5ad8b8f16c131565a98b4f18aa2d6269bcb591a922d9a698cb511a8a2d6264ecb6711c232745af4d2791c22d7c69b8b6699eb33d45a94d1d969a358c5af4bbd96ce2ef45ab4d179a3a2d3a679cd3116c133465b08b6319a22d9a63ec8e116c631f45af4c5b91c2316a65bc8e1196e2d8a61ccb4d032e30e45a94c1998322d8a60dcb5718362d32651cb6116ae34ec5b345298de214a44708ca287cb0f945b04c49969e31245a647fd96ae1ff45b34b9d973a) (ReplayFast.packedGroup 6 0x3c860708130962f181458b4d3b81f634ea60dc435183530ce3618c32999318246644d1d8c123472624c3b518912f8e21c8be29e3f0ecc44b4ee3928e3b8a770c9471dc13b5e18a8ed68de30c543784e5d8636397278ec6e71cb939364a68e4c8b2f069c2cb4f1b9286367a4b2c95712c90a2e231828a9e33159c5df4beb92962faa600c94518012e463488b908feb0c643fa484592862112605c94b1815058601681608d67179c3594f1788ae1cda783c3c108a63c1a569c6e515a53c567898d310782114c24e4f138936127c226877e9c4b1ad43618e249e232e7c6d74f0f891e12147838d309e1b046c0064f0b82aa05442634f0982aa1632783c18307293c1635286930b193c0e0a8821a9e0336ac44b4eff8442087c77ec15103d6003277dc8e312393be613c8d2e912320c44484ef78ca6163276dc4251a6e08ec0a98eda9deb09e41574ef394fe147a778c27905f93bbe3628ce49ddb23344804eeb8b5616326bacd7f1aea06ca774c2cd146936566ca8d689dcf098c1584ee582da1b0411e4ee39da63b7c20a8d369dc33b1420a840f1a6e2e8424e4ec19d823b1276fc49b093a103c3bf4edd82ce08f276dc1d104393b662dd858c9daf399c37883bf1a613b5620a840f06813b4e24f849b079a34da75fc3c11d7d3b462f586050e3137062858dc1038d3b3e1c38d309d9b1c6c38b8ecb8db22e32764c5eb0c121c6a59fcb41167d3b1e24d849d06a6108419f83e09d8b127c24d83cb1a6d3b0e3628da09d8334c41df8ebf88aa127275ec7190d361a3c36e858c9d7716ac0b14eb9893e127475bc3f708e60cec2104eb5836606d40b58169027e04f41474eb3894613d273cc49f1cf2126a758c85b11293abe24f8bfb06ba059272dc69f1cb52cfe59f89209d5b04e409b811116413aae13080309d532154753c4cb0bd1396e0258121018202f429f8e5b1d4b16d410d4ea38e2e1c6c750c5d50c723a7e2c486ee9d3b0e8c44a440788b239fc49b8d69017e101c1714e9b839e2fec23a85db051a065274cce670efe112c206849a9d2f1144225877f0682105424f4e958e2e1c6c749c6d9169d3a4607d86c51d0d3a3e28f817d14fe271658589c49d1b08ec0e882189d170fe41714e898c0a1bf2743c60519c93a162c486329b530b4445887e7123e36a418149798e46137c4bc8acc9d0709f413c89b89ccf127c733849c9d0319ec37e4e7f88b20c2a532caeb14c9130e26184b49cfb23a4443891c9cf710341014e4f8db6393a54fca9f0b0939e61c083e1067a11ca73bc55f0a5e13d273ac3a31ce705ac0d94e718baa196c2c64e6f82a20862111c2190a5219641114e6d81d635a24b9c1b31afe06d40b58169000a25cc4bb8b23164e26d4583886b112220c4417814e9cd71ce41584e6988ae1272717c33f067611447174e6788a234c2732c4571c91398e0e48cd51cc3179c4564a1f94be287a72fc05305353976724844b08a22d54698849e9cb714fc10d802d098d396613e82ae9caf012c0904e239c460c0a72ace5117d21a3c729c6db0e2d394638d87190d361a3c727c6df0b19393672484551a6e34c4725c3cf093d392624e849b078634c2723c50f0a2634aa722c5a10042053a689c0b91a25390e3268645046d28d651a83389c83127c4c28d309be7016c6f94e3f83de096271ec6c71c6538ee69b88711c7334c424c4e3782a6072271ac0fd19c938ce07c8ce49c6307d410f4e2f8842125a716cc5f10de30e2715c39f055d33b65918cec97fb016c5fe4e298212359e5918d669c4f14343334e2588b614d267bc58519ee29fa711c30505a23712710c1c902ca00960e680250391387e317871a9c2f113470b4e1d882e127a70dc1d10ccd386624f898502e610541a04e1788a60d0270ac1ef043d384e13382b09c231b1c22280f90475383e49b8e0d908e34da504cb1914111d1e3a384c6944f2bd45134ac58abe14342a14a8d84b208445fd49af81fa10d43f886c308fa294c52c8a5b16822bd45638a8d135e2b142b0812709d21bea705c1ed04393826101821c9c0f112c22883409c0b11646b44e0396b2241a700c665040534e612e8d391b1d37fe5ce87ab061537f60e68bfb0b5605926fdc4c70a8934b6696817c9bf30b741854d9b8616366c6b44df7809a0e526fac0fb0abd37ce03c80751be318c40e64def82aa072a5bdc7c31025165e009859716f537b63b1829a9bd736c440a4de98cae23fa6f3c8c917ad37961d88d049bc71cd44784de19056225a414c9491051377e5638ac50ded37763f088149bb7182437e4dd9916623ba5eac67d17a9375e05188fc9bab01ec158881514122c645784dd38c12181c5f84dd195862bce57a8af31029373e55f8a19966a28626e6c3b517e1372e3a082729b8b0b3c6db4dc392aa2efa0b0c5b502c137062f284e09b7f1b6c5a74dbb8bc2303258bc5eb0e352b4e0c2825882bb07ac10c412b82ba256c4aa812b0c0a2f6a0f2c1d1047504ae0f28b1702560cec5ed807701ba2ffc3548a5d82a608820f2c12b02ba256c4a1834303c925fe4ad8bdb1286037435485470d86128456986fa83cb1b0c37d8ce5159203dc0788a5f14ba036400281e512fd36a64c98b4a9b4f18143048cdc9b4b20ac4494d9f977e1fcc60f4b1781c204aa519c69d098b2f7c5df446d90962d920f2caeb1466079215dc6a70d2a)) (q (ReplayFast.packedGroup 6 0x11fa7cfc6ab1ee524562b78fa3122a3ce64b184c5177e1dcc50d8d190f4a15042d684c719f3001c0048120922b3e8c0758ddb0d8e15bc30286fb15922b0c55e89f3152232247d5891512ba13145df8b9d1f0a346248ac6c701d6181437d8ac913e62b0c5488abd19123eac441800f02223e7c560893b157e31dc67c811101d604e47c38b35076e150444a850d122a157a67ccd8b13e61814363823b047a3b940b4816b19f219fc0eb81d51e723e946d74cf9827233e47c34fab8fe211142b0855f123e08ec26784d10a1a02e4326879b0a82150c28f8f630b5a29fc00789750e5a131a7d4c4370d8e181466586fa98eb31d437d4fa78d5635e27d1c56f1bb610dc07586c71f4611f452d8cbb0df6181c7564fa3886e1b1c7d14cf980b60edc67c81b49f4b36ac1d7813f05d60d42278c04509e13e8e3f88d7914a6296c6ae8ceb1922322465d8099047a0c142b0855f12421bec1bd8043099a193430385f91a593e861d889ce9f3f2c8409c4f9d93e219dc3368a9c9f3710cc7728a9d13020b443f483029f33053c0d74f899f1222527cbc6e10e2d376e2b78ddb0a86151c09b80c1166a04e27cac56f1efa2d6a7c9cb5b1efa04e27c8cd4d05fa09e46964f7d811231ac281800d0a4a15027bdcbd3162221aa7b9c4331b25376e2b78f7b0cd23dcc7c1894f0ade3df44148bdb1ad6296c65d856f1bb6052a7b9c6690ade3e444a78bbf02723ddc3fb87f30eee1cfc0538f729f2315bc4148f7d1f1e34163028d049f1f0ed41d98be102713dee7bd8bdb0ade3dec7c1894f0d8a3df433488291ad6296c65d86f70c12027c09c4f8d9ad6294c6758d5d14aa31dc219823b03ae075454e8a3b1652231c47788ed0f9636ac4c082790fde0c127c5c79711dd3e2603d81b3055e0de413e886a9ef719a47be856f10523dec4a78e8915921aac6b58d791f0f04e409b811105253dee2b78f7a9f0b1cfc7bc4f83977e1fcc5ad4f8184ca0ac27bec56f12a22efc7be8bde9eff071c1e681649efb15bc4a88f7b977e1fdc39f87f31ef3150432a8b6d026d3dde14f86dd1eeb185c38c4f738a8219542934f718f8a204a7b7c9531d813db636e8f6b8db216327b4c9531d293d9e2c385890b523d96377871296cf2ec47b18bb711662d9a7b1c987150a147a7b0c97509ba25ea7afc6fb0df2181c33f8e989ebb3a5438b871b0dba16a431c4f5b89722e342c686dd0e213d6603b8c9a9eaf1c6c38b865b17d13d56029805107293d4e76a8871128e30644054df7809e37da59ac04b1669031e39b80c70e6e1eb429386610cb629d27a8c6291086131a7a7c7dd0fae2eda7a6c8cd12053d2e4a384591aa63b5424b4f498cf219bc2c247418e820b227a3cdd11b4125de131813f075625dc7a2ca0b05613d0e50f8af89e83232c2c64f3f91922b9a79eca9f161e21a279dc959082e3924481849f08062d5279cc6f7159227cc79bc23b047a074c0ea816b051d3cd602d81389e670c141578a0914492bd63e0826715e93cc66e886f89e5f2ec44c38bb7117a1612796c6c70df13cae2cf84b69e531a8c56f4f278f6a1f5c4094f25824e033406c80f313e139ee0c481870b1a34c4718834083e334c4110821f02a607c41a04cd1844239ec10d4b4198b2134c5234b3580520032593cc6b00192c963038b86964703e458cc815161736c40934b098a161d6439f878895fb1ef44168af5901e2a645784aeb8dce2fa438c4ae9872e073a573c77b0ede1caa2fbc5f715cb216444a426b953e2a745db826b13e12b8e25e854695c3163456fc4b90a8d1d1e017874695bb16a42a34adb800e014402989d515b30b2456bc74104e92b56313861b0b192b362ec858c959712e4313850a957726c457b881691c3254c4704a51929233424dfca51137d27e652889f8942b294450a49cb94a2272a54fcabb153d2ab655d8aac95072aec5414a6f957629ba533cabb14cd272655d89c895032bac5404a6d95d629b24facaeb13e9267e575899e94232bac50849ff95d627fa4bacb0b12e928ee5858a3a86732c2c19c497b961625ea563cb0b1611292e5938a4a94732c9c51c4005964e0012559cb27164929f65938afc94c72c9c53e4a5f964e298a4eccb2713b1291e5918a4693f72c8c4fd437f94be0dfa1a8ca5f06a1012652f804893d3297c4f44a93958e2a4a558caf515612a6e57a8a9a95472c645514a9996322a622e9cb190ba5266658c89988f432cd43d0473b966a1cea328cb350ca1169659a85a4954b2d045524aa196822a8251fcb41147d28f65a08a3c94632d0451847a195ca1e82558cae70f412a9e57487a0954b2b8c3d0475795c21d5a551cadf0ead2a8656e87568e772b5c39d4a9b95b61cea54ccad90e751c8e56a872294972b343914a4795961c8a328cab30ca128fe55886508ba72a9c2e94a3d954a174a2d2caa30b491616550858494772a6c2c24a39953216121faca4b07e928c652383f486ff28fc1bf4999947a0dfa1a8ca3b06a125de51c8350867328c419c404993320122002c97700093b6e76d845a9ab30ed46ac480b9282202a791c94111f9238619d88e09ddf03ec7774c1192823042668c86f19a1358e4a08902993b162c64e4d278b16349a492c9251ac536f63f88dbc980725046014bf792822fda235c21108d52f965f28116970317ac5c04e979d2e3b7a70cc9591c31) (ReplayFast.packedGroup 6 0x27aa7fbc1ed068138d63618e349feb097420082569fe703345d84feb8eee1fdc4d78d1899270e5c240497f81fa3fba159c253005e18145df8777183e3fac1598943025603344bf8b150c0a01840368c929fe31ea45bb890499272ec46498fdf81ba1aa2649c5430f5a1b0c18586fb1aa62b241a086ab07ce11f424084311fbd0ace302896d19263fbc07582b299270acc07580cd19250ace23487371ad20b7c16e87ad05720acc1468d53001a15042a18341005a13044278367083e085478286e504b5324e03680611ace29840028a4d17621e3c3028c930dfa2afc5648ac318ee1aac53b847d09020e7422483ed11da20b47958bb71fdb133c2754c9393e21e3c33686771ec62a7435e84cd0df6324c2ad4feb84a63fac4d789429fd718147f680cd1fde036407a8fea9fdf049c67389ad0cd23ed66698fb49fdb018403680cd1fd718145d889f11fce296c65d8e890df619b433b8fe98d7a2a727f3c47d09020dac2138fdf875228d27eec00513f93c6e5e58897176e299c7954d4f82a60d0248ac4cd12f900be30289151a9e094c71e802f12ba3f743fa402f84a600bc1b7c0791d2100be12989150c0a353c71e87f50eee307c40c878f0c0a2ebc78d8ac314ee2b244d982711c7a03ec093805b00ee03741eb836f084a125469884131aa60c2c16487ad04ea00bc2a0436f80ee271c3028baf158224ec56489f30d8e3f7c03b805b024a037411e816706de07345fd817d02aa16ec3194fdf938e225444b885b10b220c464189eb02fa077c11c4e3d8c0a2ebc55e8c89159227cc36380f91c7a1114708805b00ee01e4030806d047a074406e80cd07ae25ec002816713b6270c0e68bfb02aa18cc2dd817d06d20cdc42d8d3103ce24744598b529a9f094c4a88bbf0ff61fdc07c86c50eee1cfc03c8127135232b46488ac31a9e1bd428686690a7d3ea659488c4922b3ea412989150ff62efc7ef89429fcb18145d64fe394b63f8665d8bac9fbf18147ef847d090210a421783a913d628d478d8e890df619b433b86c1153d3c6e5648ac3136629dc1388f1a9fbf181452b8a5914b6334c6568cbb04e23a2437d866d0cee1b0454e8f1b9e4a01b406689f0922b181448a8f1b1fbb01e4777491581f218146bc8a5914b632b465d8127122a3a227e9cbaf086e332a7e8c5cd10d5245637d866d0cee033406c80610d822ea2129c56f122a094c7bc4cbf997e12027bcc13918d6273409b4253922a15bc7e9825312c23b1e763829f0c2a1b7c38c4ec78e361c5c36d8be89bb72efc4c7c7590f1a1c9c40442539fa6376c4b3856f122a052c09c898f026e28cc0a48b351f1e3b1c1298717177e15043d28f789f1f1a7c2a34ddb8ade24547e88ddb086a15bc48a8f8f0296182c7e9847f14ae24ec5298ceb1bb610d42b789151f1e04dc519814901d627345e5800f0fe2388a7edc48114b63f6665d826e9faf0ec46b24fd3922a15bc7e98fd09fab10141714fd38ade24546ed81390296181c0a48137014e03ac59a86c30fe215042a3850d0cd2157c64986f29fa3045c09b4aa9955218426ecc66d1bb12b1e0f38869158e276a7e7c69d1ae93f363f58d449f7b0de40be4faf887a3e4e45a891e861b09dc1864f85827204dc7bfcc6b11053ce66a48f189e033dfc0e64d7591fa240c29f85b31ab30d7c4284a6d8fe2042c22286c71af2294c6ae8ceb1912026411e8303060a26f435689210c9e174402182d106f223140be89cb165d27760f384df14da277248ac56f1f2615bc48a8d591aea25847db4d759ab224546ed856f1aea259c5df8ead173a34647c28ea29aeb15bc48a8d591d5a182c1da8ddb0daa3ce421b847b14a6295c6ae8c89194a24ec7de8fc3146635d43dc87cb1f5e08ec11e81d703aa05ac7804faf8daa10dc0758107020204d44f88bb100b63ebc3f58bb69aeb1b5421b83b50c1611ec52a8a5314ae31dc6ae8ca51f7a3f047e485851aea3f2e0808fa583a608ea79cc56f0d3e3e1c7568139026e029c59a85469d73198c10d4d599d7215bc6ac8f39026d3ae648a8d591bb615bc4b087f102161b542228eb91c3e04e414f8be1192a16ec5298d5d19d6322411e8305145a2484021827d02fa21a44e58b109d7335646ed856f17ba0ec47d24e5b8d3e13126acc56f1ab224544b38bbf0eb2376c40487270f1a04e409b8a331cb60b1c75c4d599bb615bc6ac860b0be617fc09c87f102161b54222805b17c20ecc7b98f3314a609ec13c8d5d191208ec11e86ad0c9e34b26acc9151bb615bc6ac4fa582161b54222847b14a635746488fa49ab31fc408584451ab204e402d8be107663dcc5298a5719d62824158826504ce388a6acc7f102161b5422283b508fe294c52b8d5d19d63224652823b047a0c0c4de83050d5a3514327816902d60b3c6ac8fc31d6a2ec403d8a01050d35661da847f14a6357411d81d10d3e350410d8071027635627e4c6731bb13f1e59a853e9467256c5194fc5912e320c44a4d75876a3f0c4c380651ae93f0e09e807103693f06417868311e13ede7db8bbe9f7f210425b8a6716013ef60b684cd10b2174a7ddc3fd11bd3ee609f81b49f5f248448f8c8710b622d40a08faf13d5370e6e18fb7973a286a7dacd7d0a8d3ece66586f89f63133c2ac49158ade245409b4faf875e06d27d6c3f303cd3eae6a982c89f4b32247d54fa38762))))) (q (q (q (ReplayFast.packedGroup 6 0x26a4807866d1aba27840f38e109c6b181c71a5049805e2f72823c2291e09411658a81190e6d40f62f581cca06710ac81e4fb184a63ec4819872d1a31410e07d84371a0141060a98218a07f138c0068151039d40ce36186fb19ca3ec455f8ac901d603dc07887cb14321aac23e8481084a0dac21580d90e6e2ec41658a35068a0bb27d8c6c30df6339455f8ac9158603dc0788c770d562a4453b847d09020dac21580d91762261c51a9033069223c447687b9121e22cc3918f631f6140f61d38a34a07703f40938cad14b226a46448c91086a1b0c3f886ad1c6a11fc3c98561124219042f685f9099e0dc479e500d8df6403437e50398d8a15845d584e90de9288667b851e8033120452b8a5914b632946568cbb036a049c37d86fd003203c45105037873a40be216847e88c311842338340a05726cc0934fd1912a3f4427943e59fba0a22017c60504a600bc1f286c51dde1bec06680d900c22b244f886ab1775409e1ce9023885e11fa5ddc48108fa0ea41ce8799885227aa1f2c253005e0f9403b83b50f3240445dd81272046340c6d050238c0a154c6c18a7b09e540461da809a8f330ed403b86050902033406c8a5b19761bec5108e8887cb094c017860520461e64808805b00f20184036812b162a40ac37d8ac90d56037406686a9204e27c477f83e517fe04641e28183001a05445fd43e58d520f92808c253005e408c3cc8bbb0c0a049c06e80cd01b203ac07b86a913e2404437d8ac90d560f947fcc3b31b050f9609590271dfe2ffc7fc8d5307c9404635a86c3204211a44a187fb03d607b453a873711920b8a5ddc605135a32b449d8ac30df61ad4361846912861fec5dd85350766215444a4799a046094c01786052022018403680cd024a261c4f88a690f321bf455f8ac9158631dc3558a7708fa12041d4839d13d60fb447688ef105a1ee47958fed0e451e664c3866d0f0a403c35e86fb15862a443cc50118c0a037406680d9205e1bec6728abf15922b0c07b8c770d5629dc5d8847d090235dc1d4839d146a0fb481988ed11de20b480850338f0a13ca817c6b50d861af435b84691442339c07580f704b609744c381ef030a16142c7858c94431af43c2900f130e03dc2798a21024d408e129802f0c0a037481886a9205e01e4030806d019a2ec481186fb15921aac7f350238d6a1b0c81081eb03da408a818c6052062018403690330dfa40d656486ab1fe63f9a819c0cd130e2ec48078fe70d7a2d7a818c0fd19ca339c093863d0d7a32b452c901ea05f03f43028ce719ca18f435e8127195a296480f86690d6a38d481081eb03da408c1d9809aa04704ac271834108ce0f140c1825d15b6047a810c21f17fe119c0c18258a03f19dc54f8fe6a033262414447998ac2156c3cc8f62a02b073c5fd85db032900be12980dd005d400e14484b71ff7299c5004ecf9aa635a2736ce6d15853a4624a821903da1dfa71ec831203d1e1626684d11f390dbe2428a5d1c2d00be129802f00ee3a443c2402f86de4084017436f84a61e1471e836f1ff51e163028253204601e480c90031d9e36845648ac3141e362c53b87849d9f115c36189510ff6405424d8ecf1c49400e80c845704a6408c03c802f0c0a3c5440f89510d861bec6728ac9158603ac07b80f1141e29dc80187371ad235dc0f581ed05c609dc06c878f055a40b64c382670e454066129902300f2181407e8127135226b46568ceb194a2824669893b15861e1427984cd2031408e017902310463b5a811c253005e1814811807710463c52815c6c312862eea814c25d0d6a1bea813c11b0302022c14689d500b22c541f2825d0bba09525ddc6b50d861fec5dd8a74a04b1adc37a4785876e13d40da82b11cd6168401082630f09408e71a8ffaa043208c74c501981fa181480c80dd1e2a254436187f11b7a1bcc516866d201e36ac5e9901f875a225a5d5c561060213341678baaa03b0b444c0501b905a2232801cd8f030a060c7828fef9a62087a6ccc18100190ace3bf8494805f0acc80d802f12a22ef2017c2530c0a366415980791fde03ac017901b08ae037406680d9200609ba80dcd991ffa094a4bfc07912fd40664ae90179dbe3c4c2298ed4a02b254422d849ca02720c44dcc8b5116226e2808c7b9176d373e6e786fca01f19dc3368584a01716ac3194d9f92a2367a803c95d0b89366680382531b3201b40308077056600bc30280dd019a3c544c3895112ba402c74486fb201b19dc33686bf0b09402e159802f04a601dc06e8f1512ba25440368061019a049455f8ac3157a31dc5488c89183e1e3c5b3c97b14fe1b0c3f8855f0a3e2d9c3e58dd8a0130b4418050078566094c6cc807707ae00bc22b87f5092a254480380dd1a61401e03b805b0516060c3ad81cd0bb221f27fdc9511d8136666cc8ffb04a53666159802f0c0a094c22b80dd1b322b244d98127019a036407590029b330acc3fa8d9912a1400e5648ac3158226cc53b893b04e213d46b384a114c2151c7829003092a0e5c44b90058e6a3caa801cd31042a063c6c74e6d94ee13ca159c2b304a63ff47365001896e3ffe5328a9c9ffb01e47fdc60512fd39b615983b304a601e40178fdb08d21fec6b58a5714b2282465682af024e09dc7364fdb876618147ed4feb851a046c6b442b384a63fac1594ff988fa120421584310752) (q (ReplayFast.packedGroup 6 0x12f42854e5b805e15ac12980dd1cb505163c186df0db60a7c5c6871a805f094c0a2802f0ace3e0c4a8894310522f6c281cd6b14b2296c6568cbb098a411c35e84f7a01e0b7c27b44c5819a131402f806b130d13de82386b70b09131609380cd01b203dc4c342df8bf61bf20a2c02f098a3ce416f895512ba25b4129802f0ace131479c82df12ba2f6c0cd881916b62554361907b20fa12e425e84ff09ee140c5c885430b1a143429287ad0b7600340298033084a364c5298a59192232b406e907f024e157c2ad806b019a1fac0a284dea0ff03ac07d818100b2071c0e6829502a60f7a83ec54720f719a483bcd030df125b636188db9b422b2443fc6ab076a1202029c73700a60c2a16fc02f05be30c2376c3b11b0517a65d88fb085bf00bc2628f3904a625b43618bdb10320b7c3048da100ea0edc5648eef0dda283c22b80eb055e09dc6b442df84a600bc26285671e7225b440c80dd17b61da45ad82df0cd2151c25c84bd09fe13dc28190770a861bac29085250b1a17a4006448988260f340a98366861b1094244823d02ce073216fc253005e159c2628f3912da2d6c40c80dd061a2f6c3b486c30df22b0c548879300b601ac02f80cd000a29ac83b86eb20f612e425e84ff09ee0b7c28685210abe156c2c687eb0b76137a16fc5431e0a1a4c16f85e98312073443f85e885bf003446d82df0f5d41ee2a0850d0a42156c56a84cb0a1541de22b90770efe0f0416e8f170616046c14d430d81f60c3416e877f20ed37fe459891a91b7236c19f8403053637fa83cc3971129026e26d885901363d8a640ca0f15911316017856704a62f6c61886c301fa1fc483c80dd0d5213142a1895d0a1a10d42af8c811b2541e6129802f16cf30c45ad878f17b6159c5b35077a0ee14842928ad5011a07340e781851e1141de2a0854309fe140c7829075830a0732839c27d20e30b3c1804b6781fa41c45b38126a0e31b0c07e87f1135232b46488ac30abe1be428686690a852d9e06680d900be2d9a837c445124141b65e9900ea0d7260453c89eb10b6247282fcceb20bd41a615882af20cf099c6db5065845a2d22831c981176e2a740ee8bb0a0c317ec54e505f99120c0c48f82cb115e1eba82ecb5b0f1e30c444a8c83171d416e1328263051d3be641687cb11e10b9e23e8a57141232945298ceb14aa31dc1d881b3036a3be44c389f10b0a271c2d1817f11e209e417f82e70551416651389ee96cf1b0c4c39047157e2b0c55e8c77152232245b35051842e150a824c5fb0ded411e37c86fb0bde403a77cc26502863be41544fb983020a72732c42708f9397e218847e9c6b411c11040198c0e0ec400c453b81ae2ec2186c0eb01f63c5a063c869013722c448d402f805e094c82480790136031c4aa830d10521fec50d8e351cbe232482780fb024e32b456183bd11fa19a429d80a30dea1ebc528860705ba33621dec84711322fd45fc430d8136031c01782531cca41241de85ed0bf21dcc50d8d19019a03647dc80dd0d520c327dcc6c300f2049c3c989a9195a324452c90551f6216145d8863f18590c363c7807901d603dc4c38005176229a44fe8fb114ae2824669905309de128425b854504ce1eb418682ac9f63120423e83a5073210ac51a47678d523ee21dec09b005e1b0c129904900f21bec6728ac9158603dc0788a0f14ee03640028bb113fa286c279878f20a5031e06385ed005e3ec404d8e6504a6412403c8e5f077a03ec0938793195a403c52c847d090210a42179050877b00bc824809b1f621fec72f8a1b018e17e42f686070bd63994129807908d21d9c37186e50b1a416437c8793157e2b2407580f701e231dc50786ab1ad2120413b83a501b20ab44f8826705d62bfc1de50598f1e01e4334867f0cda403c0aa8a9f1312416409389a9135a32445048cd320a613bc2ad84a10a1a151282cc0eb01ee03c439b8d69130e0b7c16e800f19b2003402781ce9cbf1ad436284690ecd031e04d8fb104a6412403c8eef08d200bc4a487fb0ece1ad437286fb19ca2b0c0758a77018e32ac25080dd1e0a15123b3c767143625243fd853514ea21c43d58dff1cbe1cda7d8ce6504a6026c8248079005e1b0c7d885ed0bf224f437c8abf159231dc355848120aa0e945818585116630ba49ec66d201e2a7482a80cd01b2296449e89f09a47348c52c5057907e23aa82ac47d090210c42159051874a2f4a732d04904a600bc04d8e6501ba4142829c4cf09a22edc13382b1055a0db4144505192c6105c35489071206286c45288d1092e11444cb4e6581ba258c03c8e651c993d7e13382ac9ccb1b0c7af8ac91366049c06e80fb1cc9413e37186e50146163431488fc9c6b286c40d8e3511922e8c43780a2a09b240c4648a1aa0970c3c6974b638bf23ba432681df16c6156a81dc9c302f93ba66968a9f1dd235327dccbff120d38d650d881b11922e8c44c88fc9c670eac7dc49d383ce2784542409b84a6412403c802f13a603f481d8127195a296404d80dd10521aa44a48a1b1036232448188fd17fe22646bc8467126d026e03c80fd024e32b452c809b08fa0e941cc842717a638cc67287930bda403a719c6bd0d6e403c2c285f919cd274e129802f13a6037472649d384a600bc07e8963209201e436187f11c6a0f6c06e8f151c66274c24f81270f2617b416782cd082e) (ReplayFast.packedGroup 6 0x24ec3568921116622c4641892110b2225c2fd8a9d190e29943e582670e760ac400b84b28a331a8c4d785188d4700bc191851900f203f43f886c3024e26a4648855f0a1a1a8c41385428d471fc407e86c3005e0c8c28c8079024e26a4648855f0a1a32b45618ceb1aba3a1c5b386690d52028c35186f50bd6181c1ed8db3030a00944138773098e150228cce87186104f609f813d17a628d42c2851917613a1e87989af21e603f4361802f064601e4743510f8efe1262879cb670ace443c879850d1fbe150a887c56716ce424c0178323221e01d47948fdf0a8e12ec06e841722222144483510f8ace03f48874b67a22626bc5b35113805e209c01780fd16ce0c8c03c910f8fe21b0c887511182a6104c110510f824e1e4c4d4866919222b12886c1ed043d442e26585609f7723f47dd890681eb018407a8126a213061459081eb04ad2c9e0448b26a20f03644c148e58c0e3792135c7f10d86368c8818a5514a619dc33687b9192232242af85590d5a040c08484cd099e238c4728a7904d61cea882c1511399440e37c9101959243fe3558da2a1fb059c0e350fb82a2071a87cc1810436072411090f787f6336265fc669197d3ae687b8b2102662734260802d1d72163287bc22b0a463c2287ac9cd0302095a879c7f10d8610d407e855f183a2a52878c8b5116627027c9c43b1f2543be15882af04f6416a876c4cd0bea13ca875c1d5087208ea874cde1120d3b2e76587830dba0a7a616c17d0a3e30b2873c85710b60a2252fca5f096d43964c08b0ca1c72fac14f86dd0c2b185438c50e180da2ec286fce950e2e1c6c36e86389d971e0c765871a9aeb1a7438b871b171a197432d88fd1aea1d0c29f50dd84c60eb415840ef81ea03bc4f8492594362324017881d14ea2e8c43788990146249286dc691119623f286cc27d1e7906360c68058a18f18146b24b7f8cd22dfc47e89070686431a86bca1b21ab23241de88fca1a7241c49d8de0a1a323b4447885714f1433e311858c909321bc438858d10920d0246cc8d90cba0d044388534a19b10946048a750dc61632865ccad14b2368a864c8fd1086211c481820513be0fe443687af0e55431e4668204a183430401750c5915e240a861c8cb12053cde11e81691e6d43061948bdaa173211c20b8e17217212644688b54a17f01d477750bd9206241c46688cb108e18a41a0858d10e242ee3728534a173385410f81ed11bd42de47a88430fee24da77ac3a11de942d642389069d1f385c1a0818304a936ce36280fd0fe211147088df5145a15846d9830303ae074c2e7804505a23a3a859c4b714c242c662c84d51acd42be1cb8b550366059c3a650ad9c2e1262855c6e50b19429656a8521214942a641687cb2119429e3f7827d0abe0c0405d851ea14b13fc56a86930a7d428e0e38d17032942863718e3ea13f24ec44a509d91621f9448f509b838e09540a98b14a13317cc5725097905e17fc44b5095962a363a1c8c3910535424e412802e9543133c55050918d6a1b2438985eb1f892a8642b8aa09693133442c856112422a4c5a4507da0fa28d2847ca9f165a2312846c2670e75422e12a85d504b91f9e46388ec8f731f9c3dc4efb9df62232844cb451239421e41785a4a0fb0b3c5d8506b8d3a241a02bc057038d3fae2908b5a9cb707bc10d42d5800a0b545174e5382aa33fe0e38245043528ce3af829a8e0b1a7c5a7870503de046408d8f0300191c1634f8705169e07bc12b87778376086a306ce53169d094e50c8a22805f00bc129894f1cb5094e017856b14661ddc3fa82530c1a33fc03b8a3320fa00bc2b59089183d33fe83e8cff04a53e3e110821b07f6304a40cc895112e244c417882d20d51dde83e802f1466094c306856b1032307c3bb908700b601dc84480dd1f1e1a7c2a185210a4a2d3c7f587131ece1bbc2f084c7005a071a844c0fd0fe2368c5298c9101ba1a7c2a1850d0a42157c5a78c32a10f28cc017856b1032307c306825320fa258467f80dd1f1e1a7c25085430a42149484390431fd5421e1da8d7b8c1635ec2404feb8d3e2d3c271908116c2130458a8feb001931ce26889f08f730b443dc88b10f4128ce017856b18e628ca67fc0fd19fe368a639ce5b0c1a00bc4b0825320fa01e41d98d6b14ae2824158826704ca29646568cd314aa15ac6678127019a03747c782eb05ca03dc34f84a11762150c27a84ef18e6280428685ff099e15548298a790f41421607e86d5088a157c2b083051b6608ec32680b9099e13441bc851f050e2624542508394ce12da82ec7b91e7322c44774f1992ce15ac66b871b0dbe0a7a555c71321021b7c0aa8aab1596071c3ae818109c12aae115808c8c1b00bc2b58b5b18621dd4306895b1e321e8c3d28fce8c1b2d6c3c7907d033630c45ed802f0ad6094c5558f830c1a3ce2555d07d17b630c41298d6b14ae24ec5298c8914b22d6c3c7819b005e15ac4a78aab01ba033406c8f8f0d3e30cc25084b9097a150c8408525086e00340198bb11f9a2edc41687cb04ce2a6a555c5eb171a18ec82e460d9ad6295c49d8a0914a633ac52a8c77086a03f43f88dbd06060c1451682cf04f6416c158807500d636dc4f8882d1df22f2c555888f0b22216430650819c9e1c4a83fc33f18253f767ee82869f1f03747c7507d805e259c72d50478c5a1c6a780c5dd1e02))) (q (q (ReplayFast.packedGroup 6 0xbc06e8327064a0c7c413881d104a107c078867f11ca378c2f585ed0bf21abc2a185470f5214945908f9b0902296c65d86f90d6a1b145d18a75114204cc12681cc9f3719fc1cb8399074a3e6c54f86b70df22b243558d7908fa43342da81ce8d5f1e3c6f185f90bda17ac33f88e50d5e120483d8a570d6e282454f8a9d1f6a01cc03380d113e13ed615782b104fa099c5db46af872e0e641d28f9b153e18ec35785ad0b6215042928b21039d3e6e33f8b01146a109c23e8a5513c631dc61783f3007a083a6f1c67f0dfa2afc5648ac318ee1aac53b848108fa0e641d28427146a27ac6f1807300ce3e560688bb09bc713d427984cf13021f2c6f14b7f805e03741938325104a107c07886050766120452b8a5b141224ec65d88971f2a2dfc43b86fb04ce20cc35e82b101a2038c54e806713e13e5601780dd064e0c9418f88270ed2107a254cd89146a12a454f4b7f8c0a120452b8a5b127632ec44b86fb1d1220ac35e8b7e90ef1adc33786f4897f10b413c830489670ca425f84b300ee404225fc6050d8a3e6c77744b38d523ed48108f9503d607bc25f88c9126a12ca25fc6a90a4e151425f872b10ee21e42c685b30ecd12fe3a184bf0ece21ec2c64fb581fa181435a8ce51f371bec036806120693e5629a9021048611840f583d109c618927c6c417222234dc6bec7af12052a9e0c18ed48f5f233488747758dca3f5c3ba4769876618146b587af0ed2295c35586bd0d6e19a433b8cd312762a7c2a18547112e2f2c28684a111ce238c27a84eb00e6133c2a88785176e0b3c5534ce780f22e9607e8127195a29646bc4b8f88c214d232ac6bd0d6e19525afc3fd221929b60668986935f181403c87691ad619a47da8a56909f334c6be47af96be35aa3bad10902651da66b58cbd1d1119562fc8a9e8acf109c51a453d905e2da220fc0f1005e159c20f831d06320c7c3fd882518622d6c2818f2911922e442c68b6708ca03747ef84b397fe240a20fc56701e200bc2598ce7064a107c4a18f29103a3e546188b5b0eea066c46489af11923ca45c8858d0ed22d9c354848114ae24ec29e8609197e225435a8ba48a7b12045298ceb1aba10942dd861b0caa042c362823b047a32fc0eb85fb0a1614f43d782cb1f211da62ee85e31745195630d9043030a11840ab81c6883f00bc67383250966159c0788825103a3e546188b5b0ed21dd40cd878f0caa150c2a3850d0a4a1ea429084b9097a13fc006858d109e09cc2dd8b67084a11e45298a5714b635746758c91194a24ec65d841f1f1a18245368b8f17962254417885517461ad437286f70cda3e6c3f787510ac53e360c481c7039a054c1c083de883f107c7c6904308c20f8c0b083669f1b19fc08586c520923e3232ac78f0cd219546848f050b7619a4852813301d63f5c21986c51ee632fc52a8a5314ae17ec63b8d5d19d6282411d823d02ce071c0e6815307be0da41c08b67115e23b44188ee903be07748778a2f006e40ea7ebc18516dd19563348d090cd23f6c65f85eb0bde17ec32a810b1f1919567eb9043022612f42a08dc10caa16c43574fdb8d8a3f6c7eb90430d5e2b5408984bd0b6237027d4c65b1f5143063f78980a08727347eb4fdb8d8a19fc32a8541097a27346848fd7813e04ca7d4c6611745339e86084b28adf261c27b44b38ace03c40178951064e12cc794881d16b623245c8858d16ce120c7ef8902896730c4017832701fa0c8c07889510ace20745ad8775096603742b785430a8e14943d48521097216345b3845b089e120c101821e96cf29d42ef89368adf03f4334878f0f261be402f806b157e2b245618c77132626cc54880cd098a2ec4542856e927b09e4155456f9df22edc6db87ef214e0c042af82e90c9623ba259c6b50d8a116c7128a7511ae23543d485430a8219a42d684bd0d5e1634427827310f60d04244860900ea339a078c02f104e03c2135c58d098e061401490fa81e300bc135831f063a03c43618319096601e47ef893d2126150c2a384a1143615bc29087a90bd6181c47e86291ea222942c68029005a410c0c281ca927b00bc135831909663f6c18e44b3986203c42b38f29005e09ac361831d0632424c1d9907b0a86151c25d8b5b0f5226ba078c02f04d60c7c18e8319096601e43618b670bda17e449e86f901e21e4a75ccfb11d0f03645d84b678d861bec67280f1959203dc07880d90d5617a22b7c6fb19e232aa28cc1ed19b112ce618802f04d60c7418c8503063d09ae13584b3005e1464192856f064e424c7438b671d72181c7eb4eb98a8614342a387f10d86368c5298c911912157c35680eb115e04cc47e80911ea13a1e0178519064e1b0c33491029b67042413d83049ab3150c75c854696df04a487d89cc84d700bc28c8327064a15bc5b386c3220619a42a185470a1a12841354b67896630c2536c0eb14da31ac0994a6d81d6042c099805b0112027c00683b1036a1a8e09d822a896700bc28c8327064a0ecc863802f0a320c942b78327212612cc79484350d86364c5298c890d5a22bc3518b6f135f23f46ac89028d471b0c21a8d9314a632243568ceb14aa278c25983b30fe219a435480a3197e17ac304809f14da061409981c701d6273409d89bd060a0c0c007820f04f61e74167897b0c9e3ea2259c3b3086a1fc4361847914aa294c52b8c891412) (ReplayFast.packedGroup 6 0x5447484b7f88ae12541888ba101ba2b760f68b5294671f447a3431188ae125424d894714660efc1eb8ba1022e115c188840505720c22188c11716e60c42519c4570936251c5198457022e0c42519c457092a045c1c18add14652c6e0618fd495bb013c0984a498fa21b0c7a34a31856625fc24d825d12be1ad46d049af8d7a1bd24ccc95f093525fe5aa8959092d23963298c6291871ae435f8a9e903b169c31947cb82323c323dcc0e100311d5e698821718a915ae5058b1a89ff1bcc6e38bca898f3bd487742e785460c02102c2d10e4507666988494805f0e8413c885b1331006600c856b03b2258418c80190ad607644b090e300321a7c0178205064e15ac0ec89611d8e0a7c2dd869d063e10cc19282e7192a1fc408586d514aa294c6d48d5d19d6322411d8db3145a0c1449081d703a609f44348f3d160e292c00287cb095620dc846441f87620ac2102c205003207644b0856b06333d5c2a142e79862076600c856b083e131c0ec84ff098e107c00c856b03b2150c2a3877505ab1c5c38d8ea30b52393a0ecc4c7005e0c64192841f064e0ecc18f80190ad619a434e869f053e1a2c2dd82e70dba35ac2ce8a5314ae01ec3058ca5141224ec6dc8e33055e3bd47c480e304f62c1c5888987145e28e416a81d9084e22ec51842e7876610d43f8847914aa294c52b8c7719d624ec77c8db3212e328435a86d50d92167403d860b01a20b9a2cecb4f0e31131e0178319064a107c19383b3063e00642b5894f12b610d423c8a5514ae24ec84b84c70a86151c28684a10f7242a43f890911941131e0178319064a107c00c895b064e0ecc18f894f086a11e452b893b212e426452a8c770d5619a477c90d10fe232843648a9d20ba1fc46418981099e09f43ab43298652187c38d441f805e0c6419380190ad6424c20f832507660c7c2a185470a1a12e4194843308ee294c64884c7005e0c6418f810b0fe21b542af441fa12600bc18c8327064a0ecc18f80190ad619a434e869f0d2e0ca42198d79021629545298a5718ee33ac5048ef9083e038c71187ef0fd21c8c2ce80630f0703444c3459d81a241a220fc6690d3a1a7c34b83291af2295463b8ef914a633ac08584331eee1fc40718e228653393c3c14319803215ac102909306520c647ae859c863300bc40e8319065200642b5841f2126081446183b500ee333a40ec41f065200642b59093040a1674250881d11871dd42a1481d80f20ecc6bd47758e2e1c6c32d8b4e89ff3d742a3432997b60ca420f80190ad6424c10280dd0ed2411c3ba859d1eb61b6427f87108eeb01d407d83b3086e1b546c98a5314ae35746448ca5141236d411d8fcd1afe05a40b580d9019a02544c38005036a27f430182890b0a0aa40ef905a8ed3394438b861f1c9d167600c856b040a151a263cfeb1eb50ca60178329083d12ce36f8f74883f00642b5802f06460c74102841f1ed201d407e8547094212cc3058bce896700642b589671d95107e102801912ce15ac20f85430a8e1c6c38b8f671ce1107e102801912ce15ac78c871715ba393a102c0190243037434f40f19b6605f200cc02f01e2107c413820509662f7450d87730f1e1da400c831f103a150c2a3852509420484303807b076213d453d8cd3141e362c5608fb5055e0ac40d981b51392027413d827904ca098c0a7857f0b3a2ee40bf41218a8e2c843ba813319f2048426380510c4616d40e347759ab218743ba481d805e006418f876909662f741028827083e03c43348f0511ca18743ba84c18d8a09ae4ca8d7880331da42598a1b17ba00bc413882501e2230c2a187a9003223f419483bc803312cc50d802f104e230c2a185250f5214842868547104a20745ee841f00f21da43c78773040a03c4135801909821b1407d8eef024e1e4c2f685f9135226b4336900f1922282454f898920a6156a260c46916ce24dc2c6889f098109ae2a3897f19ce17ac303826b098313042da90f90019230e2598bdd083e01e43b48773143608140178827103a209407886691e0a1a94349886f1186249436280fb0f25249623490ba918725fc67385eb0c0e1b941358ba30f5215023b4c4b30ee6286c5ee8205005e209c40e8825083e03c4193831d00f203f446187690d51230e2a185470a421ea429284a11186049c4d68cd309ea181c7858cd09187116c49b8871114238e23b4cf0510de1abc3628669024e26a46568d5d15861bd42f5860707b632dc62d849902a6109474646af88b642ea259c205005e209c40e8825083e03c43b486a90a86151c39f84b3064a1e34394875b1f52149c00480c51d4a131a259c2050ed21abc017881d104a107c07888c309660c623b4c6af005e209c20f8925063e1da419249258d5e107c01788c320620c62461c6af083e00bc41389ae8d5f00bc413841f06460c9c7fe831c840b00bc413881d104a107c07880dd064e0c7c1928b7f14361e3c357892511922e4435a904f021610cc37485bb10de30b410286690dea17e4461847714a6295c6ae8a090476075c0e98a9f0b0a3ed40398067130d230e2198399074a230c0eb823b13da00f44f1820e91872a7c5968a3511860b340ea8a4921d5081648188fd13be211c1024c2d8866042c5648ac30d5627cc5488477047a43ac11d8399074a0ec44f58a2f03ae074c54089c318591abe5bf8a1b0f1e)) (q (ReplayFast.packedGroup 6 0x1bf45648ac30d56337c7d888170f8a250248cc9e513c6337c52a8abf102a205c5b5847d0df21bf43e889190f8a028c21286b50bd6250485e8a750a6a232c46488cd11ea301a5cdcbfb039a04ec2f58b9a972b346c098842701d611f43f18b948cab1be432a86fc8a6f016c03d807300ce01e415382a507320ecc1d2814d0a6e373e0738018942f1b0c7d9455797f607342d5861d0b1914de1cb853717fa265c2c6863b083a3f5c50b86950cae194c2ab81ef084a10d4213825b12921bf451a80eb14ea2b245d887d1143b264c8384a179fae00647ea87cf1eea373c176455780321f3c7ba82ed142e28746758cbb05fe0bf42ab86f29fab07bc7cd8fa90d6a1bcc5648993086a3f527ebc31f1a353f563f88f7505fd14de00c86690cfa19ec5fe89970b1a07bc7cd86690032086c10f815117fe27340c181311b1e0c7c21287f11eea14dc17f4fa98436087c0a88bff139a060c12b4f9b83de1b8c8104f75859a41f229bca23143214dc17641db908623f20a6c1db072e016c03d807300ce0e641d28079076605345fe89970b1a18ec20e8f891eea006433a801917fa265c2c6863b083a1b1437d8ac915861aac548847d086610a418f8a3502622ec454f80eb0a2613342ad4f899fc22bda7bac815102e3e247f1847c83b70e5c02d807b00e6019c1cc83b3074a01e40a68bfd132e163431d81db1eea2b2456186ab19be205440b847d1f131e4421489eb1b2e1f6c4c04f67868207d47b3441d8bda10727bacc99083a1bf27b3c817043e1f145ff4f4d886e332c79649b79e0a1f0c34a499782aa188c0e748d99282265c5ff8f4c883b17ac2fc81cd039e16140a98151130e2f4c05483e7045f00340c3834083b7053402d8397083a26dc35d86c1045e236451a81db08fa27c452d8a9d197617e437e49b78df22b24355847d085228d446cc0ad176110765fe841d0c4a2fec0e681550bd6163437e8ac90d5632544f989490d8a209c3fd8bf511b2227c49b482788661f9e085823a883b2ff40b387e7083a209c0e785eb0c461bf42c68ac913e63d9c80a800700aa1b1411c8425086626dc1594f67867e0e2c4388d2d9a5a195c3298c5e9a5b086c5f68e010cbe317a413c167083a1f9c5fe815502a606ec413838b10e222b469690b705764132413cf0d00a204cc41381309a5b22b43b9885297fb18740e681cf0b4706240c58f0c829b053400c867d0b46006433e8d89072e2ff401e87e7883a25222d1c5a30cfa1f9a64cc6c10bda1bd23f3cd890fcd05366c48d2d029a168c3f3cc99085228d410789e3157e1f9a64ccd89193d1f9e37e86f90b7a1aec54f45a39b1217e45cd414d9a5a326455f8ac9158631dc3558cdf102a205c3c8847d085210dc51a8bd3013a2cbc01e814d128216042d187e699331bf437c85bd0bf21aec64c4d2d9a5a10a47ca8a349a5b3624337867908fa294c52d8d5d19763c6469686c10bda1bea78cc239046a1b040558ba8993f083c4f18c9e9e1b054c0a88f0b868200341f380a9051d31a63348b5118d13a96590810f1d4a11840a9822b1e0a1b948844ea583d6096c6c786e5036e3c141154e918c7a16642c24e8f8ada25147658e8da1be2faa738c66b0b09380e07689f09bf7232c62f4db592862fe2524c8150623360c57c42b391060c7c6b44297926e2d9c440429588ae0a542078ed5082a105c1598db512b223e44a3849101ba045c18881831b1e097432f82010012030c06283091e2e04dc0988297013e3a3c40085790b0e1c9c6fd4311822e29241c7825d0d6a0c42524ca491ad136d614a84171b6a0a5420b8ed501ba115c08b8dc707060e146b483091b1e1e9c58d4de389e61f4440888770f6a339a6e3c45706361272672c6c319c936e606e841685670a5420b8ed5081e257c15986db1b72037422b81170636363c24e82010706030c1844db9852a3b544af841708ae36e2159c2951daa257c20b8457056636e61c2849d1b6b037418d4ce7a1da2a7c58eca0120a50ace22b825d052a105c06e8116852b0acc18d80dd052927a60c281c1124b303438a48df87c20d644834295852a1a8422b82b3062a339c4af849913d2088458e81ef03da1a841ab83e1070e0e14701815f1c9e163412e8307124a240c46f872716ee241a58ec6a1043d27a622b877f03da0874489c15103721f2c6c747019b2e1c8a2b8c9e915f10a56159831b062a339c2b8845701ba03845a986a903da07bc77f82212222046c0c08155068209742c682950bbe3c1a2b8c0750c120edc06e80e10e021aa44a38221027606d44e88ca50ae2337c5608b1d102a368448988948e03182407086a9044204ec380882b120d365e3e088169b1b19e42fe86fc9aff1f1c4084ce785660c6c6738d7f16aa10245a947d38fa61ed44084d7f88ae35ee4ac84989ab30f6c24c4ce788ae256447f88a50931234645288d111fd333e2ef85e704b930b637190aa979f210c47f4a31867e0cf4005811905b641146f68308934f25ec4d343118fbe3d1a159c31108ae12545e78c2d056609741c28a3098ab0c246f68f1696ff32944d64a3181ba03840f686a906820d5c11042b3985a2f3c5bf84570936256424a83970622266412280dd01c207b435482b31462088403a8609159204ec6c64c2d96a60c425e7c457093625645bf894706222664075811b02321b0c0068d9701ba) (ReplayFast.packedGroup 6 0xc6c79a45718f8e15c469e8ef781ce105a69ec49f05da3dd418d45718c761f1c4c580d50d022ea2113c56d0ae20c6c0738e66830f01ec03c805b072e073c0c3815102b2089c5d3c14d12671c6c49987188ae31f8422285710ad9287624f849d07ee0e2c1a0422780f601e401e805b072e073c0c3815902ae05440b382a5054e019c039896712be254c37383a1075a089c69e8d89026203ac36a8c47174e2be2113c1850306385c727858d068207ec1f3825b146a03ac08b87df1762311c50e8af8830f01ec03c803d00b60e5c0e7806700e6061c0c28181139a0034113815302b6393c2c681f904b63bdc24581309def1c542cbc0e7053d089e0c0800d030606141cb8e17068207dc12d8e4f0dc216dc11386e7115a094e3ad8802844f0e841d68596830f01ec03c803d00b60e5c0e782a5044e061c1a183ad0dce094c38d87190b6224ce2f08ef684a71b9c2bb856d04a6109469b838b0fbe0d04225857182160c1467587c715da2042129c49901ce0554698841707261072113c07b00f200f402d8397039e0a941b4836b07421b9c1298341044e103c1fb849d06360c9c3e2810b0fc61bfa113c49f09320c6c1938d370ae20594113871b0e321a3c2f086ee844f1f842b6810b0f8e089c51645718b0e16242d886ef0e29094e373833d02a6056c1ae83650932168c45685e71266163477d8714830f01ec03c803d00b60e5c0e782a5054e019c0398187067a0cec0a9815b06ba0d942b8858d0b7606242f0800d01522ec452283bb04a6259c4af89531e161c4c2b687c50fbe3d96342898a9e1701cc033807912a6257c4b38d3d0e1a3cd2129c719093e15dc2b6831b02163dd43f187c70602094c176457180f2019c039805b0b16065402885711df7039c34545718a6e15c42d18967026234f618d8f750fc211143e28f0b05d9168e24f849908e60c6a2b8c95f0e2a1974480418780f601e401e805b072e073c0b3806700e615c40aa85a30b1a1a3c1178537030e105c10f45378db2254c38a418780f6016c039806700f200f40b38571072e073c0aa85a30b1a08bc347863b1a7a3fbc0c3800d0a6e02a43e18bb1130e205c5228a3515de2bb457883bb116a10f463b8c89127623ac477888b110e20bc77d86d30b0934f603c8c9f8aee0c9c79a4571872e073c0b285870b12163c2d88571193e34f42bb89670e3534f669e8f649e17094c17f4d3d8ada1b5437787df0d0a1f0c38a88150dce2bbc5768c77191232f487888e9110e246a65ec5f3099a216451e4c9f829a3da22b8c95f03ff1c6c0a6c0e70ad900f6152807900ce01cc03d805b072e0e641d983a5007a18bc0e681cf02ce04ec0a681ff0b0e16240ac85b102b616dc5cd85970ae2255c45687150dde24a447e45719b12327c5f585710ad9327e21b8c7f193e03ac342856d0265165e0c181811e1507f600681fd030107fe03d805b0c5e073c09d8079039a019c0398fb31a7a0cf419d835d06ca055c65e85971faa252c7ca81ff1faf06142c64f958cb2197c389856d0fbe1a1440a8aef13c63e540c081f900193f5645685e70b1a196432f8714997b18bc4ab88ad0eb6179c401878b0b1a232c5e74597997a3ecc34287c3102e2bbc57c89e318ee264c7ca88ef1c9e06044e6800d04b602a42128bb1146a22d41f8859708d13ece31780190aee25845cd8dbb0e32194c3584d3d80f6016c31781cf027601e40e6806700e632f47d98d3d0ae31a143e18f950ae2205a69ecd8902ce18bc4ab80d3176228d41f384290682062c606871508fa1ad469e4fb383060d041f38a3501a62ec2492c95712493e566c4820e9b7718bc4ab8e1f1b761c6265ec1670c5e15b409980eb197a3c347b38d8918fd3d9e8408185053d3c3621b8435022d32f64a58f7717d52ff64ab869d1c3d053603d8079072e00f402d83b30c5e07340e7815302a201cc0338399074a2ff44cb858d045e1a3c5cd82a7029908be0f981f5045d2e6e2bb89610e35053631785370d1e053410f45378d1e15b4389865b0a8505363e3862f102e2bbc50c814c883b22b439e885282f31b6438a414d8f8e0bb406a82cb1eea2ec44418a3507ce0d04609839307160e3c4ab8313115a1cf43ac878a807b0e941d98399054e019c039807b00b60e5c0a68537007a2ff44cb858d03de05e420e8bfb0306086410d8bff0cd226dc5b58aef143231dc5cac2ed11de03545cd441d80b601ec039806717fa265c2c681ef00f2054c0a88b95139a363c58a8579065604d20bcc39700b601ec039806707320e9401e83b317fa265c2c6863b083a05340f7853700f23c1410d815302a205e25cdc3f1051d2e560c181811e1905e60f78b950dfa0fac13781790cee3e6a5cacac915861aac66f847d102a3d9c21287df134b060c85041798c762a742c289f10152003487a86b50dc61bec65e9054807b05341d283b3073201e4033807300f600f433c866f02f10fae2f686bd0df505e67ca8b0f146a03444f88005138e2a744d281790bda1af426686fb15922b0c55e86ab152228f423e8427085604342b0874b10cd00f6039806707320e9401e8537029a0a9403c805b07d524663ef8f308b2f1f8c17f43eb83a203445d88a3507d62e5423e8a170656296c23481171976318412d403d8a6e05341d283b300ce01cc03d805b072e2e6c0c28919041e034401e8bb10b2e)))) (q (q (ReplayFast.packedGroup 6 0x2b0c63b8a9114ee37642b0855f061e13342898bd099570c9c4b18e49158e0f6c24f8413143a30c400c8fb3114e393472e87f1084a042c3628529042e2e545fd85eb0c46016c5908be10de616340548ac9158618ec4c98a9114ee36cc2b084cd17a32fbc6554ac7864e39344b18c3100323ecc4538e5d0fe23924212810b0d8a181c5e886f91aa22b245618abd13e62a44644823b1dca15842af8c171f26133c289850f158d229e72e8e4d0fe21bac0858e490d8a105c79d8e1d05760e5c1ec8b5507b601ec201860711fe1bd4453889d15922b0c6c58a91036615840b38ea69f6719a433d867d1e753cd60b68a3c9cc329dc692c065061d2e561ed849f0392073c0268a1d071606541af8e60942717b427943a187b61272153c10b1c450a9607c8126830f10f451a40e98c5e32dc70f403d80e6019c153803d030e03a4152801912ba25444b1867b074218141d686c30de62afc50c8c770f9e2e521b5c7f11f2627ac4f881030a26157a152c0e9030e00f415282a700f2019c0398a1308462bbc57c8aed143231dc4c98c8906d6251c4a687c507420eb43ba436b8fc20dac69283ad1eea0bfc180843b13d6399e08189f09a4b1f841b589590f8a0bb47ba82cf1f2a359c33f867b1a49284e074818700f601e401e82a700ce01cc5094aa7910604545534a1380b60e5c5098785863604c468d80eb1106045408886c502a2073c5fd90150bd6176c1c58c69092a334420b85890f8a18cc40b8e4d15da2bdc3ef8c91197615842af86f301621e12509ce67102a2bdc65d8a1312b23f9414a4e6794261f7c4a34d3d86363ab21b5c36b1f652a9e0ab9014844f028c483417389322a9c12e40e981d2109401e807902e63cd418d82270fc60a9469e80eb193d37f657688149a7b05cc03c89a180b604ca223c33b071637f2074c07902e603a402d80e7026603ac0398067054e061c1138079007a0e5c0b98f3501d2284c24c8ed506361f8c40a8369007a01e41cb81731e6a0c6c11387e301d2061c03d82a500ce01cc02d8af915da2bdc4c98c9119760c1418082cf059a0b447ba83ad20722ec45278369088e060c36185570abe18ec7b140e980f200f41cb81731e6a0c6c1138187054a019c039805b026603ac3f1881515de2be463b8993060a0c04212836b059e3dd424c8d67069226840744d398682100c481417380f200f41cb81731a720c6c7334d3982e60e5c03c803d00f634e41138187054e019c0398d3c9f9f054c88881cf0bb60aea111c45b1a6e054c11191109f2b0d244784d3d8af2108c5778a1917561f1417682cf12712eae20b86a90932087c888838b08020d020b9c079007a01ec69c8227030e0a94153806700e6284c74b839708461f8c57c8aed132632446448bab03063b5424c842508b63ecc0b94bab8fc61b140858bab1e6105ce17f83051eea042c1a1818302e60d02509c67f0f8a205c5778aed15ee286463b8c91191232ec17688f111de03441a4879d07e22ec45968a13146a0b641b583710fc6305c46386b70c961bcc27485589a73089c0c3807b00f200f4152806700e6016c1cb81cd0bd634f418d8d390932108c7ca8343084a2be45768af71326322465d8bad08b61f8417f8f751f670dc460b4f959a6e385c7c4c7e11e8737445d64d3980f20e5c02d807b054a00f40c382271a7a04b40e685eb17f6120c1ae8d391daa0d043e283fb102e3e246c74d3980b60e5c03d8079007a0a941138d3d090604b418d8d3914322bbc2114d39867e01ec01e839700b607342f58bfb0b56061c15380731a713bee63c88169a731f8c1ae881515da2bdc6488cbb1df605945d680091a713bee20b82110f8a363c17686c502160b3c2b087850de53abe33d88f081d3105c3e288f10cf603a269ecbfb093e12741ae842507ee04c469b834101d611443f08c9f860a1d0e1038814844f061c03d8079007a0a9402d839700320c9c24f849d084a0fdc1138bfb039a16ac1ae85eb026234dc70b834101d61b1c22887f119f20c147578a291c3a32ec2b8c67b0de5089e1cb849f143a039c209418780f601e401e82a5054e016c1cb8187039a18bc1d083ad193e01ec02d807917f607342b8806700e61d0c2b687c7102e2bbc57c8a191326089c7a18d3c844f15b43e382271a7b371c3bacf7505d91d0e03d8571169e18bc2d5807900ce01cc69e8c471e6a2be418d89931eea1f8418082ff1df603ac2128dbf04b915c603c806700e6259c387895f12a61f1479a831b18e23dd43a1418780f600f415282a7072e061c31783a1075a15c44b3870f12be254c03c806700e61f143ba8f35063631c47ba87e1088a2be44c982fe9e6b01e479a477580f2016c3ba8117063604d23bac7e10eea203a2b8c07b083606ec5a7862f0c2e01e402d85711b8e3e542bb8327093a093409a4f9580e6019c7ba807b1b7e106c5a7862f00f23e5438b8d3d0d1a311c3e287429f2b3dd42b687e30f8e20443a1caef14320bb22b8c07900f6059c033807300b61d0c2b88d3d0ada1f1c40b8af913263d0e77d831b1e17116424e4efb9eea042c3f183009d2f0c6c74b4d3da1be1a343e288170eeb3d0c69e47438aee0c9c24e81350716014480a457180f601e40338073044e311c5778aed14321f7c36a8cbd0ae20a7c38b87750cba34f43e288fd0a7e1d0c7e74d3d80f2019c03982ed1eea) (q (ReplayFast.packedGroup 6 0x105c48584991c1a22b248ec49902a634da485c87110de0aec46c48a7938e05f2448c0b707de34aa0c3c443030d20660798e028fcf28e455447cf894e13d21b0c36102c91e5e64885608ae3272c0be8bd303aa08d227fc0df0031067635d86f8827f43ac09f819d046e08f40eb843f138106966e781a486ff1f3c00c42fb864e1362118cae50b09069645385710d8a0c9c00c84ff12ba19ec26c86f3157a2b04644893b05f6109440c891f116622c47e2837f09fe25742b88019064e1b14453867b09b21bcc55e8c8905f6109440c891f116a1e5c42c8ac314ee2afc63b8231034a1f9c1d78972834b247c00c8575121643c444884a319360694843490b98ee0d1c4c68b05190d224645a90f1145e128c52184f5007a0ee240cc79705f6109400c88a70d8a15c427f895d0cf60c9c26c86f3157e31dc55e8c89121620643e78e7c90331e5c2b882fb084a006445386c5046213fc4ae867b064e13643798ac112762af44118897105a20bc485885919121f9456888191906077c51f48239062225a3cbc37f05f6109400c83270d8a229c2b884ff12ba19ec26c86f3158224ec55e8c890462248448e8797116a406c3918bd311220dfc2b884ff12ba1b1400c8327114e19ec26c86f3157a322417d8425123a22d411889210f2e2b0449d901b0e462f4c55f8c770f9e3e521bfc4ff00320c9c36288a70ae2257433d84d90de62b0449d823110b63a7441187e685f7006445386c5046215c427f895d0cf60c9c26c86f3157e31dc4048abd19122b244f98495072e2b1c589816b10b6110c1bf823d124209dc07582fb0fa235a2589c3270032229c36282310ae213fc4ae867b09b21bcc55f8c770fd92c1625190868f6f1edc39188b10a221f945584ac7864e006445386c5046215c427f895d0cf613643798abf18ee202424a8397158224ec3bf907907ce216c44b883112e72f4c3db878c901334c41b487ed8f9e1e323f3c67b0de62b0c53b813701d604e4756805b013e1fc43e48b0489b3182426c478d931a23bc80988f089ff229c2b886c5064e00643f384ff0936127420b8d31072e0f041b487cf0c121bdc55f8ac118ee24ec2fb8dae89ff006419388a70fce15c4362842509fe105c698836908a21f3c3f8878d177e1d64404878f0fda3b0c26c86f28fdb2afc55e8c77191237644788c8312411e362ba860502161bcc5a48f1089ff10942b888a7064e127c1c0878d0fda0d0422587f1064e127c1cb8019114e1f9c2b886c512e60f5c30484fe92e70c9c24f83970032229c3f385710d8a39e426c84ff8de613fc55e8ac1191224ec643882f112d1fb64538571064e127c3c68397084a00643f386c504620d0c1e683cb0c121bdc5648ac3157a2b046c58a77191224ec5e587ed0fa2305c48f885b13711fb65e58bbf0aea01ec84b84f5036a321c72287e518791e361c083270fda0cf41e5835908e62d943938729173a2efc3c685748fdb0d0420188ff120616bc39e88508fcf19a433d8b3312063874483849b08060d641c0877f07c22e822b8c327003225442b887e70cd219ec33e8e1d1956241a3f3c5710fda254419388a717821814362823100321bd45648ac313e629dc730897321da13d425384a50946126c22c87e70216418c3f48b0492e725441938bc100f63b123f3c4250fce11622b8c7ed114e0c9c4a88bc10c0a1b1400c8b330dea2b0449d8ac314ee2b246c58ac7046215c424e8397162625ca599c67b0cfa105a589c95100f62f0c1df8ba107fa0a5a4b9c60509ea129c073841701aa25ca2b8c4550ae12b1e40d88a7064e25445e086c5046200646cf8bbf0fa21fec3fb810b0e5a1fb41db807b158d2c165488a771d663132563c6051b422b245618ac11b162a4449d81b5160a31323f6c951064e1fb400c4231958e229c19380190462215c5894231958e0c9c00c8231162725443f6cebf1da615c60738d3084632b1c453832704621366302809f0aea04e2118c8a7003208c455e8b1309b215c4193895d20f2387226cc67d0ded08c65638c890462257474b87ed20dd08c600c867b0de6229c560893b191232443f589211236110c21e88b3111a36ac26c8a3d04621582563c8a700321824563895d12a219ec5994ac78d8a229c56380190cf60c9c6d28bc11d122b0c53b8a910c1237243a5875110ba13ac2798065188937264538ac7003219ec1938da517823a245618a7715222af43048bd1072e133c7308d7709d6067c51e8c450fde3c2a622c5610ab204046224da5803219ec3048b338d8e1bdc55e8ac11276322442b86c70c121fac60b891b088610f44598b3309b23cd25e0c5751f052b1e45386090e922b1c3628da510aa1d2c42b87511b9223243958b5b17821cf4279890719a619a456086f49b931b1448186690dea2b0c5488561021611643fd89369b4b0c9c4538ac70d8a18246e487eb1b422af45608c891276248448d8425115e125c47f83971b4937266e483271dc1372645386c5076e2f42655c3591a6e126a5e8c6091b923682563cef70031229e6e788a68f93129427a47b78f921edc39148a780320c9c7d986c512c630c472e8e490216393437587f1114e2b1c1ed849f082634c43e78a1d071a32ac75385eb0c4618743798bd10b1a2afc561805b18ee2a445fd88ef0abe08444578e269d4f07240aa841c97a31b1400c86f3157e) (ReplayFast.packedGroup 6 0xf5c81f81cd039e062478446d390b21b4c49046cd90b60db444a4095888a03e43f080950e8507963e0880e815f3c248514095859a1f8422280f9193e025405781e516621f8422280f9164600e44bd800513b6270c40a8af915da27cc64480dd050a172c7de437982aa073a04ac0af03ca2cc43f082d120ba025403a83b71b6e41a43e08a0915e2203a142c235224208f204ad05d05a20b3405781e50fc2111407c837900ba010c142809503c6108c57c89f3046a08f406e9120812b42945db87c1101e2be46c589f301290de682e82d1059a03e422287e103ca02bc5988bb1214a0de436a911886f3261c5d890611fba2edc42d83790f821b34407858515e2180c84f4d1194b2337c6ee4095846a02540d547438e860c0a0f2c1e51bba2be44d98ae5054a01dc5f84c7f80ea2fc20f2c0dd03c9170e19d815b19a907962e181e501c21a7a0f2cd110442344422285c303ca31fc31787e102a6387c37383db0e2a107424c85df222f0e341294e1f8f8a43246bc4d118b8611140f28c7f0fc234440a98e1f21ef11f4842ca5919be3dc270fc62f0dce0f6c38a841d0f8a1ad442a91171025344631780f91c3e0f6c20981c91a22073a70fcd0100b6086c87b81ce98ff18bc07c85870d360554110821b03a20fec66c81c9132e33540b3833b18fe34463739125143907962e186a10c5e255c38a86b5088a03e474f8e1f0b1a449c2f08d11054a016c0e6839719b211fc2088a53043e35740f24d11888a344270fc5c30d42255c70f91230b861f8422280f91af234040708a5314b215946ae8ceb1922337c03c8f272109448e350862f12ae448c38a5129882e240a893c3db082e127c2c685e10aae449619682c4a247105c32e89029d3f161c74f51218d9a079a88fca5908f92ed65da8286a23b3ffc5a3511b83ae1b3411d506190b24182598c7e1223517462e8817c8b871f8459885c3223737ac708c01105492cc63f0844501f202bc1818a29045a02b470845c381f211143f086c720ba0de4598827b000a270c40a8e9d15f226cc4f98ae5047a170c0be505d8fc2111407c8c9e96631b1c3f0844501f244641bc8fdd0072010c1528b3104790de61bd837920b944663a98815222f24846448aec840710140618202a207058c2c68b4f2205445621b8d9314b2444e66f8c46a21f2a4c2b051098e8a2dda881c18b03990d8e1b188509fe31c9c7f850f98cc6080a87ac009018a43d26fecc911bf93d6e2a386d91eb50f9626884cf07c943d67a885449ed7302c7b58c5ea1bf20543ed90dea1e7252c87150df88fa3f8c2408429085e26041d289eaa1ab1c9c394878aa1a31f6c4c150ab8fbe42aa866c3a70901432665788128107359c4cd8082a18f151c2a184bd001a149469950bb902a006285bc429085e27aa855c6d51be931ce40a88170f7a3d3a341cc7309dd19ce3398683153d42961d183af1469424e0b4823ca12313446b9507d96723ffe66f88129e5720bc7ff8f2aa0e31b442668d72a0c31b4c0b6905d9242419411e505380ba27c26c2cfc11b09355e6ab905ea09b26c457b8422a08b21c462f85350f463062690caf913663482765c5651d9540ee54f8b0f10d540e603c8d20a06b1f6440a503189de13cc2c984b6a04337ac6904a9b8b2a164c54d501b9576049a809c061164540463f18018a0031f8c1814f459e8a27427fec67f19c53d8646388ee9e731ec479c4ef39ec23bca7f5c7b110190dd611d8375046d3e2e3c88f8a9fcb1f7c00c4fe38f7a205a7f0cedd07293f6e1d284809faf1bec37c85ed1e913f5633f8f309f6711f47cccaf314b13cee37a820b046d3b6e54e8a9f14ca27c458784b709ae1cd45b4457188b611643f186c508b234dc1a1845b084a205474e8f31193e2be42f7866904f209ec4f98edb0ae23d2279ac7df0daa1582788c3b3076218ba785c7b50faa204277bc6e10e293b763af878a9d8b250486a8ae69d7f25048644915899e245274ecdd10df539f62b48ae299b7181c03d83b7036a336c37d4a3f803a362451f86790cde400251fc20f028212dc5308ced1ace316452380b1118228fa2e4c5c90e9625f273cc25b04ba07bc7eb4e738bde1bca236ced508d9172e42c85cb124139861d884809c4f090410c4e03864a05226e4ca9f165936966d287130d1e16326d2c69b0e2525563478e5a83b725540ed4c459276295a067c127019e017c4f84c3d82a200240038b21202a088410c833f0cb2080a617c0eb1db929f62fc85ed21e231046178a7d160d26566bb8fd0861f019c18748258ab2157c02084de89b320945828995187a250c21b8d9314b632ec3638c4509b21bea695c06f1f3130f636280190cf62c1461e899499072a7c59688c6932b00644aa89490cf61b1c4ca8c82995728d40728bb09907252464a8b04988b2c1400c8c4512aa252433d8f4c988b006458283b3188a250c21b86c708fe294c52c8a5b1aba32b465d80db0df22ebc33a866b0bde2a742c28819047a049c01b80cf130d311658283b30032311435d86c1190608cc23f8a5b1976036c740881920c1320e00c8b0519062b2474085fb0b0a35ac52c8cad024e033c02f80db130d320e7fc8b04988b006433d8b05187b1be47fc8ac897872d5424f4b1387da2312582c7b903492b9603a82a4958f0e7c7394aa992a20c8c76049c781721934695497387b6))) (q (q (ReplayFast.packedGroup 6 0x89c25488ad072e233462f86b5119a05bc4a088fd20f61a72254c94110de028c8bc90db120e23f44668c06844f227c0b78941095235444658be90c32433c6028226895325043b391790bd605bc00c8f2311962fa48678191041b120452c8a5b19be32ec40a86fb0fa2356a0c8c3b115cd05be4a08cbf02de23248bc88ff081e3b545aa84550ece22b20b7ccbf128230842548ed508aa1d9c47e88cb219e250465f84a917ae308476a845515ce1d9c47e88cb17d200641b484170bd601ec0b78725052a064466f8a0b14ee13cc27a88f70ffe1b14106872d099e43b41878abf157a278c51f420d80f61b146f186790de9064600c82950bd6105c5738bd700f62fa43928ed506d22794561820d02da05a407180d1032236244c38f49041d083620b8bd715ce2fa400c82951586274403d85eb035a06461068bb882df250465f84a9081e2d545eb8ae71daa11546108767082e0644071917500f600642f5816f19be29dc27984f5099e3c2c54b830f0f822edc5338bb1096e02a42c78201184a18d20b7c01908aa17ac561816f0dea1ad429a82098eb20bba0b7c9d100f611542f5801902de3b741ca8167041a06b20b7c3690e5a19bc33c801900f608245338a9f096e13d453d8a73192205bc5d8810307eb1f8c26686bd0ac105be03d827b09aa05bc0848048841319bc33c801900f61c9451a8f4f059a08244088af119a6034427990b309e9082600c8f4f0cde19e403d87b5176e09f410484b709ea334c5788814841300643da807b14c229a45a084f314f6264c18081030212261a0c8c5eb12822b9c5eb807b0e4a23f44578369032219e433780e31e8a1cb48418209146a0b340ea843907e9420e00c8a77210613cc27a87b5096e2d045304f45803245d43958edd0eb20e5429a85db0dd1320621c8a34841327bc4e8866f0cf22a7c0b686c1035a082411b810501fe2ec20c8c5eb15ce2f5c03d872501c60642392c2631e8906464a08ae717ae00643928190846722bc47e419180f60da42f5872b1dba1d641ca853502ce176c0c886b500661bd46c482328e4b2f5c8ba89410e4a23de29a85d50dd11c9639282ef003108ce56489f3047208cc11b4767814623dc2ea8c5e895330842f58cbf003225048bd876716aa1dec86d890717ae2fa486786690d52028c03d85bb0932109422d84591a6e0d0c25442f984f20e7c61d8ac684670be421c80ff0466416c37a8c81055945f615682ff04ca3dd2610cc2117ad1d9e39587670edd45ee466844f1aa324048bd8c5e8ecf17ac3958cbf003225045eb875922fa232c5f490cf00f6460c2dd85d50d5e14d4212845508b234dc1a189070ece19a4254c6c50fc6042c37a8d511ae62b2456184d113e629dc11d90eb09ea075c25451839282089a841c01919be29dc40884f521063d3a7a2c3ab1e8a38ca8c0c81722ff319437d517d974624048bdc5d5014545de466844f126d308665f8019128230844568b5521aa2334207844f179e24dc3ac872a997f2504438886f1daa089a610c94107b222b44378ae7014645e2602c86f0c0e00644a08c2122ee22b48bd83d315ce30148bc86b5197d45de3038c21003245dc8bdc481198701ec3038c0994ae296452d8cd319be32ec27988150aa21bea602c86f128223346028c5f18120fdc23f890114b619a46615177928245dc573842522f219a46634c2190de25041cb83b1115a45dc573842522f219a46105179919223f28bbc9410baa21bc29a8c5f0f462b9a8bac58b0b1218d28b9c7e322e324c437d516f915a24a47914b8f8dc22e3a3afc75f059145b68b59167169e16340e781cd02b2060c0fe81f7068145ae8b381ef06f13446688847ea2d30ea47ba4379969e0de42c65167830a185c0e65165a21e08728b1c815195e11fa6ccc1cf039a055c6cc4ff7962a097412d81831fed45861ce8e5e9fe703644f840f38d8e41745648ac31366337c3e990351b2e2edc7f980dd01e6457c0938425086e017c02e83d7062a125474c8969082d3fce06c8ff2a2bf27cc4d980f3024e00dc11e515d960a35228adc91b10ae216426f451b93e2146c4c05159929a1272171c93708b239fc6b480bf0f560b8a8abc7c5157531ce54f8c72a2ab19e4337913ca2a71c8c42d8bd2a2a30b6450a8722a29f1bec37c85fb0cde2a728a6c8cb14ea194c4815103902e20543e09102a29719fc37c50cf8c3a433a8a4ced511fd383624c8e0d1201451e69b8483108e23fa8a2c499208a3b528a1c7c7152d315e3178c0d0b62315a8a0c2df227f0f5c33486790cee105c4a3849914ba34da89eca9f2277205c3e091399e9e205289bc5ef0d821bea89ac66d033944ce16480550ebe0a72898cb0512cd3a6e19d835d1d3544be373862f093e12745ca835d1c0d440e3ec8bb69c731f0c20b90c28a6f14dc4a981cf02a605540a891031a6e38e2896c9531d7a1c6a895c62d07ae073c0a8877d1f55449e0028bb114d62edc26f882d10b216fc4464fab862a0f5c5b08e0703b209d47d551238a161cfc2644d4992ce3522890c7df1025443e347869b0b1914de34785369a9306646a4831d177d428e1d2847684d30eac13482b0a0bb02543dc4eb3a21e28a21f7c60109e90a163008eb2846b08d41f782849f7b193c48f4ddd97f6111c598c02b05911fb634287ec964707340e7815502a216340c4800c8e87) (ReplayFast.packedGroup 6 0x179c4568847068234dc1f386c70fc231a44098af915da27cc648810b04ea157c11f85f91c8d2e3e07284a51c460414797497387b6069420b84990716444469c45df80aa0c6c0d285b707b618bc09781cd0ada039c20b86a112e6126410f89030716102423945b78c5e0f6c6dd871b0e321a8434c8c0d0bbe388442388ac844722b42db841c834b01541938223102e2bdc65d81a50bd62eb2499c79f059e147a0d2c055064e088c40b8af719762bb46448aef18ee069418d83db171e24cc4568c5b105616dc2d981cf025e3abc2a3493387b61b144994b8f87b62e5420e89330d8e21c471d8cd5171e3882499c855229624cc71d4b958b0e107442a886f0d8e24ce22287e11241088e0d2805507b618bc11189330b0e10742f385df13bb07340978718926718bc02a83db221e1c6c09781cd132e107473d83930329088e31781a500aa0f6c49989dd083a38841c98e2104462e3e0b28007032927761ed81a50c5e24cc62b81fe9267161c20e85e71c41088e0e781c919aa04bc2c38932834b0154193832107b60cec1a1822309320d7c1ae84130f0a06943178e628f0b0f6c318809f039d088e1a1833b067a015418d832706420f6c24184730f0a04bc04f8b2113ba069411181f10d4a1a4c8678b8e834b19fc0d24b8f867a163486a886f183223744568ba306ca17840e449dd87b618bc38d87190dba194c2e1858c8f0b015418d833b067a11cc1ed87850c5e07340e7853702b62e9a3c2c055064e0f6c3c28153039e17ac40b8af719762ee4400c66922211e1602a8327102e2bdc65d872d8d8a452a0d2c81715de2bdc63b8cbb11e21bf489a8c99105617ac2fc88ad153e1d6c3c58b010e5a20fa02ac3db00aa2e3c0d288010f0921ce2f591809003069402a8b8f0f8a01544a686e70d8e06945c78ffd100201541ed81531152073a400c1a500aa2e3c1a1833b07b6016c5f0809f164203a440086e7129a1b1c40b8af915da2bdc5078c891976452c0ec81f1084a19a437985ed0bf21f7c60b891f21e20dec414c371055d20060d283db00aa2e3c3c2c0e90742127c1ae8413172a17ac317837f8cfe31ea0d2c05506760cf41ed81a512ce15dc89783a108e620a2074c7c506fd0156074913112b21f1402a464da2262b0a02ac0e9129a256437391311002193409c80e922621b9c4ac894d07b6015424a88010c9a03ac3ef86eb0d8e204c5778af915da2bdc63b89f3132632446448cbb0abe452c28681d9132e1e143188569039a073c33d818b0422085c477858d115e199a3c2c50d0d8e452c07587df0af221cc441800f0f0921ce37586c7088a277448f8167031622bc11f8f051c361632326c0eb0fbe1b1c0488be1013e2c8444180a9088a205464f8aef15f22bb413e827918ee264c6488c890c9a3764181855f07ea305c3cf88690a3e214e5418b0e900303a44a691310fbe1b9c1ed80550d8e25643bd880d15de2be45768af718ee283c4c98c91191232ec6ec914b03b204dc1b4813100b6027c590857910a627744008277055a0abc13183bb14863ebc5174801872a35a418488730f4e20024eec4450216305c6a3830490a70da43ef81b703160e3c782821b17da030c2c683090b1e11146128c168ef72f84098464d8cf61b1c40b8aef15f22bb457b8c77141e322465d88ef11e2193437987d90bda17e453e883914f1193636389211bb219ec37988f114fa17b42fc834d06923cf488c82aa80ab03a44a689590dce44c41ed84251c0e0154318809f039a059c1c5834107ce2fc43e287e10d8e09d414ec81318ca452a13ac10b0fc2204c57c8aed13e6264c6488c89047e0c146d98f350abe248405c864d04fa17344ee405581d225348988e070fc2109437386c712b2015440a8af915da2bdc4c98c91191232ec490891f1166042c5168c250bf219dc379405581d2381c45483db17c207340e7838b00aa0b243bd802b04e9015602a876f053903a61ed83a1093e381c69b83f708e60e3407487e110a632fe2f5862f19671b1c74e4c2582160fd486c8c9e98431434603c10b0abd30160a88ad690a70e8470383db093e0fdc69b8473071a28745ca88ad0e7a16dc4298e211c3903a61ed81a50aee18bc38d80e911f622b25c7c33b067a0f6c7718ed512b2168a5a0c15502a6118473c4a7384f209f47bd4a0b90822a7c58049e58cf641da4d7c5110fd2157a17bc2f705ea157a496c5ed135d213e216847706da0c12254c27b0601089e1cc902e841b21c44a0914902de10946598a1a82df2504106816f10de24ac6eb416f844e0834212816f003212a4465884f17d21864867819115ce330c23f484f841a12a446688cb044e25044568397070230d466c83d317ae0d0403d835720d60834212816f0c0e301423f80a30b1a295c42785b8895308344a084a9115a30d447f44a9844e2f5c0b7894121b623f45f490cf180a028a113c20d02de2504464917911fe436c051869d10de30d44568619180a433a106c0191282089c254892d041a2f5c464917917f2317c33486358fc61ad4798420d9282089c25488ad0c6a33640b7892d072e0064303820c925b25040b78227095222b41cb863519b20f4c34e917911fa241c1a983410706250434e8bd700f61d9c00c892d13ca2e3a496c92d0e29279607d833118da10cc47bcd9506151d9e2b690e28e4b181c8c046359282)) (q (ReplayFast.packedGroup 6 0x252c3708718a35b44647f188150fba26028d5c9cd1b1d46a66f68736a34f23348d2c8a511fd468e21b8d0aa34310dc3ef91629a2310d4688519f915e1b0c48f519d886a1b0c685519b8cd232d286fc7b11f16204a76ec0550d8a452c5648ac30d56337c86f4be79df623c2497c7db10291d7646488cb119a2f5c395858d06823b743ae818b17ce24bc1ca4ba788662e9a39ec73d115946663ef8b7aa32f433c2c6919582b6073a8c9c46106820fec12d4dd18d8607342f58dd10de532663f18c9883d3055c5fd40ad841e02b40f448d58cf61f0c63d489f913e235462f505fa0be2bb288ec7e1223a41ba8c8d05b0ee9462e15d918aa31f233462f518d8cd2241a776c4111dd924a64a0892910e2462e5ff8900a3130c8477051879cd612d28c2c94122ee2d544564ffd8f8a3ff2661ccc31cc1460e3e28294a2f710dc363917b139e18143038b8ea2f70ecc1d88b8ea2f30c6c09b5175908e05ba8a4c00902a2024402a822119a234c42c585890c66345a8a3c6050c0e01522d9c5470b66241a736c60700f639b437d512f8442086c1fd90f899530ec403d8e610bea05b465451198fae3faa889c94d12b21b1c3f090e58f8a45c2871c7270e521e1a86dcb2f21b320b477c90c591d6190446350b3928a1a7438b42338466247a847c63d2107191c477437f8f8a0dfa83bc62902dd41ae3028e9ca05f00645a88546a03b1a744af87169f77011c02083049f5f20547bdc6ed15f13d4e1ed85569ea309f41554f45860a0c0c13e901c9e770a244c487229e47181c74e4843908605ba757c81509d6264457b4e63803219a40518e478dfa1f144984e1b994a059c0d74de387623984653cca70369375e0d98d8b15f1325e1db8c97101d36ee54f8b01153a284445a88b105b2203c5778a1918ee0bb4478834d107d36563ce88c69b1327cc11c4c8b91de322c48d4d5b84f636dc4c388b70b0935464a68d3714e931760b48c5c8def24c437b4d39a1ca21aa65fc26705d932c654f8b0e99333e646d14b45968a248229ecbb713022a7c586853c98af203c5778af918ee264c612cef91c452fb64668cd8979f18747824bab8d8a3cc25cac8f5126d25ce3ef8972971f1f7c02a8973902a10dc658492b886e1f7c658881290cb0c5c3bd478399c23cb23b7cf991af1177e2f58e9c8b6f0f744cb8b61039a10742f383930ede200a103c37d02f9069613e827910d103263c78bd680ab01541908327063603243738959129a1b1c3e284450fc20694103881515de2be45768af7143227cc50789931922322465d8f931242247c45985a30b6e17442bf88651849174680785850bf21bca2dbc5b701fe261c1328073055a0bcc17645b793c2272c2228a2d06060b3c0f385d1047d168e082827b193d081e02a80c907b6069419389590f8a2534373831b064218c404f81cd02ce081a13ac50b0ef21322103c7e1088a1b1c08582751026081c4de42e1926236720d2c05506360c9c064894d0fc2256437386c71fa9032602a832701921f143e381a50b4615b42db41a580aa0c9c18d80c90f8a1f1c0d282e107b6105c5a88bab0932240c483821f039a100c70090f5013d168e2d18055064e06943638321063603243e282e10fc211143da83db102a3cc42ef8aed0cf219bc0b38c9119120734490809f06fa30922efc6c7102a3cc457c8aed0cf219bc4f98c890472248448f81d50b82423a2d1c055064e06947c4831a87ff1f8474e42e18fc232fa0d2c055064e03243e287b50f821f1c18d83db02de211c42186291a6e126476a841711ea23ec438810b0fc63dac49b8c5f0d8a0b8460c872b0bd618c486787490cb61c8c2a284a11ea2069400784d10f050b8602a832701921f1c1ed87c502de211c69b84991daa21c447a893711f60c843d28c570a8506962758d350ac1032602a831b064e0c841ed81a50bbe032431890cf05c20ffc86a88cb228e126476a8871072a24dc3b182ee87ff433c46585eb07b6451c0b388cb09323b5420b8393126e317c3e886b51022042c57c8af713e632ec79d42e18192015419385eb0bbe0c6c36387e122e1082e862891e8193069402a832706420f6c10581cd004a072404f80c9082a3b5420b81650b1218a42d888ad21aa3eec43840c980aa0c8419383db0416073404f8b21025207242ef81a506361264212892b0d8e1f844098aef15da2a1c644906f123e215445788ad179e435442386290f1638843a483ff067e0da417089030cd20aec354821318d216ec06485f910d2143479e8b0d0a7222f4252898087ff1f843638499084a204c5768c89123e2be44c98aef150e02a40f885a30cd20aec354821318d20ffc2dd85f9019214345c78538925734dc42390d5041b22b4495820c8417177c0d2805506360c9c1ed816712e62e545f68ed50416126419e88470b4622b4495890097db0f6c02a8327063606942ef897302ce0c841c9818b071622b424c86290b1a039c5f64c5b8fc23cc25f6cbed1ea62e4462bd0d50ad12fb636384450fc2204c57c89f3174f042c11e420b9daa0d0424c844f084a1b1c3f0881315f22bdc4f98cbb0472082c7964b958cd22e5476a8499174e34dc3f089311e592e9e76a8499067a211c2d188ad125623fa5cac393071622b447d849892e7059c2ef81a500aa0c6c193832107b6105c24c8425071625cc15d86a90b76) (ReplayFast.packedGroup 6 0xaac2208035002a29bc302807f0206266e6b3899a94df225c44a834d10b2245c5e9851b9e921bca22ec27b04fa09e422e8a3517a6146c44a88591e92472228dca6f0bf617bc30288c3153e137c7bc850f0ab1117628d845d112e18143e2c09f026111761a6845d0561146e07589cd001e1b0c2b0855f03fa1bcc44b88950cde19e441a85cd0a362a720fec5fb0bde18148f58f78815b0e84226828306460f9c0fe80eb139a003c2028495072e0f5c2118af719762bc449d8aed19222bbc63b89e3001e1f143f1867f18ae02b447888ef0de6225432386bd06ee36aa202c7e30cfe0c847b880e915de2be45768af713c631dc4c98c911976034477c88ef1f8202b437986c30c8e1af46ad8a9f06022cb4151c2d1118d07f633f83a1089a0c8c1f3842315de2bb457b89e3150e31dc6488cbb03fa101412d8d8f01c61ad40c28e730de61f8c5a941fd8cfe11341418323199203a41d0832108462bbc63b88ef115e23c44188fc11df22bdc65d8af91326283c50c8af107ce0cf42058b5d03f62c84151849923ba25a430286f30d6a191c12e818503fa16340ac81cf0b5235441688e83118e2ca451d89750672217c2e387dd1545354675582ec85470c8c141844d16ba2c841d080d11276334c19083e7072e131c6a882ed01ce0a8c09985690fc61814187907905fe0ddc82d4d5185a23a0c17282aa99930e84226828306460f9c24a839707ae108c57c8a0f01a2131c22ec05b02610e86226828306460c6c24a83d708ba2c8468d42838646113419f83fb1daa0fe41d08dcf1aa20604141811706363c5c184825b1bda39a2141c44d07f60f9c191833f1daa0e846e7828304b61ad46a881850cfe1f8c7b88aef15da2bdc4f18a8718ee324465d8e730de6038c5a9c605013e19fc77c80e911de3f0406880ad021227c44c38a9d14d218ec32584b50b1a156429c84cb0ad22b2a141c67f01d203ac4e6800f0fc63dc45778af915da2bdc4f18c771326324465d80d11f8223c447780ad0de61b0c35e86b71b562a7c2c28b2d130e231c1419008815b03a433f88f110623f042f78b530d6e28ec66489db01592d4e074867f16a5354633f80e9235609646c7800f0d6a03ac08b87e31ee22bbc5768c7719222d4e06888ef1df2157c2b0879b0c96039c77943a186460cf45a9896307412d4e19183db16a52ece2ca87df01d6045c4e6855f0ac228b4068800f0b7e43c407388391de52d4e19f8ed50cfe03a41fe844d07ce0cf4484894d1b8e1f8c4098aef15ee31dc65d88f111de452c37e85950c8e1ad435e8d51153e2ecc59682ef0f1e231a191c0dd0645248e4a68d5892131b0c3ef829c86470c8c070801923ca113419f8d3123ae09646c7890912462d4c4b483db03b2086419681510f952d4e00c84991e260cb4489821892472b4c3718f0523de1632484c33f1a622d4a191c0e123ca0cfc06e8d31121203748f283d7067e34c407091d7089a363c10c81550032076418a82590932248c0e685d50b1a428419188a892471ad43f180eb01d2204c5768c910ac232241eb849909c6337405480bf07ea134426780d9081627c44578923161a246c48f832323e70ddc43451e9889a47a28f8c5eb039d47a620791e886470f5c24a849912d20c8a8f7c155043947b62f785fb153d338e3e3867d19c539a61eb844d062a39a424a896907f2249c78b4f09843e086432985291e1147ae2878513175147a64ac8d58a3cf37ac51b51d7830a3c148eb42e18f860b828f1c7d10fc229d28eecad5011a478c8ee81cd0b1a05640fe51e581ba07b28f1c08d15aa073a8f0c04b023d47762c391dca3bf0a7c34b91dd830a38828edc41b0d321c528e7c907239e12628cac58d169e46528b6c34103ee07ec271916ca3b3459c1bc916b0db6475c12c86251c2d475e0c181811a623bfa8eac7d10fc2116c56751d38012047a8e8c32d0529473e4268e16a39b105c24c51cb88a60cfc0c182590cb2471a8e4c6c30de9471e12c825d017a08028e2c1af036a00dc0bf51c3859a109c1814f51953e282c58782631ea221aa8e0c1850306060415d8bff1dfd46fe67a8c5ea173313436886cb153d0e8619380551c2e0e82857c6b70df1429e8878e4f0e293d763f88c1694fb354c1a048078e2a096c0f78be8900b181453e4471900e1ca4402446f88de0cfc2384c578f8a315a76dc4e51db51c8639090a69cc7398c14f48099012105a16ac2d51eb93f3e85783da96931b3c5a4446d92b242e206dc46d0681033e06d80ce9afb0f347e74141928e35f209ec141027942f64a090bc95b7012c56d4e39936e38e28a6c94122993cae39a8f2aa37b251c7c64d758aca35d2827c941209d39ee8888e7a9ebb3d745f551bb902e259a8bbc0fb1e69170e2c385c2a1f303840994f6b92963daa65ec6cf197900be220802e9f371a547cd4e8f8d3a3a3a194c5690651111e1c08446877b25041de4f4b862a3d2a7bbcf771d2938963628e2491c3162c470476792961d9a518c94722ed117622e8a309d8f15b47634f978ae6411a3abc9531f2d085610a87569b3f0c8c6cf41458aca05127c3c3171f0d3de62b48f78936f162c4db4745818a43e21b0c02b06c10d8e3a283629c03102470051b990aa305a8dbc18303d6363a8dac75b0f1546ce12e87370612060c6f64ea982161b5479a8ea9223946c67a48654a35f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0e07086a883ff054c31281cf030a090c8678ad5103a087206dd017024606f406d85eb0f72116c22b807f8fc201fa06dd0170906385c00a877f03fe16340ad884d039e0d9c01382bd08a6116c139872701b507fe0de90170246120c22b8e1708b600543bf8185039207341b2805b120e19a40acc6c301fa1e4a091c0150efe371c0de832703fe473424c8ed5082a060c0ac8123238e1ad4372820b0b1a0a0c0e481cd004a16d40978b21235603142cb42838fc617ac2d586270b522fec40a805b012204bc5908af115ee46ac6698cbb018a13d437985330a7d048e0ac80150efe07fc24c8ed5064e0c846e388cb0dc6317c53a887910e2048c1774159802a1dfc0ff84991daa060c20a91cd064e371c0de87e10506162471085eb089a05648e58259139a04b4094866317f600b42cbc0e70a7d113635a865f0cb6194c6c791ab025a04a45fd802d0a7e19f43e386f68507471c1418c511c410a0e2c38c628417314c0e485b11c4107fe19080150efe116c70b848303fe056c42691cf06ce169c0e7809104e61c9c5b241ff802a1dfc6e3832708b606f470b8425041607fc15d80e7014507a612681e9139907fe33487e10b1607fc04f881515da2bdc6448cbb05060c8e3618c170de621542f5860511590a0e04f8669108e18148e4420b802a1dfc6e3832708b61f840de8483084a20545768c890fc21b0c10542498cfa47220ffc6690fc216340c28dd083f720540fbcaf70d86377a0dec1bd12be405a0dec95f002a1dfc0fb81fb1c9e06f42b6812d025e05648b38e17181a039c88841fb83ee257c00a877f08361a6438d91cf1daa114c0c18edf025e07320fbc95f002a1dfc6dc84991c2e038406e869d14b906f62598c0d0e2d05ce6dc849882b300543bf8172815b0f6c373849c802b0a0c0ac801503f606f43838137002a07ec37081bd12ce1f7c38386e70492393c2c78159015a11341f38321063603a44078aef15f22bb463b8a0f1f9204cc02d809f16423bd486e81f717a6363c2c28167197906f600a81fb1b7e393c0ac80ad089a06f46c781f71642071c2d881fe837b05642268323093a06f4098432383f6059c12480151b7e1b7c37080ad0646039c763425384a6088a191c32701d20c6c1908c7115da2bc401783230b2e1c6a191c7df0ae615b465e8f64849300540fd8e4f1b7e02b44af869903fd07ee226815904b600540fd8b4f16a609720acc0ad002a03ac19181f703f60fec1248241169e0a0c08b89cd164205640128f530b1a0f5c2dd899b0fc62d745378bb312bd29be5378f12976703a42f18a2a96bb254c7698a6f825a1c624cdc57719ad178e334868514dd0c8e05680dd002a266c30b8dbf0646178c14f856d0296124438b499b802a1134141899b04b22d4e0c285e316130a7c537c56d0e25266e727824f02b1178e07380ac864700541918e4f1b7e093c14181588743143429f4159821e27345908159038d0c8e07580ad002a11341f3825902ce0c8c1d085e312ce254c373895f0fbe0a0c08b810f139a2c84007899b0bd618b40e084950642108c0748aef15e22864669893b005e03441878e3d2321266e0e7871307ae20542b9856d15da32f434287c31455178e24c81c10e290e86191844d04b206140568015053e037c00a844d021e2c841d0849b0e1a052a1d0c12d074212640e087188743124c38581ce8647113412c8185015a00542cb844d04b206e424a8015089a09640dd8713025a0a0e06e80ad802a0cfc69881ed015a1d340c2910f043d02b672786df015907f673789cd2356096c0c28e4f015b05548b24015889a0cfc19180151a6207b473789cd2356096c8e08f0923ad00566e78283064611341f383a1002a0f6c8f48923092a03a433f87e10642204c5778af915da2bdc50c8c771326324465d8f391bb223bc47888af03fa02b435a86f30b2a0bd4165840b16ba07ec1228b210aad0bd606882ed01c60d34133883f1d062bec7148300815b0f6c22680ad030a060422e809104b607ec867858d02b2073a0fec67f0d862ecc37940ad889a097412c812903f63d4a00ac3a1089a0c8c05687e3102a07f457685eb0c0a324404f82f5002a178c4cd825d038e03ac4e6802d0d86442c285499b8bc606140c0845d01ce234e0518ae288bb273400681f704b5005619183a10fc607f4302809f002a17ac2f1845d0926073412781328bc7039c2b4445d85ea0c8c1d080ad0fc607f4302809f050617ac07385e318c6234c22e45e38b0e0614780445d91ca240a17ac323074202b43f181fd0c0a0054190844d050617ac19f8947119a0bd437280e70146050217bc75b11010bd604f8b7914ea317c12e8761025a22042f18b0883fb02b42268283102a2bc457b893b197601fc4a388cd09320e5c44a889710aa20ac62f89010d6a323a03fc8151fb22bda00ac0ad07421134141832307ce3b8c24a87e1072e0f5c40a8af915da2bc457b8a0f13263244644893b1976117403f8897112a20ac42d81fd055e0aac00a8a6f069a327c51a80b3006a2ec20fec28307423b8c3f082f1233e3b8c36186f30cd2241203fc7e1102a2bb46448c910bf618147bc86c300fe09ec17982f10ac2157c60b850f1a3d01fe302881515da324457c8993141e0abc155801503fa36cc64f807f0166266a0fec2f505ee158401d81fc88bb117418082ff055e) (q (ReplayFast.packedGroup 6 0x31dc5078ef510fa1c6472886e10fc60bea43ec0db0f86205c5778c7715e2254c24887e105f6198e8878efe8b6b052c061c40502ce06f404f8091139a2f840428b2101b604a43e181ff002a1dfc097849d0dbe07144a987070d0a2bb457887df197a096c4c580c3005e46ca202c091139a07fc00a877f04ba101409787070939101600a8091139a07fc12e8e4f0efe36fc0e4815b06820da45f0809f037a04a406d86e123322bbc63b8af10fbe13540a582fb063504a60ff80150efe10142b6814b0cc60244590812910fa46ac12e80c51c9e36fc34b81c90b6a14fa43ec1bd080a15b40a5832101b60c6c3f180e9101e2be4507866300b63bd486e809f15da32245778c7702ce06148eb81bf053e3f045848f691f921ad465e8f931381198e0de84050ada052c19080db06361f8c074880f15f2264c5778c7715da07fc00a877f22ce0a7c7b491d91f8204cc7e480eb137a28b42a581670306093c1a08713068618b451a8cbd153d152e2b68133139a459c14f81cd17f636fc5a7802d04b2198c29f440583fe00543bf840523ae13545fd81cd02aa05442ef89cd0b1a39e484586e489ab02442a58b20880b07fc06d81bd002a1dfc33f840500b6024404f8b21139a181405484d5030a07145788af719a624ec65d84f509e61bcc26686b50d861adc12d81f90b1a163c306c01d1db513563028d8f04ba030c35a86f31586337c211831b1b8e3c5c4b48926880b101409889cd001e03ac7bc8605037a346c06d867f08462bbc5768af115ee31dc6488cd319760fd437986b70c0a19fc07480d111e23f047958a9d09ea2dc401d89f0880b036c33f81bd06420c6c07487e3101a2bbc57c8af115ee31dc4c98cd3197603444778ef91f82135409980eb139a003c20283ed1c4513562b486050de60c3c32386bd153a038c4f841ff81b606f422d84570fc2183426a812f09063dc457b8cbb10fa15b42b486c303fe18145c4487d89aa1834241812f10fa039c0ffce17002a1dfc0a9911103fe196410c487d89aa18340978e17002a1dfc8b380e7221e444226ac0150efe385c0f481310c1a385c1a18457037a116c3f0842501b6016c04f8be1102a2be45768af7141e322465d8ef509aa15b43618c17123e3e4c42c88b3103f2f4c2e844d5837a2f8402d845708b61f8406d809f102a2be45078ef515de31dc578860d1c2e135417d8f150e1a444226ac45708b613540de460d8c1a385c1a18457037a116c3f0842501b63dc45768af7191232ec3618c17123e3e4c42c885b17a643c480790488c1b00543bf8e1703d2115c0de845b0fc2036c3069167232a04d436d848b06421c5c38c80e9221e0a7c32c862d101e095c5778af102ce31dc3f6c02f05f5183622b81bd08b61f8406d805b013e2f8440a8aef15f22bc463b8a0f1dea052c24584b309a6443c17d829e89a7183438d42fb81d21fb43428daf10ae09f42698aa283d3043c59081e8837b0c9c17d845b08ae06f440f4879864e207e2bb814a85f7207c17d8574903f0c9c0a542fb802a1dfc193849d12a2259c0de811705f6006424a8b330dbe036c40f86c31e2e35a43798277157e2af463b898d10f2059c65e80e91b0a1fac55048799b1e422c0618b21039906f606d80e905f60c9c00c80db1b9e1b7c212867b0d861bcc55f8abd18ee32240de46df802a1dfc24a81d906df0854235824983063c0c8d541bd8fe219ec60b885910b636ba0b9caed15ee322465d832281b700543bf81bd01b625744ac8947052a05cc1b784d50dbe092470b848b03d204c236fc6df06dd213635c864b123d1bde3cd88c4849306f406d895d12b2251c14a817306de13543f087c710262bdc65d80150efe092236fc0e7238109265fd81cd0bd616ac124858d0baa09748e39104849309242efc15103de46aa2a5c1eb235513563f087c710262bdc65d8af119a62be44c98a0f15da016c04f8b2117c2437477a8605015213d427987c9094e128c2a5843b146a2f4c5d888c309aa39c4379454b9f76388c7ba82ff148236dc266854b1e5e2a921b7c0db128e06f4361895d052a1f844ac906b01b6251c0de81730d86257414a87e1002a1dfc04f85691d3a17ac0e6818511a6410a0b9c17301ba060c76a8181030a0aec77f417381ba05cc70b80db090a10944ae8295128e1f840de80150efe054c22686250392016c2f58ad5102a2be45768af11326324466984f309ea3eec2ef86a906dd177e3f084a709461b0c07e8d6f0abd087612b8c530439091e12390408b2f047c8f0862517f607341a08155159a3d520b9c59704ba03ac06d8947037a1b0c0b9459781b6257414a86b501fa05ca27fc1c9039a00940aa8153001a16341a08ccf1bed114e7aa875b10f905ce06d895d052a251c3f081bd002a1dfc6f5812700b6048e2ef81cc81b700543bf90170246036c0b941598cca197412c40dba02e385c241815906ca241c70b815906ca405c2418de901b5056670b90170906036c226812302b2037c3484159837a405c0918e170906036c226863b08ae116c00a877f09fe073c02d84530b2e17ec2f78a9d02b21f8440a80d715f203bc81544ff8bd606f480b81231c2e120c06d844d08ae116c03f84fe8b5319f43e38b868b2f06f480b81231c2e120c06d844d08ae116c02d807f02b3006433e815888a7120c85a8e16889b07bc0a986950439) (ReplayFast.packedGroup 6 0x240df80db0efe12641288969219e07bc349821e83ef009c00481bf01b600543bf841302a6126412889691c69009e0df80ad002a1dfc22d8e1708ae104c0a98247004e07f48eb862503ee138c1968f1483fb002470b841302a607f406d80e9037e116c22b87e110262bdc65d85eb0cf647220fecb4f0c2e07bc8b240278012036c07481bf08b6115c3f0881315ee32ec70b8413048e054c2f581eb044219a46298257030a47248b24009815a00543bf80091c2e054c0e480e123ad002600a877f02b607fc0c28183030206dc1a08d3103b208740138009044216bc2448dcb0579009e0068eff004e07f210ec58d03de08620ffc0150efe056c05681bf039200940a981550682012c727821d001a46dc06082b501c207fc66e82c18afa41420ffc0ad037e00543bf81c902a60d04012821d001a46dc075815502b6012c727805b01b603a408c87e310262be406c80e10d6a2bb464885610abe322450782b501520cb40528f150582163431d86e312d207fc42a891b11623d8c779827b1ebd07fe05681bf065a07fc78a42c1815a06fc00a877f004a087400681c902a60d048db8119065a3c540ad80a500960ad40f581551c9e036c5698cf512d207fe0ff8f0e843b056c005821c856b00543bf849502a60d040aa81bf015a3bfc00682130ca646dc2c6811919ea0cb415a8f068097072412e825900963bf214cc1850302198a128cdbf169e185c71f81ef0376459210ec04b09fe07bc6c741ff8eda0a620fec5af091107de00a877f039206fc06d821d03de2d3c4b490ce83d3363c8db81ef211613fa0dfc01901c202b20dec5ab04222b4c3194173a1422b520aec35d06b611d43af8fb917f5056e0e781cd02a604a60c183408187162c74240ad802a1dfc061815b015a0c9c4b1849c815b036c0748817018606f40df815d02b6036c09480e9002a1dfc5778af915da02b450c8c771326322404f8785039a06140c18341232e36641ae81f9021e1264491825b0dce1f8435a865b0cfe05cc7c988f11e72165416082f4837f05740ad812901b600543bf832117c212540e7835d084102b606181bd0252036c068815d02b600543bf80ad039e07340c281830682465c1ae863b0932248c37381bf02e601cc03385f90bda2ea2056c0ad15de31dc06181bd02ba056c06d812901d200543bf805b025e06fc24c842106ba0d7c19d8229115a43543ad8803235e19fc17788ef115e18d453a41bf95f2283c5778c77018606f406d812901d21b9c4a6867f1f923ce447881730bf217b451c8c59153e290c57d8fb51f2a0eec1b68f5f107d02b65768c8915f2283c5778c77018606f40ae815b01b604a407480150efe02b424e84950cfe2534210835d11de1f847e48f390686073c0b9805b0bf217b436190f1153e11047da8371124106f60ae815b0186036c09480e9002a1dfc08b831b1b8e02b424a894d0cfe10841ae833b0f0a07240e7818116422f840548c55102e0b2c5778af70d86286463b8cbb05da3f2447786f304ce17e42f687df1b75057606188a902b905ce33f80e90fc207dc409415d8186433c31d812901b618bc33f86310bd6056c07480150efe12746e3849906420c9c210835f08462bbc57c8af115ee286463b899319a632ec06888ef0de622bc35a91e302ba317c53a886d061e0bbc3c78173059a0fb407182ed20ce0bfa0b9c8c71652038c4bd415d922205ca0adc12901b6030c00a877f084a116c22b815b030a07f40df81bd02ba18c46e781738cfe03a43f08173102506f60fe845b002a1dfc70b81e909161b0c0de8130837f04a406d81fd0cfe116c22b8e1701d220ac1af88f1037e2ce43f08ffe83fb030c0ad8251030a00543bf845708b6036c09480e910f21b9c31787e11026178c5778c7711e220ac0aed1171159056e70b815d02b6030c00a877f03fa122c0ff862f1c9e27720ffc12901b619fc0fe848b018603a422b8e1702ba0d740df845b0fc2204c57b8cbb15da32241b28425002a1dfc36181bd064637c20fec0c301b603a422b8e1702ba0d740df845b0fc2204c57b8cbb025200543bf8f130dce19fc36181bd207a1bca0dfc0c3064e258c78941bd88ae116c3f8812901b619fc70b8343084a03a402d809f17c206f454b8aef15f22bb457b8c77141e322465d8c170de6201413c8828837b373c094415d802a1dfc70b81e908ae030c06d812917f6072459085eb0c5e433c33f81f904ae1ad43798ac319be108c6e74129802a1dfc0948e1702a6104c0de862502ba2c820dec243043104a606180150efe04a40de818503060d040a9821903de07ac5909196837b030c00a877f09aa2fec2ef8f52825300543bf81be8187030c0fe809f0c0a06f409488d501b507f609480e7037a030c06d81ff002a1dfc0fe849912d20bec0c281830682054c88881cf043220741b7c1ef15a90bee5fd90a102aa05442c689cd04931b9473c41fd825207fc00a877f01ce06fe1b78d30818704a40ff80c301ce1b7a061c0c3025207fc00a877f037e1244073916b03f906fe18d8321002a1dfc0619167025207fc0de8499037e45ac88782491a6106fe00a877f0932459c06d87c30d0a10841ae919517f6073c36d81670c5a205c5778af118ee23bc45791d50fda2de2061c1bd01b604a43e1805b013e02145f08405030a06fc06185b50636205c5778af915e2))) (q (q (ReplayFast.packedGroup 6 0x206457c89b308a6049a0f9c009057a00cc0148b05081a07d40798f2d0cd2087a0cac0e90912205c2fd8af9153a01ac4d98f24819f28ec69f4033801203ec019877f081a07d400482bd160a00a41eb821f0c7619a44db869318f6205c2fd85ef15f22a744d980ce806713544a382bd00122c14014863b01d214ec01984d5128e03a400482bd160a03ec29b8421080900ce00482bd160a18ec01484d5128e15f4070869301b2033407480f90a6e205c57b8cbb228244dc54e89f100661084888858b0012073c0e6903f02a206540f9838f043e124456c457d81d2122440b85fb0bde2be42c289b3054a384422944d589aa105c34a90c289ab03a415e8009160a00a431d84d50a77122440b85fb0bde2be42c289b30989135626a80e9057a002458280290c763b5c06680d901f214dc0e681670d8a46042fd85ef153a44f42c289f115f227848af89f30872079c11b453780b6406a26ac2bd00122c1431d85eb01d2122476b86c522e512260748817230231ec57c86c10cee26cc2c28a9d1e4a01ac229c05f14d900a600482bd160a00a4229894d1c72135424444ff929a105c34a88cb1c19135615e800908422c12244c94d07b616242c58489067611544388499083a105a244c0091a62247466a44538052162c15e80090d8e114c6ce8ac319be30ac582445380120af43638b0520ba0f6c20b89590932114470387c702a621cc66a402987b600243498029082e256424c809720ba29747034097a2ea34da014c3db0b12002415e8b05012e00a44a68e4d065a03a422c8499082638ec20e84218d8a21ca117c8711a6100a600482bd160a0f6c2c5905d0d8e00a42288e0702a6335407488728053002415e86c7160a025c1ed858901d221cc0148499082634c420e8393084100a61ed858b001200a419d815319a900a600483db01d20af458280970d2600a4248821f044205441178420805300241ed80e9057a2c1404b81d900520e3c210cdf3024b03ec80d402983b20cfc004905d01d20af43638b050d2618ec2c48029039e07340a881671cf6003405480bf0fa21084409806b00be2be44bd89f313b6049411e8237087a079a05fcd69017e0c2a014c05b20ba108418588f71b361eb40148544884303a43e883b99a42204a04bc009057a2c1434983db0c7644441dc905d0d8e0c5476b8e0701d207646a988a9080a016c04b8cdd1b361f44409917115f217e42f689b307773c9454e43b98d2644441ed8589001225347268d371c76126420e840d1a6234b40dd82b707290af600482bd01ba108482e8f6f058a002415e80dd084241744a983d701c21a7c8888d37093234c41b4841701d223847bb901101b2033455483bb0a6e0de42f5862f0e0618ec2118aef15e2404c63b893b1762261c5228ab708a622bc62f8855112a22341a483b888a723ac477859b0d0d10861dd82bd01ba0f5c18a8ed71e3a259c229870b2222381c0ec8421067e354c02d874121c61e1c3ac88f688a70af406e840500b6108600482bd01ba3b5c4af80e91a4246ea202c31507ae073c5b081511c0e3eac0ec8d530e810eee00482bd01ba0f5c3168cdd2256417429b436592a63da41afc71906b71b7460642c19a6e126215ec2bd0582254c0708eca85830af4004905d22ba0b044af86e701f61f7c36a8c4715f22bb44d98c911912049c855917700d6017c058800514d6456c458864b01c23d8a191c26520590b0606e82bd01c2159434f9046857b0024160905d01ba0af489882b4857b002407d80dd00120b0482e8079146e26b44d88a0915ee0c8c34f91111c0e448407482eb12be105c15e82b0864728dc3e38aba860f1a848de42c192a6037416086a11f190bd620b845902810b0600480fb0f72455c51b42bd872e126215ac31d1d31095e38c87150af61a720fcc1cd22ce04a40c18119068246540fc86db04b506fe07b8ba8837b1b0c7ea4129839a366409440dba1a22052056c67f184d026e3f180fd23cd01b62e38a9c804f01b401184f4802b032c29d4009801203740564009815a038401380ad001217ac0df80db01d200543bf91d7043a026c40b8af7197606f424a82570cda409212bc21d01d242848678817019a2bbc63b82570b1e19dc417858d11d22b4c37285d9115e07ac12e893f0b2e0c1a12bd0a1219e2b5440b8af11276334c10e85eb04ae13d406c81ff09e5095e56a805b00da01845fd89870b563b642c241bd843a03a485090cf15aa205c57b8cbb15e224ec6698aef18ee17ac0de8bfb00b613cc27a821504a2036406681fe84a31664123c82f11e1085633690830de507fe76d90b10b9a29848028b748137002401391d7043a17ac0df80db01d2026c12e81fd8d6a46020fbc85921e1026e0fe8215002a07dc1a08009004e475c10e81bf015a036c3bf81ff01361272108c4e317f5026e07487df10262bb464880eb043a1b0c2af850d013607bc0f5821115aa2fec2be8fc6813703a43ef881315da3244075821d0d86157c2868259043617542d580e90fbe204c57b8cbb0bd61bcc33b8aed192203ac2af856115de31dc6ec8c890436054404d82c10c61026e319809b08a6003204dc7df01520464196809b14fe147c3c78d32813728ec06c809a843b36fc71f8b4e83ff07f410a91d7004e00240df80ad01b625a431890cf03de38fc32d857d20a2086a0fec015004e) (ReplayFast.packedGroup 6 0x2f8416d80bf071611cc899833d15ad0f0616d80bf0012114c58287e107b61b1c014805517c20c840a0848902460e2c23984032266102c0e7901500a20f02091cbe1024512260148be10642050424284151daa28741c48ddc88a700a45f0832105b60504004895f093e127470e84479daa10762238cf90261102e88483610b6224121edc009160a0b6c05f87e1102a02fc0048029228e1b1c8bf415780522f84004805517f607340ab900b1c0e0d042ec8d548783141409a42db801200a418d814105b6125470384510782027c5538130878300a474b895f0012451c89880bf07771b1c1b2c7df1d390b6e00480291d2e44c405f895f0d8e0c6c20b8ce303a21f7c8a38e9c828300a43bf83d7078205040488b21010a0d9418d844b11060b6c8d4830886cb00a40a08b210152002402a83d700b61dfc1f38397017e0d943f0881515f2283c26343658052050404f83d7017e002402a9131160a0c9c2bb8dda860f285459741d18ad23ab20a0c14107ae02fc004802900aa0744109830706ca1b1c0a68ce30cf21f7c74e91470bde15a41628eac860f0f5c10980090052015405f877f081e0f9c1cb895f1f2e3a5c36a87df0216108c2228af915da2bc450789931922322449d83031e6a247c16788af098e24042748de0842702fc004802900aa44c458283271d2e15dc6ed8f9683a30504014800903a22c1419385770271074633480bf00120534073869c829b1b1c48c4141801205043508b05005201541eb8b51102e2bb46448c9115f2264c50789f3017e1b1c63485fb228e17ac15d85bb0d521dfc20783e7072e053418d8487088a1f848cf810b06060b2c20581d1042643f411f414d82621f7c0758f350abe143c2888a39147629ac59488c522b600ec02382ae828300241839131029a00a405f877f09261f7c4af80550812103c1cb881515e224ec0a087c7120a20ac09c8897228e15a20a0c009060e44c44af8141017e1dfc24987df102a2bb4648840f00520024110813102a205540e181b9110616343758ea8860f1dfc0a68409081e240a0a6c77f081e087a0a0c77f081e38c205fc0291dc60c9c0a684170636251c0a082bb017e054c1098d3709321dfc466840b16ce1e9c10440bf80523b8c193800900aa0c840a6814116a2205c57c8a0f017e0c6c18381c70392016c59083970efe02a41f384c6860f05340a082bb082e251c2f085e7060e1ebc62f4307829a00a40a08ee3064e00241838b51102e2bdc65d86691a6e35f404f914717710506004802900aa05340a04307860e053605f8ee3029a0d96014832700120154190831b032a451c2fd85ef058a19f43e383cc858b1b1408587e3102a3cc457c8aed0cde264c6488a3b1472157c2b08a7f14d60af639089330952137a0a6c029029a0d9205fc0291dc60c9c004831b0bd602fc0ca8e928283105c0a040bf8bd600a4771832700120c6c05f88cb169e0656362818b8fc63a7205fc0291dc60c6c1938321128e02fc241818b169e1a34481418b801200a402a810b0ae102fe2f580291dc60c9c00480550636251c8f18c5f14ea17643b088810782126420b80bf1e8618b205fc5eb017e3d0c5a740bf8b12030c0738e8e814b0b443eb83028067210c0b788710ffe2e52014c0dd00120af45828029032a0f6c867803320ba39340528d3702a644940e740a5805206541ed8009006641744a68e4d219e0af458281f30932104c1968e3b058a265c20e40338052065486783db057a002458280a51dae0c542028959129a016c2718cdd0d8e00cc0ec80e91aa602fc3e89171102617e42f68aef15f231dc4d98dd9077500ce00482bd032a0f6c0528ed7129a1b1c01490cf084a381c2428032814b00a40ca90cf07b60af400480a5084a116470386c7082600ce0a9803303920864564816703a23622052c19507b600a400482bd160a07cc06680d9014a16342dd82f5129a062c209849885eb03a43c18677201e19b44c38a9d102e017c6d88f24814b06541ed80e10052433c004858702aa1a944cb8cd519a2086c19f80a50e8a12e42a2418b832a0f6c0f98029219e0af4004894d093238ec6988ea7208a062c37441f3882e35ea0a0c9470282241c69b822110962dda0f8c66b0df106560f982bd00122c140f884890bf617bc26a881715f22bdc4d98cbb032a3b8c19682f4832b44d42c28a9d032a114c79242f583e6002415e8b0503e2135440b8af71976466c17a453790aa28c226ac009057a2c140748b5109a9122600482bd160a07c40f984210912460407484d5882e3b8c0a0832d08b1122600486c5057907c600482bd160a07cc01480cd01b213540f885eb15aa10842448c7b2302205c35d86c115f22bc44d98cd304e2261c89f858489ab002415e8b0503e6369c210848901f614da244c0e9237910863348b5118f507c600483d7057a2c140148405039e1d0c0e681550b1a062c0f8866916a20f3636287e319d107ce15e8009160a41740798baf0bd607cc6d3840483e703cc5d78f2d0b2244dc6238af915da26cc64884c5215618fc2c24033857a00244008f2c80530af40048b050b1600a4019905d03e6381c22883cd02a633542f581f581e62eba0f9c0090066417415e8b05005218ec0f9877f01e63cb45d791370b22161451d8a9d156a07d44b480e10d1107d658284991dae105c0ca80e9102e)) (q (ReplayFast.packedGroup 6 0xb6e014829d06a20b6c18d80eb0f890d4614e80bf00520c6c74c8953017603a4004863b0d7619b440b8af719761bcc2f59147013e074409881151106044405781510a52334216dc29d017e00a418d8e9912a602ec07482db02ae19ec5f3430d98ee0d420abc009017e00a414e831b1d32254c3628459017603a402a81d1228e055c40b8af115ee334c49d8cbb16ea225c3798371007a19dc6bb84f3099a40ea0abc029063607440ab800885b7002405f8029053a0c6c74c89530d8a0b6c0ff415787ae2f842028865092a220c206914902ae176c78241ff805202fc14e831b1d32254c00481d1228e015405d882f01d2205c6348af12292334c49d88830262016c59084f509e602a400e81fe85b700240148055017620bc41680bf053a0c6c74c89530d8a0504074867b0af2205c5778af7150e32ec7398c5905b6298429c80e509690b6e01480bf053a0c6c74c8953028215e404f80bb0cf6002402a882f105a1b140748ad10fb6203457c8aed15ee283c6488cbb0ac21bcc26e87550bd6222c8f5840504ca0aaa14ec0bb01d200240148055053a1f8c085881315de2bb457b8c77192232ec18685690ae619ec362817d0ac2157c739850f06a220b456882db087e10e46d5435181d223c2186c29d017603a4004802900aa1f8c4098af719762bc449d8cd315da32445778c77021602fc1c483ad061a10fc21c8dab07821ad436289530ada0d441ed85eb0e2a19a447843db9b56225c71e803d17a613d425185848783002405d802900aa0a743f1810b01d2204c5768c9115ee32ec1c483ad061a10e421f8dab15e224ec05f8561099e0f048a386f316d219dc65843c1853a002408587e3017603a4014805510262bb46488561099e157c1d68af719760e24578893b15de02fc4a9856d06a226bc1058ad10bfe14f21d6c6d10f010e2601480090d96157c287863f0ada451c379430d853a02ec0748009005201543f1881315f2264c577810b017e0c348a385ff12a615b454e835104163d12186c00902160a7405d80e9005201543f1881315f2264c18182cd059e327c0528af719762bc449d8aed19222bbc05f830d12a615b41a88e3d04163a0a1a8c02906423b02186c6c50af21bcc2af851f0cee33da16dc7dd0eaa327a14ec0bf059202ec0748009005201543f1810b0d8a204c5778aed18ee32442b0855f0996143414e832105b617ac8a385fb0bde027c285873f0f1212843a490a915a2150c33488ef0f36192c4be42db8a1a1f8c074881315ee32ec3798c690cf6150a14ec009017e0b2436287e3021602ec074881315da32442af850d15ee32ec5788cd3017e0b24014813900b60a7404f42c9a25a3da430b910e853b02ec00480290d8a451c63484f50de6128433d853e84c31b1414e423f8e520a6a109c85f112902fe3ef80090daa02ec014805501d2084c222810b102644746d48af915da216442b885b132632446448303060a26f42b0855f123e3eec3258dad047e02fc2988a2a847f09dc16780bb001200a402a83d706422f8416482871fba09844fe8a63149624cc2568afc84270504014831b017603a43ef80090daa0154109823f12d20a7474c423f8fbe03a44068aef0ae615b410587df101a2bb46448aef18ee1b5411f89210da6321c42d82da847f1f7c4068aef18ee1b5421e8443047e15fc16dc6811b5d08fe3ef880d15e224ec5768c8915de31dc11f867105b6246c47588591b550b6e471890d111e22341d685f321e108fe3ef880d15e224ec6698aef18ee23bc79c8daf116624542f99099007a13ca109c029063602ec00483d717c2084c76b86f11c5e127474d8636842700a45f080bb001201544b4870f0ada039c202420b894a42a20a3c7c30fc2203c57c899315de0c0c1828a2d014a09ec7418f75095a42a2091c7df01d2203c5778af915da2bc46488c891276048a0a0c0291a79048e4c986d5088a042c6d9906f1f261b4c48f8da9060628b442b88b31b5a0b3c05f85631a3e25e489384af215102fe167905b12663d8c53f833914760eb40a38350817700240148055017e0b6c09180bb064e042c36a87e1088a168c40a8c9f15f22bb413e89931922322418180a5137a157c369891f059e192c0a0417d8bf619d43794141918a2ca44bd8975147620cc2578af48177048c05f800905b611140a0802900aa082c70e913112be1f8436388150b462be457689f313263244644906f0da6216c22286c7123e042c181855f01760fc442686f716522cb44e281e302fa079c11f420b85b6050405f800900520e24105849f2262257c3f086c7102a3a7457c85eb228e27cc04f810b0619082e1c48123017e002416d8445028200a402a8485082a3b5450e836907820f6c02d84010daa042c20182130aee1a34105859c88071fc46238af915da283c4c98c91191243744de855f123e2f4c3258b2f0ded10060048029160a451c0ca43db801200a416d844707110f0604f841c8713048c16d80bf001200a402a8edf2262257c3f086c71d3a338c8a385fb0bde0b12091c2db028202fc004802906422f842298b050d8e0f6c3f083891dbe125420b841511f23b54091838f05922b5c6718e7c8713114c1ed802917c20c8416d8141017e00241e08417187a100c4ea81cd15aa1004239838915b1100634a8401043d100e1e08417028200a40048c3d0642) (ReplayFast.packedGroup 6 0x31ac11581eb16b2087c24684831a6212444568393235500a6004810b00522c1436287e301723d1c05d8f230ad202fc0a3812f0bfa055c56186f90cd208b4409826995f22bb44c98c910ac2157c31f8a39153a29ac54082bc845b15a400480e91cfa105c8ba8f2902c608820abca9119be157c409850d16a2150a097c6fb22e22b0c5a8812e828f16ec2f88f050df6050e561812f95222b1205fc6c50216111405f85f1172e3b9205fc10b0d8a1f8c22280bf06063e2479888150bfa2be44f9812f047505063ca879f017b204c2af8a9315ed02ee0048029160a1b143f18f47021602ec22280bf017a0c0a097c643112102f62228f891e6220542fe85f10cd62be444882da817700a458287e30d8a25343e39171079a451c334867b01760f0c46c40bb882e126427f8d370c32211c456890710de0aea05cc321017602840918029160a1f8c00486c5017a02e417083d912b23872091c569027102fe3628a29144e2a4c1168cbb168e157c11d826f123e21341f98d1281731114362810b0c1236848308abf15922b0c55e89f31522322411e823b0ac2157c4d78389123e41bc0b483f30172215c68f8d4112f219d441984af0286169205ecb050fc600243628e4d1dc236843e18930817700a458287e30d8a00243038321160a3d1c1ec911321ca3872014c10b0012050402d8029003244c41938577177e1f4405d8f6f01260a4c0508bdd058e1b5424f8137082602f405f86690e2e086c74f8162817f00243058d73099e202459c8a9114ee39da05dc0290aee44c41938bbf0fa200640a0805b0216002405d8c31164e31ac09b8bc116b614241db80bd088a1e3c38d86690d363ccc13e82b518ee202424f821906ae058a05dc0290aee0c9c20240298282002401480bb025e048c0538275050a1a7c05f83508247050405d802902461f8c02d810b00120f5c57c8a0f13260e7a05dc02902461f8c0a0805b001202ec593857318d604dc05480bd028e087c10c869b02c60cf419d835703b2127c2398952828f002420b80e9028e0edc64b880f04f62be44c38a0f1f01051e69884170ae61b9c724862b08060f0c1c68cb680531f8c0a0810b00120c847b7829301421b5422284710051048e0a081230142055c7b78471088a1b5414987e302160024014c307026e03040a387c70052204c82f8ae6828f1a7c2a1412382ae050405d8b270ae604dc05e81470d3e1004201821f0246105a0a3c157028202ec59380a90fc6016c085800922862be4507899307b609a42058e4c817710142b680090f8e051c54b80bb1c9910160a08009014e395c09b41578fc605040048321025e055c54a8af907ae029c13a82850d3e0d442a186d518410f5e0a0812f0642450c34f84010806048c4af8d7482af050409783210fc6016c0858009141e264c1ed83d7164e02a4202826902ae102e1db84c684d3042c3f183db001211145168db3014a0c1413e872304d232aa202c3db00121a7c2008a2d21de0edc201c6e70c561c6a200c9531d950f5e3f1805b021600240538275050a1a7c38b871b0d6a17ac6b984cf06a2111405d80a5152e1f0439143518e361c5c74686d90b563342142c0090f8e051c54b80bb02ad05060858009028215dc2b685730fc60d44190807b0f8e2a5c57c8aed15e2283c4c98c9119a60eb41c4839f050a16121cfc3db07820f5c1cf8bd287b710e45c543d785620abc133826504f2388c21c8bd287830eac77343898a1e1b2c2af41478f8e2a5c5788cd315da324457c8993141e01ec3f1810b076e182c86e8ef51cb23e043e4814709e90d460a085770fc615cc2b6810b00121f1c183807b152e2be457880bb141e264c6698e4d076e182c7c087c91c46035421c84c6860f15dc3f185730ada042c0048f6f0daa1114238802907b21b9c70e8b7b15da2b9c6488d5680531b543f1810b0c1600a4032909085b727cc11d42c987b21b9c24f42b5940e288c86e82b1137a08d61338e82828f128c71190b91901050602a8009046a05041db810b02720c9c3f181470c1601ec8388275017e0ad457c8af1141e264c669893b21ba3bd47c082af061e3dd4181843914e6225215ac7e3152e3dc43e38b51082e16cc7474275801202fc4a9414780aa08d40a08139064e1f8c085800904ea257c4a980e902461b542228c711b522be45768af1223a168c5078993192224ec42b89bd060615840a382cf224e01bc86e4275801209d438b871b171a187c32f821f0436104c0b14275a21e1a6c34f86130e321774891423599f204ca0a0c6e700aa04e419381410c561c6c38c910f0d361a7c2ee8274828305040abcbeb221e1a3c36e8aea8283002405fc4230177111403d87e302162be457889f3141e264c66989bd145a36cc1828303014a0b3c87783ab1d063dd451a84ab03c613d40d1823480ab0c8409c40298c1611143f886d502161f1c409911d193e2be45768af110ae216c14389931922322449d89fd137a02942af891f1566292c517850f0dee0ebc5e54009801200a402a80bb22622c141938577177e02fc15a82c90272027c4c78be0817f373c05dc0bb001200a405f80e902ae05043f1826112a6039c2b68f76828300a40ab80bb01d200240a0881715ee32ec073872d0ad90a7646381ff860e0b620abc351017e00a414e831b1d32254c0a080090d8a0b6c2bc81ff02ad)))) (q (q (ReplayFast.packedGroup 6 0x3b5424783fb07fa3de4074890919c61ad471641b18c0e18245eb860919e602545aa81b1129a305418d87e30f1e235c8d280bf0c1202545aa83e719e619fc0748fd510261adc57783a118ee2cb47b041bd8016043c0cb41b199e602fc36187df0c1202545aa8fd512b2181c4688bd6835719f467740bf812a02fc30488aa817f182404a83c31a622d541e783d9072e02fc70b81ed036201d40de866904d2086409d8163000e065c0758127135a32b46528ac30356059c630874c84d306f43048095017e2d540f683c31a6216c410c41bd8c12025405f8b5503da0f0c7f741b18c12025405f8b5503da0f0c698821f036233cc3048e5d0c0e1f8c04a83cf017e385c5aa81ed07860f641cb85fd0be219a45a8881315de2be45768a87141e32440f88f05187206f435a828483e321bc3728c5f11ae2f5a0d1c8cd0576068c3728c5e837b33cc3f18609012a0f642fe85f110260ad451c8a9d14d60b1a0d8ccf30c12397430387e3012a02fc5aa81ed078634c41ec83970bfa17c4361821f0cd22d444098aef15f22bb40a38a87141e32440f88284817f182405f80291cb902fe05f8609012a06c414183c31a620d420d8c609012a0f6467985f1019a036417a40bf8c1202541ec8cf31c9a02fc0d88471063506c63048095083a0f6205fc6091c9a02541ec8cf30c0e17ac05f87790ffe0cb401441a3913a21bc8c540bf96aa23341e78d370786068c5b3889d231502ee22d8498812b33cc04a8dd301d2205c57b8cbb15f226cc0d88609017e253430385f1037a1be4334867b201e131405d8e5c837b06c405f86090bd61ad4362838c836302fc67980950c0e18245eb878f1ba617f433f80e9102e2bbc57b8a1918ee32ec47888ef2296191c1d08b2d1602231c19a83f1197e20fa0d4c0fd1616108a09fc7e1058102fe05f8cf3012a1f7c0de40bf99e602546e98443017e0c6c3618cf30fbe025430385eb102a2bb464882e1036102fe3618cf30fbe02543038dd3017e108c1708146812b181c3048bd719e617ac4ac813f03521f7c04a8e5d005207cc2128e17102a211c57688ad191246e204ac5eb0c1233cc6e9860717ae04fc0d487df00ea025440a8d21052902564ac809523a239020d4c9591192069c45688471a6e47320d3c87110de22648c541a392b2383c8c2413f9ba633cc30489590c0e2f5c3c785eb03523b5420a8369058a232469b8871208a202c4568bf90fa220ac47d80e70c1217c42fe860704d21ad4827810b03462a5c09f855f152a264c07180d1090d04fe3e086070bfa17c409f8a051352069c57284a10ad2151a09fc10b0c0e17f42f88d5d027e43ac24584b1034229844bb8cec8347042c57c8aed13e6283c64881a30abd09a635a867d102a413c0858268858b181c3048bd70f1e17f42f887df0d8620546718f3115da19bc6488c89074228ec5968a7f016a0b1448d8b13182d0b163a88f3c816b15642b080b50a3d06a6679860912b2181c5eb81a9108e241c47f8669091223220d4cdd319e618244ac86070bfa17c40d484971c0e34dc70b86c319c60b120d4cdd319e618244ac860717ae17f42f881a91206232406e86c30636338c16290ac835333cc33481a909131f7c160c6c31e6106a630489590581069e08587e3034627bc5488a270ac20f6c24481a7035208d20d1d0eb0346122a09fc10b0fc617f42f88d5d19d6324409f85610912157a245c2371c86074c51041a38346068411a448982161f8c06880e3090e2a5c57789e3211a038c0688ef303ae083a243c7c105d236dc18044738162147a221c5fd0be201d40668442871b253422d838c88e31b14074807501f6049c3c989b10cda2bdc1d08d9708db204c229c7db0faa2eda20eccf301d2107401487e304c1107620e8ae519723f8c89a83a1227106c62b481370362220a223c7df0d861ef43d8898114f22c3454e8439157a322448d91f3123d0ee63ef83b88723013c1c8444381d244840dfcaf915ee26cc65d8127087203640df443f88b6456221cc6b70cda1be2077c0cd01b203bc4f8805d024d10762fe85f115f22bdc4d98cbb083a44d454e441d9e4a384406690528817241c2368902846b0f041588235055d101672887690c26443a1ebc06121c10f3607280d517610a8e19a82a2874317f42f88a9e871b12648228d308547098c47782a305d90d5e3348351914a241a183c45106120e0c24e42db9a6200244a6849916aa0f3c0f6821f0432065c2d8800702c50b1e30385fd15da324457c899300c601bc8f589f10206157483984de857b1f8c7d742b58fc619ac35b8f3083e317c42fe87e300c601bc8f587c70abe204c0818af713e232ec0f88a9c850b1f1c3f18285153a2a7c53282b50a223ed215ac53901ca461a142c50f0abe14e405580e5021239ac26142759ea20ccc505414795ee32ec5768c89192200247bc8569028e19a478286f30bd618240d889cd02662c9c04481eb045a109422d8483090e122c60b821910aa2d64456422d939a065c0c791aa836315a463584bd0266142c075910a828f15a45768c9115f2362c097813301d627342af84bd074104be7bc800900b62c9c635822b03d604ec5ac821f091a120c2098d31092246ac0b18167072616ac45683b70c1206c205dc0291ef215a43f1881315ee32ec0048f4722e21be42f585fd0be209a40758133164e) (q (ReplayFast.packedGroup 6 0x28fa183c6fb157a32245618cdf1592362c3ef880d0f621ef422389810b422c340da88690756246c45a89ea835b09e4715418f822e115c18d849b1b8e34c41c183071ad21e9c74541218012025403d801902421f440d683b71fca116c0e287e30636045c702818f04ee30ea0e2c009038a00620d6c1210012025400c81ad129a12ec3f1837f1cb912ee00481c5812a01ec03641ad9fca0482036c0e900da19b463d418f876e01ec0da81b302ce097435a8da117a239b45618ac10b9a0df42688a77127605fc27a8bcb212e270c0108a5e82430064004809500f6205474e8af915e22bdc6c58a0f19a624ec65d84f509e62e1437e85c70c7a19dc0c78009012a01ec27985c70d6a09bc090418f876e38f429d81b48243116c004807b09ea3f3c4a684991a620f041b4853b209606b2062c05b083d02f68648e60809f1a7c05e804f01ba15b408b9178809f1a7c06e804e817f2f2c25b404f80321a7434b80bd1c9e1a2c14f856d022e3e1c09980e9017e2d34090846904b6333c12e80c5030a063c2a080a7068212ec3ff804e82431f7c864847d1cc2061460d40bf817e2c8205ec68b0d3a0a7c09081c50ada006418d8137027203ac0888b350a8214345b687a50f5203a42bf86d50fbe02f22bfc45912a62d9a0e2c1210ada1a74345829f0afe168c36e85a50b3a398452c8cdf0389169634e801912960a0e6b5828314b1071600c81c50d39168e00c85998fbe165e21b90f68aff04842bec56d1f0d15ee1da8d0e8ae3325421b86d50fbe2cfc529433d8fa640d4380429b902a2be457880cd1366334c1388ff2831306240458058809f0cec19e893f11ba1eac3948313009e0a6a1a3c7bf18f50c3623e842d1af2368c73284810ae219fc2bd8349068e0c3433f8019157e2bbc37e86f90bf217b463986470c9223b44f3820e8af700642408e651b4635e423e842d0ae219fc51a89eb235a2bdc65d86548ae30e5c00c86e1129618bc763871501fa1f8c8ef91e70686141a2b1c83b147514f65bf81ac803f0d2c00f87f88a7739142d08bd88a5309ec03182ae82b309640ac8409238d051637381448a3b2324395875b128222b439e8629108e1d72284c6ed159114162f586fb15921aac73087e30fbe17ac37d8ac314ee2b2435591810f221f44867863b0a0a13cc27a8731122a128c074816f22ea2504465889b17ea24da282c03d090101b6074881718f646040668af915e219dc4d98cd304e213cc7f9806c89fb3b54438845518bd1376190849c8997256c2598c0d09a5122e31789570916259411481cf0b1a303431485b9115a13f439f91b48917162c31786db124908966db82ff05fa1fbc0848982844710d47ae417987ae3f9a06fc4dd08ba08941d283a9074e0d241a183970c5e132c06f8be1039e122c4a5822310de039c0bc83788917039c3178be1039e05443e1848b15de2bb463b8c9111e214c43ef84e909ff1b5460344e99106219206fc22509960ea41d3845d074a13fc4a580df09d113fe21b87df08fa32bc5bd44e98c5e2fc42bd8ebd17d505e6887817888bb08941d283a917ba137411283a5074e0d241cb87c301c22f848b3845d0dc21b6c245837915de1a146b8445d868608941d380e1075213743178397074a2f840e681830682073c26f80e7053205441fb845c89bf022c0c081cc89ab3fdc08d84d489bb0d2433d84cb0f862f9a26ac119207d132e11283a507522f72112c34906860e5c00483af0756132c26a8bdd0012032433d87c30449135670b86e7093a038419044cb80120eac1d78343072e135437384cb1c0e0c5424e44cb80120eac1d78bdd072e00241d784d50dce0eac0708321093a0d0c69b84cb0f861f8483e8f9489ab00241d783ab0996032458287c30dfa2e7c7ca44cb8cf61a1407086e701723b5a261c4a50e7512d626685bd09e512c63178b9a895f0e6423f44ad864e12ae60a89851da912a621b89d6892701c43e741e18b02210457d8a471ace33b445e851d03c21942248caf313a10e8621a8c1681930324304860717e2124461840c9812a182430380c918620e845f88bd7077a05bc7bd8b6a89230af404a42b58fbe0ad21d0c3a1003202543ef86070c123ebc5f8448f86562fc21d0c6c3012a123c37c866b0742181c3048c31058e32bc245448f812a181c304828489171f7c6bf40c9819233ca243c7d51fd511c61d3839b17a5110e2b48317026d0d4620e90cd17a50326303860901920d4433683a1012a181c3048bf11cc2296466f8fe308850d4604a86070c120d4436282850df110761cd9022850b2b24355828486a310743f18351102a02542fe85f115f22bdc3558cbb090211f421c83a707360fb44e0441d86a202542fe85f1083a295452c8a5b18ee337c65d881721be10e43de83a1088724bc5db441d890211f41d3839b07da43c41e7ca2f149a11221a8c0e906a10d5e497872286a33bec47742f580ba3312170c7db0faa2602163c1b108fa40cc24042c58cd21be20afc15f00610b06157874f10290ad61d89162850b39845f841b18736397a05fcd0d1cc1025604a80dd017d025605f81b10d8a33cc7fe80948507337c0e2414d8ef21ffa04ac609012a25641e18ed5029a469c5aa426994ea45345b386e8829b182404a83c31daa25641ab8cf3029a06c63048095079e385c05f8b55078633cc30381b1091a) (ReplayFast.packedGroup 6 0x8841e48bfe8197035c06580d7004200640ac894120ee210c234834a82b31f7c0ac8814869730b43ff890b0a69032e173801901960082173c94120ee210c0b7846905ce30b43ff88f514e9010600080790042340423e803f0082295c5048cd3055a13bc27987390b26313a173c94120ee210c0b78469185a1ffc53a88f32179035e00c802101ae03a440b8af90d560d2c186802100321f8c074881715f2264c5778a1905ce0b3c08182ed06020a846c142e78032008407482e70656052c2b6881715f21aac11387e315e2334c4c98a0f08923a9409880eb139a470c007815121de24e41cb91f1061d1126074881715f21aac11387e315ee32ec5768c891922264c5078aef18ee286421a86c31bb236cc23c8f93074a416c5e982ad05da1744179c2f307e90b9e0108019102e2be419587e313262bbc50c805b00ce01cc09880eb12720b3c17382ec8697006401080d701d2205c5788cd315f21aac08b834b0ada18bc87989a10892150418780d10a3d15fe15882af08f209941b983e48a3f147c7d845418ada43cc0688019004203a440b8aef18ee3f243ef8af119a62bb46488af90d5641547d88a69150a2abc28f800109a213bc2c984b70e3e183c25a80b48a3f038c5d844498ada1a7c099908116420554115434b8032008406b80e9102e2bdc65d8af90d562bbc63b834b0a3619fc4778655090211f41f68a4f0732112228dc469022e3a9427e86e5185a3c140aa89970a32086a27ece791fee0f544cb434b80420064074881715f21aac57b8cbb15de31dc6ec834a889702c4055855e86971b0c1f590550ba1035e06b807905ab06a400c41418c5e0be206bc1410c5e035c34f82d505f3252c77b42d580320084074881702b32be44d980cd0d56333475c40d7828218bc00c80210196252c37084691dee0a7c0c281591815032e3ef881515f2032c06b89b30d5633342f441bf830a0904782821a828301e400c80e900da205c2f685f9019a06fa090cf05018f07bc3bb90a0804f38d477f811b1681008600480c70242009c010869d12be15b416a8546804305040048121076e182c063807b0d8a368466d8ac3158229dc49d84f5112e00842d08735069e3efa013c141001204841db860b00f600642258c5d15ca0be44d489ad19d632945048cd3036a0ac47ac8027069639ac2d084b714c2299c6b38ced1e9e2f8a225c141001204841db860b00f603ec09389ad194a28246698ac7036a0ac41578f591aee0c3c0138e6b0b42400a0a0c0c700320a543f1800902420edc305807b1baa108c57c8af1141e334c49d84f5112e39ac011834d0b3e3efa090c0c7001201ec00c81210282112c014831920ee05bc41589771d1e002408587e300f6025436282f920e235cc26784fd1e1620443e0898113d643ac82c83da89fb2be457b8a0f132632ec1cf851a863300643f1895909fa1a742b6831889fb002404a8cb28897031c4ac844b08b641dc0b78c2d0956126447a84fc895725645aa889d231d112e0048141018e2564763812100321f8c3618f228283006409080c712b2002419681410955058626789808243031c4ac800900320a54090831b1cba00cc34e851f0ada1c5c7ab8e9f0a7e1d1c0b0844b093614ee24e840f16a9112e22584511c0e2d5476a884706cd00ce00c829512b2002404a83bb08b2210c3ff803312fe2334134403388b225640198ed482430374090451f90861ffc22c816f0a2f300460188cd18210b5e04a8eee83a719e454f4121818e006414a8959082e04820e2c7490f15048635489071206087c87a8e00818f002403d8019018e048430583b708461f8c5778af915e237545078cd3127606b472c84f521da38f444b80231e56401478d88b70a2e29843d887a105ae33b20a0d04d15c9048600c80c702421b9c0e2856d1d8e00a43f1810b21e61b542228423193e2be457689f313263244644911b04760c0c1d684ff20de074c0a0851f10a6069226bc0fd16162a5a223c4d709e5071600c809b018f002403d8019018e182c1db8446818f0714090800900f60064373853b0ada397487980e90daa1f7c40b8aef15f22bb45788c771b16283c6448cd31f9243b42a08ac709ea13cc0638673153e167c4784541803201ec074881715e2334c8768aed19222be45078aef18ee1f7c2f586010e362a743348a811e72339c05a453b838a14360748019102e2be425dc9b32071071600481c5076e182c00c807b088f03a440b8af915e2283c669893b055e3e0427a84f31796225484b8a41096e011c1bd8a6113f60a22183c15918bd07160e28019024203a43738457001201ec40b8af119a613d4279830f060d031e2678b0f018e2c72183c019102e2be450789b31d8e131409380cd01ba036453480eb17621a7c58e88070e3e393c2c784b6838b002409086e7003201ec074881715f2283c1e08aed191226cc5778c770c0217d42f58ec7098a2c0c588858501ba1a7c38a86b50dc21f7c459891b123e0ddc434871d20ad04860048019012a0484183819503890eae4d88af71fc50c1e00c807b076e3b0c3628ac3158239b466d8a771276133426784f5112e008478d8f2b0f621f543368b24838b00240908019012a01ec0e286c50df639b455f8ac915862af426684cf13c6362c66f8a77158e13d4183894d1cba38cc00c86c51cda134426784cd1fc6))) (q (q (ReplayFast.packedGroup 6 0x842c685d9193211841ca42718032009c354800100b20324138829b85ce1b0c3ef826f22e22b24355829a84e3032406dc57b076a1f043da848114ae296406c80cd19a632b466f827101b50a6e3da87c1019211f424081b1031210ac1d3872313d61f6414d40599dfe0a3408d808b030201644ea82e91fee07bc0f685dd0916056c2c685ab17f5009e00c80e90b5e009c03b84d6804f009c34f80010a1916be013869f01d2006406b857b0afe0be470a8be88aff03a43ef881315f226cc3558ccd019a03d674382c681af1a7c06b40278032009c03685af01e905e6188881280db0334302857f02f201b207ac01901d2009c066800101fa1f8c4098aef15f22bb457b8c771366264c3558c91197603d47f991c30902213c1fa84390a0e16ce54e86771f2916c626f81cd1dfe0614782402781d2006400080270c0a15ec03691810842016c35a8eff023606044ea8ff6804f03a400c85a5004d16be00c85a581920b1603b806c804f00041ee82c507ba38d40aa8153185a009c5e784d4858b000400c86c30fbe45c440985eb15ee137c65d82c51dfd168630583b5194e1202286c21f03d6138c286457f8c0a295c52c8a5b1276337c65d8815102e446474486fb0f7a239c33686770b92223228dc4710e4506f61da84b4831311f4240842b08e104a600484570a362e4c5d083bf052607b40de4113843e07ac14981ed03de088477f84bb02aa122c0948113052216342eb81888aab3cfc6b145418d3e116c4a984990a3f44345d0451d80120254672451b88ae0c5424a45178c5e1c52286c21f09760f148b5450587ba18bc26f44bb843e08840f68d4e89170f141e8834085d32c5408d8d8e813733340668ff280f31f5c3ee87228047032402040218d52137c77f401b92de16da000c0190042006c1d982e9004601e425a869d0ada46844a28b171d2a01ec730857b14ae29646528a0919a6337c56382b1055e20543998423000101e6010801b0766006403c848114ae29645048cdf05620bac40b40238042006c1d9801906ae026c174802100360ecc00c848b00f6182c25a80228917026c08b82e90042006c1d98019097615b41d58c4715f22bc450786ab19a611e421584310266008400d83b300b62c8415890dd1f0202a424544bb8042006c1d98019096b18142408a5714b2296c49d8cdf1976225c44a8815102e1bec744872f0b361f5435b85c8804715b41d58c470fbe2be45788dd5141e334c49d82af1aee0c3c27a88970d9a0a240118ffb20090eae37090b286e70554616409b8032026c010801900360dcc30583ab1cc10dce03c82e90042006c1d9801908921a741b986e1128a11a41b285eb169e300446587d118be205442a909f15e10dce00c802100360ecc03c8c4715f22bc450786ab19a60ac4157847906e610ac86e8f81019a122e1338bd30afe29a481844498c0a302424043ab80f2295c52c8cd3195a337c2798a370aaa20521b2c9451ded0d5e188842285e723c4477864b1b550ba6010801b05060062160c0fb0faa1f6c09383ab0e450af625a908f0dad00063a780190faa3cec5db800109a2299c81840d784423bfc0aa8153023602ae7278ff680831b0c1b2401b8036006401081590082035c00d8019004225cc4a0884302de45d43ff88f511f602ac0f4cbf5126e29d45b3890b0dd2196c75f404181ae010400d802103d22be435582bd05823e8c21b884302de45d405542c18ada2ff215ec1e915ee32ec06b80410036008400c917b0d8a250442191750df61ffc5fa85eb019209a4112cbed0a3907a606b801b003220543e887df128241dc421816f22ea02ac5fa8269229a2334424858d068214d42f088a51fc105662118fa715f1035e020801b0032008406b89730ecd03b63ef8fb281af1b14074881723022be457b85ed0d5632ec240847d019644d41d28429103d02ae5fa87ff0a2d010600d8079004202ac57c8ba5008102ae25d801a808302ac00d80790032008440a8041108605bc8ba8bf501f6049c6808cad085e10a452c8ac309023f6c1cb8bd301ae3984788851d1805035e4a087d119861b14282851d1fae242c49b40418032008440a88170f2201e421b87d91a0201040768d97220d032e21784ae8157143400d4085902e3f8c3d88356803b059c6eb401b8042007400c82bd0042006c00e807b0762006466187670fbe20546ea826504c6099c57c8af1141e1aac66982af08f210ac21889eb13fe299481884cf09a20a2200dc01d004201ec1d880191cc2295c52c8a09195a337c20f82af146e205440b82c1003600fc05587910e66260a00ec0190042035c065834b003a07a4173842315f22bdc3558cbb044e120423e83eb074a109c5e991b11469007600c802101ae032c1a591c10d520564042832b0fc6108c5ff8aef15f22bb457883690792286450789930d5632446448cd308d63ea410d8f030d6a05544e68c2d0262364411186ad00b62c846d9847901520e9400e8225059a0bfc15082ec844b28bc82d8b07055a0bb417981a4803b1f8c3da87c105d20bfc1128e83003a22fc27a84ef0bf224521a5c9571d8d07a63ef86c3102a3cc474e8af90bda1aac82a8f4882b3045c8e086a90a3605640428bff08220f2423181e8810b3bfc10f808503de07b466c85568197006404d80ca82b3255c317869d0e2a393c00c81550916) (ReplayFast.packedGroup 6 0x1aac669893b206e026c30583b51a4a01f423c8bcb086a109c4f58bd313ea2c4410e80711329087613687748137085c00c81b9004215b404d896b0dc200045f080db062e108c57c86ab090208741cb863b22ce2d3c58440178fc627ac51a899f153e13342798eaf002e00d45d88039060908760008021042e15b407480190372036c18b842315de31dc5f0809b12d61b841218fc115e224ec57c86ab206e087403e8cd30fc639947f38bd314ce2a7c59784cd09e63abc00b84b70e3e4362121c56d0d3e04cc38989cd04e22d3a10ec00100422f8406d8019062e108c5768c9115de31dc3f1856d01d217ac2f98b090e2606148b38669091623c447783e71fea36ac17980eb0c8e157a10bc019037206f40dc8605003200840008c8508462bbc57c8af718ee1aac65d80e9042a085a03ec8310752225a01ac035002e01f210bc60507d6407c37e41b98032008405587e3037215b487980e9102643fc57c41b9803202ac3f180e910262be457b86ab1976085c06486fd1cca12041f581b8842f006405580210fc603a44098af90d5600045f083dd061a08744cb824b08c2054c3128e350486085c10d424b985a0bec73c8185048227347828f02843b006464c80aa837311c480740ab8002008418b80ab01b715b40a440ab815611a405f80c901d2008408b800100321c941bf86b504b62e4c0f58292817f00040108c848157006401080010046321204dc4b3053e134a010c0dd0041022e02080188043000400c8021001201dc045869f01360a5420b895f0a821f84055860b102a2be4578899319a624ec0668dbd09e603642688bb1120e42946f040ab8042022c34f809b082e095a04dc08b0d3e008400480770002006404d845b12a61b842a08ed70e2a104c69880e901fa1f8c2f588e101563dc431c8aef15da2bc42c78c771922334c49d82bd019a3d6487684f30abe036476d864b0c7e23ba055c69f0dc202fa04dc021001201dc00c809b0fc202ac69880e906d2204c57c8af11326334c49d80db0c1613cc06c80cd1b7a13445d890a5104628d206dc01901361f8401080ab01d2204c5768c89192234c41b484131c2e022c34f80090dce03f406680d9017e1ad472785610b1e133c2688bb113e22c3c2668a9d10d237fa05fc715100e2fa431089551c7e058c02891d28157006404d87e10042002403b80ab0c1620540748aef15f22bc463b899319a624ec7ac84f301b209440668dbd09a22ec46b390a514c202fa055c08b0d3e008400083d90dce126410f81ef04962fa438a409b81160084004807700020c5476b8f1d0c1603a48dd8aef15e231dc6698f5909e6036412880cd21da13444f88d67153a2984459900511d5022e01080010116105c04d894701762b745d0409b803200840458295001201dc07e851c8117008400c806d80120254162402790e22fda010c021052202aa010c06d0156008400c800101b6009c5ff8369009610d43f0881515f22bb44c986ab192211e41d480fd1b7a029451a8a8301b2022c268855d0ac219142394027804202ac036869f00020a2c3708027186a122c1fd82590372086a013c01900960cbc370869f004e45b42308c1323262b4c12c83fd15b6047c060809b0455012e37083c50306119c12c821d009645aa145c01900da008405580db08462bc46698aed19222be435589930fc603f421a8b49193e0c0c23c836d075203a46de82cf131628d45e983d701b2022c26884ef1d22158206dc69f000218bc28283dd207e07ac115835d02aa393c28b895718260fdc1fe825b04b203040c2809b836e199c1bc406d81560a4400c80ab0042000404d8605193201b420c8bff08c20f140c187e303523a7402d86b51519026e00c80ab004200041ee809b17fe326406b409b803202ac07e87e301d2204c5778af915da2bdc63b89b313261aac6488cbb0136213c8e1848107ea10e42d989ea81af060c23390a10aae433c0e483730095009e0a9802702b902ae01080190002035c055828b0c16036a145c0010042035c055801905160b9c3ef8deb019a333406c8bb11f320b1a145c0010042035c05580770d3e0a2c4a586e108d20be440385eb17d203ac8508955024e059c09d853c8517035c0008021015615fc00c40ab8d3e0a2c055870509be40fc115835d02aa393c26a429b8dc22d02145c69f186a122c1fd82119226086a055c69f0422138c115811906ba05540554211a2d6459c10d837906ba055436d8b15214e06ec12c40d78032035c03b8211076a1122108c0d70192006416a829a81af0064010800101ae181425a8041072e11a421082d517fe0a2c0c1887b214216340aa822b04210b560748c7b102e4604336867715f21af44d9809b1539035e010800107ba085c16a80d708322ffc1738b150516060c43a8254842f3c1410b822881af006407482d501ae138c0f5822b06ba06dc84a40d787ba265c06b8469185a13f216ac3dd0236046481f800d219e09c60a88e5a81af25bc36187df0b6e17ac8b840278456138a010c019004e008403b81a880430084013408b8fc60c1423c900106da45a2013c08b004e1aa406b807704e2168409d822084e31aa412bc01912ae241c4818629043e19947278be904ad022e138808b052301dc16a408b84e2008601380010d523bfc0c0808b13aa006425d821f04420f1414881ef02aa)) (q (ReplayFast.packedGroup 6 0x1f8c085860b00ee0a9483889a9135a26c46758ca519a624ec57b83db1aee2a5c78587c10e46292c5838e7517a621ac1d781b5069e224a03fc21700fe00cc03680610012008482e856d01723a8480e4217842e01b403f869d00c2000483b80971e7e3dac4388ed51ac5085e019806d00c2008482e831881730184036807f12be1a742b6871a80ff006401980610012008404a81948067000403f857d0002018403680090042006404a86c50066026c560893b043a28cc10b839701722e8210bc459128e0c5424b8f4b081e085a10ec019004201840ffc0090c9a026a019c06100da000418a803280ff0004030806d00fe257c06e8ed6817314dc44a406d80c200240108001003203a4036832103fe042c05c87e304c208743058f7115de2be45768af118ee362c4f989931922334c49d80d11f820f6c1d68d250486254c12584dd09360e5c5d08fc3112a225c1fe89f110aa20c462f89eb153a1ad40eb83748497254c004860b1a4a1f8c05c810b064210942278d37193e2e841a18277093e11d402d8eb51aee0e8c5da424380da00840ff810b00321f8c10e8f7115da32441d68061000202e40748aef18ee3f040688af9132611147e484ff014a288210ec06100da006401080e903fe000405c87e304c215b419083d905921b9c8798eb709b907fe000806d0afa018400481ff0c16006403680e90042000404d8abf158631dc66f8a77101a34943e887df08b2090c10e867f01c6034477c82479762114a10ec0610002087400c42438fb61f54004860b01362b0c53b8d25158224ec56489f31b161b141cb8ba117a2425c44b8bcb07ce20c417089eb06ee05ac42f8239035e06cc0099062843b0c840ec833f1aa6085e87188f683ff0004036857d00c201b407480090042006404a809b157e2b0c63b8cdf03fe11644a68e5d0cfe038c06888f111de2034457809b158629dc56489f30fa21f5453a8b670dd218ec6928bb1165a114c463883703aa0fb46c38f1883ff006401080610012026c0e9cac319be03a4890406d81d201840048021003201dc03680f9203501b60e9801900c2000418a806d01ba3dba0e9c01900c2002403b802101d20ee203fc02100c2002403b82d680c30084000801900c201fc06d81590af9036e36286050df6460474e8ac90f821aac1708bba80ff008400c8159000201fc06d884302de45d44a087ff17ea3b1405188f316cd06e60118b8e80ff018407481b900fe1d9a0dec107176101fe074801900421b1439280210d8a03a4000807f229619fc098cabf159231dc35588f108fa12041a4842f0852141a03fc00107ba01845f08317004204c42748115022230f474d807e83730084495801881371b1406486fa80f3240c4658b4e80c301e4010809b15f226cc3558bbb01b20334030409b803201e40108d97102a205c3c880fb0fb6114c4c08bbb14b232b406683d7024d01864f880611e4901e6010809b086603e400c847d1a0203640668a5900c2261c66f8817102a1f0403c409b8136000406d8fdf1d8904964a088cb14ea24dc32d8ebf1215036e00c89730041026e00c802101d2026c03b81248137026c00c802101d224ac55d802101f618bc00083dd12960374093869f00b61c544cb8f6c817f0d44055c42908f9026e00c85a5003200842cc80e9000200b440b407f80020f74010903f001a18740a88f05202a41fc110402d81d22bbc57c8af7143231dc3558cbb090211f489a842f0852141c1a2834905da23ac6ca80cd0f3a07fa010c02d00120004010832101b6025400c809b052a01fc770409b805a002400080210642036c04a8019013600e4055842315de2bc457b8c7719a624ec65d80e9042a06e4098805b017e0a4a0dcc42315de31dc57b8cbb01d208545788cd31a4a24ec5768c9115f2264c50c87e301d627341fa800f037a27e44c381b9059e0ccc1d18bcd05d906f680782470b0906e64c48987059e02c4180855d099e0a1a05fc4f521da13cc05482510c19026e010802d00020c841ec843f00020084016832101b6006401cc009012a0102016c0bf005a000401080db0032026c1a583170ada0eac21a87e1102a2be43558479072e0ed45f09167075240dc5788cd3132604cc2a580eb139a093c1818305001e2c2401c8f74817f0004010809b005a0d2c06d8019062e15b41d584350fc2205457c86ab08f20ed41cb8be1075240dc5788cd3132604cc07589cd049a26f41818305001e073451a82cf176200e62f584d1007213ca016c019005a06f4016809b0002006401182e720ee05bc8ba80be82cb21b43b18534822745d42309077185a25040b786a91216317c47a8554817f118461687e31282032440a8e9d15f22bdc35e86ab197611f424086fd084e19a423885551e9223d44858c5e805b006404d802d0c0a02fc3f1881515f22bdc3558cbb022621dc7f38e8907d6074a089c00100422f8435491c102262ffc20883c502b62fec235900b0baa3ea2016c1650042006405f87e30136000440a8af90d56010474e847d02de250401686b5084a226c6fd90ce82cb02fc00083dd0042006404d8be10bd617b40e691c1005a10d46d18a1714b2337c8aa402d97c20f740e68185014647040c181cf20ee45d4616816506c200b48998555232604b42a3409b8042000400c81b9042e036c18b80e908462bbc57c8af11432) (ReplayFast.packedGroup 6 0x4004182800f1b8902de00085691ef900ce0008033002b004421a905d002a00e60088019003619a409f401b8002006c2b48039080602e436a80110216111400c87e1025e01847d18a531aba33ac6448827174e0f6c6d99001060a41bc35680b70c9e05b40d28b0713b2001407181e6825f000400d81258ad2004400c809f00c20cac09c40b9800200e400d8011003205142478f78807300e400480950d8600641ff8010816b01b419080010ad204bc09940398032006c0dc8001003600ce2b480110032008c0a5832b00c1006e008905d0066006c0a28009019200e2019c01120ba10d4019801580c2004407e801500ea0ec46364015800218ac00a80528067004400d8039019200ca01cc6c301fa00643f0814304dd00ce00880fd0065006e008905d00321f8400085650d8600e421a90f701ea037400d80b504de1be405c90cb098902f60648fa08067004421a86c300321f840008c1d152a2b245a585610abe09bc37c884d0179004601980010022159402784028067049400880330ecd04c6000856521e500ce06e8061002200042b28125129600cc34f904700ea348c7304125800200442b281250d3a2df2092c0190fbe165c019408582ae0062008c011010a03de18d80010ad204dc7bf812281630c54378849d08a23b52042c0330022002404a90bf00c100b6131883e802300cc0008011050a026a008c019010a004401980010c622e3c03080b11282210c8ba87ff044a2fd453a8b67014600b2058c6c51faa1f5476e408580660044042809b15921aac7308060810b00042b48631013e04cc08a8883097a05443b68dc0802300040088033019231fc777406b886e1b1c4e7401181ba00cc07b80010c62006400886a91282210c8ba8ec50ffe08940f4402d824a1ba2008c03301f61b1400c800101d200b40428011226a1bec37c805f902602f43cb8aec805b00cc07b80fb0d8a0064000802d090e017c336806b14a6296452d8d5d192232b465d80cd024e1bec06c8083017a00dc2ad823d046e11cc21489d280d7006401986c500be19b407b802d090e120423e842f0852141c1a48345019a02c40358a8e81630064019848108fa10bc2148507068a0d24362805f0cda03dc016848701f6000406c80cd00d626ac4f68abf024e1bec04180bd006e156c11b89d308e501ae0748a1918ee0bb414e88ea80bf03a409886f8802303ec3628019000201ac5298a5914b632446568cdf1976049c7f191350df61be4008805f08a602f45d880b10ab501ae00c80010d8a03ec0ba821708fa3f6c0a6842917a60b8451a82c11fc601ac02f818882eb10bc1cc80cb139e342c529866d0cee35743f38175047906268c08bb115da2bdc6488cbb226a1be40588188842f03ec36280190f7a1ec410b822f13022edc0a68a8314a6296c6488cbb1bea44d4239422f803200044978aed1e623a74648866d017a158210bc0190f621ef407d86c50002114c1708a83029a294c52d8c91197644d437d86f908e6062605e855a829b032c23e8fdb0f3103de00c80010fbe37f48559177175618fc7e980bd8b7e16443f340338002006401985650c5605140a6834b235e3de43ef831701d202f47638001013e22ac07b4145800205120a6c033011b03740a68019000218ac2b284050d3e255c4a58c3301d21f7c4098af915da26cc3558c91089602320a6c0010c560374029c0010aca1a7c55540158002159431591af00a62be44d986ab09023ec41cb801501ef0004315876d00ef00042b281cd22ce06047b384e11595014e0008565003218ac62391ae802b016c09380f7002900ce019824b0066002404a8019052a014c3e880e9102645c457c8af70d7a26cc65d80cd05ea03647ce86fc8067014c000814d0066022c00c80530fa2000412180dd00ee0b9c0c480e9042e204c57c86ab09023f6c23e839907d20f3a029c053045e092e18d806c845f00640298295001202541178b8519720872117c0530032002404a829501d202244a68ed7010a1bec37e8e250cd208bc05dc94d017608b68868b54810b2b2456189b319be131404240898fbe1b0c8b8405380a603241218089045a296c65d8b8504de0b9a116c117000215a473080a1062e04d2044c243022e00042b480c90266110c02d8c6b164e02240f5803308d208b46f18f050d45090e00c80f505ce03a455d821d81d2032406682f501b2261c63d900f0d7a46020dfcb3b0df903d6064826f159226cc35580cd011b0bd407a40538002014c06e807e80a700043188019011601dc173846903120cc410b82cb00a61cdc08c808d001a05440df90fa842f03a410b8abb0989085e0748b03010a2bbc57c8a1918ee1aac1768fdb090211f41338399079e0fb447788eb0cee20fa0c4c63119ba0f745b08997185a135203bc08b00321b0c00d8077016a09bc37c80b9098a32b452c9054817316440008aaf156e18442c18688816b2b2456189b319be131419e407780321f7c07480771026319421c408b800201fe2b4809f022e04ca03bc0190fbe03a44098af719762bb46448c9115f226cc361826f098a1be4542900f0b8216fc48d88b10169006e0008631003233741ee85b102b6006c208406d80023de2030c00117e100ce064808a80430324074881315f22bdc3558cbb03124032000c01900020084030800900da00cc10b807f2312))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc66f8a9f0fa6440a006c02500320044006808901720ed406b88db09021af435b8a5914b6337c65d8d8d2279035e0128011001a02e41da801901121f8c00080a10ad204cc4e684bd205e05e205cc32100d9022605c800d81ba003201cc019153a44f46d880ee8063006406480111b422b2456189b319be036406682f51b2e2ec42298e9c801b003400c805b0352000404781eb00b6009400c80c9002200e42348119006203a414a83b5011206cc0b3825f0d6a236a044cca514ae1202018c001011e046400c8025007211a40f580c903fa096a006c025003202240648011000234cc020878f00621af435b800d0fc603f421180d7163203640668af115ee232407a805d130e24ec65d83b50b0a1bf42cd8896801b009400c80011a661e3c01886b5019201043be808908d21ffc00684fb218e150c146811b01771eb41894031803203240088da123023a7456487c10fb626cc5db80d9019a0bd45d8400d800234cc2a287ad0f521484292854709f21df43ff84690ee2004400c893f14ea044c2c380bb0bce21ec006811f12e22ffc7f8890506c600c208fc31503b21d345d041138b1a22046a9830b06260afc08d815f001903d64a3912881af0064064801101d23dc48b88af915ee1af44d98cbb01b2033417a856e81770a3408d818c81130064064842080b31ff43d4893e8073032407a91830111009602c801900721f8c00085690296410c05d80d71cc6186c0c282c30049035e0008e7c8177000425e80070ad2052c66e85eb0a161dc4161907509c100e606e805900321f8c08980390cd2391c354403980b200643f1803900120cbc06b811f024202ec212846121ee1062090c059000233745b0815b039a073c19f8c052265047e00c8009072e0f14240908517fd035e000821f06de035a089c059019a036400885fb0bde03f400c87e3001200040d4842301062be4576803b0d5632447f385610d6e2a7a06bc00119ba12ec1e285b0807300e402c40c7902a365c229405980b202e205dc0010c36048456a40b980020c5c7bc408d88562f4a02cc0190172016402080c71d39016600c80b9102a2be435585eb00b203740008cdd0012023435a80ba80b3006405c8815091219a406e8af90d56004400491610bde17ac57b8cbb000233745b08059162a044c240847d02b60ea4215841117a613da05cc0190fbe02e406b80c78d6a03742348019000233742108113023e031c56a411f96c21352089c48b03da084206bc0b900321f7c06e8019230203a423480010842023402c8ad5134a2ffa05cc0190012000466e80110bd617bc2fd80b90d6a1adc54e82e11b2e2be435580dd01772d8464984d4817317ac00c87df01ba0236004800119ba2d8404681190236003481f90fb02a20e5c120907b04350236234808d1fee394c61640b7a04e025c0558bd2815b337c85d40a38866458a04bc3a90901023678286a504910186075901a80870ed468840398012005664c80188023004400a81308023010c01c8001002a02340b78097129a004476a887111ea24dc47d856917bd004600a808d02de229403080190022000400a8039011a41dc0b78097016e042c3628009015a1f8c04a894d017219a434880a311e61bd430c85bb10de09a455f8ac9158630644f189f3141e264c5488cdf0f1e43ac2b0855f152e1f0405d80d7073e2a14390872281af018400c80110002005401c808d20ee05bc04b80b702161f8c004806300de25e48398f628177075c721820f06ea05a409e40b9800202345eb80150072253450140b7929a30b425580b7228902b600a808d008600e40088029082e1aa405d408d802200e400c87e3011a002404a80ac811b006400880430fc6005401c894d000200a47bc845b064203a44098af9028e362c35a808d1e0a1a4c43786af18be1e8c0f888dc811b00e400a8043002200a422d80011ef215a44a680bb016a34c424689cd10e2411425e8c5f0c32198429f406980d201747b1404381ba00e400a801100020064726832d17e100e601c8043002a1d9a021c01100321f8c02180c91e86010c0648019002202340308e6114b2296c66f8cbb1e4e24bc6cb86fb1b1a21dc4c08fe8816f250430c889b1bf5023602180c90032004401c87e3002a00047bc832b022643dc074842d084e204c8b88af915ee1af43558cbb219a41b437e4043807200040924039803200440ac80dd0086005401c80190022044c03a81a8808700e406e80010c6200548ba846120ee30b442189410032044c485822518bd00e60468019002203f43f18015000203a44098af913661aac10e812709020374318805b072e265c0ad81cd039e30b40f6818503022d04782858d023e2d7c29186668067268c23e401b8792035a00ac011000200643f0801b0cd2005400480330086111408586d5005200e434e8bf101d2038c4078aef15f231dc4f9899311e23cdc41c8e2280870054004801b0cd2004400c87e1028a02540fd4033802a002400d8669002200643f0905d028a025461340158036004400c87e1086a005408586d500660a7c34f85bb0ae232545298d5d19d62e9c7e5830506fa010c3a98869160e038c0024033802a1b540088019003619a462d4015800200542b48019002210d400d86690fc200cc34e847d14aa294c63b8ceb1e72018486487bd17ae02dc09980eb139a) (q (ReplayFast.packedGroup 6 0x1e006869f000215940098025000e03dc0148030800f00940068001080200643ef8009000e01d4810800d0002004c34f803a80632b7c7274025804a004400383b300324684009800d0d3e00042b286dd0db22b82012c013001a00042b28011003200dc20240138032001c006869f0002159400984010e261f7c012805301ee03ec5ab8b188027004400c80070766004c3f180a3004b003434f80010aca00943898b8d0c3e07bc4aa821f06ba2b8c0b140138022001c1d98019001a000401880610bd618b45c6861f0c7600e402080451d1e35ac52b8a59194a24ec66f8f1f112a38f45e5880f105e0b845c189bb035e06cc009814e808b006400884370fbe43246c94041801a00042b28041205e220c28081328073000400680610c5a001c07d8b57024e32b452c8e60806300e4012400780220064022800d0002100400380310aca1b543ef80530afa3b5c07d895f1ee203a404283b915da03640668b4700ba32444c39177215629c48ad88b3116201a2029d05d00510116018800700220064022843313ae294c52c8ceb19be1f8c0858c3e808b015c0188007001a1a7c00085650afa03ec0298045128a3d6a02bc031000e004400c8001001a159402b843313ae294c52c8d5d19d6322466f87e302160c0c05281e523860b3c0308b8d0c76020c87b90b281071b547e6823b1a861c8a030c00d0d3e00042b2871280af00c4003800d0d3e00042b2857d01f6011402989450e222e345c88d3280a7006400883b5090229646568cdf01b20bd40668d97048e3dc2022c031000e004400c8001001a159436a84370fbe055c52c89d6800f003434f8001000e00ee72784b9000200342b28546800f00ec05c8001001a159420280310d3e1c4c5c6804503de255410f8413090a3aec12d800723a50116000800d0d3e15943898b8d03de184c01d803108ae0c5471f825b023604643e58193011e25546a983bf166100ee000800d0aca101400880190076011400680010aca00c434f871300321f8c000800d171a07bc00c8011076a159434f8955043e0d742408ebb14b201047ff4045803200c40088001001a1594202803900771b84727896b000200342b28f28807300441da8001001a159434f87130bd62e340f78955043e04ec1ae8481162a295c70d8e3e806f1b84727896b1e5100c6006869f000215942a1800119ba00c400685650266048c316869f0e26030432d82c3164500c600c800d0002159434f8009006218b438980250fbe10dc35a80fb010a447a018c02500020034316869f0aca1c4c36e86d90b1a02bc0aa805715950096000800d0c5a014a006c01900220094362800d1e8e00c43f1803a801b00943628019001a004400483b320f600e401b80450902296452d8cdf1976365c40a913705c2453a022c001013e15a40998111110612f40a8912f0a7d00e601286c500320034008800101f600e454a8ac915f244dc37d86f91b2e2054785892f0bf60b843918a9d098a190c31f89a90ab635744bc8045046d010600084bd205d00e60088ff90019009600c800d0022009406483b700720dfc0208061052a1f8c7a388150d7a1adc57c8af115ee283c49d8cbb112e22546c68a9f04ea2c3c38e8267127a21aa030c039001a004401283b70192006404186b71cc2295c52c8a5b1276337c65d88951b2e20547858d8d0b9100e60068011004a0edc0648019084201843f18f47102a1af435b8af915e22bdc6c589930d5624ec65d8897112a1bf42cd8e610072033c54e8a3918b202d471e8bcb138626d407589cd1e8a003c1bb814f2389018600c800d004a0324210800100c215a408b813301ee016c593822b0276378a030c0250032003403a80ad052a02240748060815b00c435b86bd001a00441db80c91b06140c5648b1f0dfa3c7c2cd80ce811300340088025076e032400c829508ae03a440b918115f21ad46c58d0704b9009600680090032009400883b306ad01fe7fc8af8804b0044006800907660064000848114b232b466f8d97125e3c2c39184c500fd00360068019004a1f8c01b8059801202547a1403780321f8c6bc80ad14b10096006802500b200da041c8db0021016600886c50077236c07b4037804a0c5c00081d0804b003400c8011004a03e436287e30062002404480dd007644dc37d86f90bf6033c321863f104e35842af4025801a00943628030804b037400680090112009407d86c50022000401d91370df61be42f585fb019e18ec321863f01ae016405d87d10ffa37d42938a95015226cc4f98127046e036401b808280b31aa40008cdd001a00440608b6d023a03bc464805100b2161c0798bff078a21ec7aa40f38e4e24147f8885107a2072a02cc7290dd2163402c8def078a220205dc0d7001a000469986a90a4a1eb407780bb056e1cda077cbf508be10640a98e08817702ec60740d78d5215142a1800109f500ee00680fb0d8a002400c800115922b0c4d989f31522337c06681271b2e0364041803b006e457c2b0855b046e10a42298e4303c6079a044c6c50032004406b91370df613dc21c85fb016e2a7452c8cdf0111035e00c801115922b0c3558cdf177602266cb82e11ee1009607d86c5003200440fa892b086e1f7c07980250bde17ec0748f2d019e190c320809920ca247a012c019002207d421b80f30bde17ec23e8f2d14b2) (ReplayFast.packedGroup 6 0x34756430b801a397208ac00d02290c0600689cc85ef003459042f5801a0c82043c00d010d027e006809e8143003405042e9801a30e2173c00d0ae50b7e006857685bb00342ba4149801a052216bc00d1909052e006814a85ab003455c42cb801a2f82149c00d05250b260068316858f00341924137801a04da162c00d11050b06006831e857f003419342bd801a211215cc00d0635045e0068116856f003468d42b1801a306a152c00d1a390a7e0068c4882230034088410f801a043a096c00d02590436006810c812300340484093801a024a09ac00d026904e6006813880e322c445a851a80cb01c40328bb0853b00342b984048523059c6a3428d88f6328452b893b212d06260c48822833f32f4876819f0bed00a6006802885170e8c7584285801a15cc7c2428381be247c49088b506e2141a140c0d7176109ce07980e10b0909c61ea8e3684df1dcc139426197f2286a12fc90b1eda18a44568eed19b1095e07783ee841b18bc4a58bf507aa211c1064251882e2564205424f91b211541e181f2849b0f94279424b8d720782124c0c509dd01e63848078848f393c73c424381fa13ba0d8c1b110b6427c52b423b807213d2117c31d08b21fec24e849b1a62104c1c38383194624dc3d58406844b44c476b4081928a1b8412e8081030a27a45bc88cb232908765d1893505ed085e4af8884842320c44f5405184b6014412c420f8d42240a0e0c0c903820b1a035c0c9076201aa105c9611ca907ee04180bb03f507f632c8b8c83f7032463d4133819204ca0fac0e3011d07c61888f7083d31f54067855c8233051c140811880ff01fc40b405180a21aca0b9c18302e6345a0f3c1d71fcd079600f841e83c7039c16f41998d42256c0cc876882b7122c0ad41cb819206ca0ced137039617ec54f80dd0339072e37d86fd0d76072a0e0c1c10df5075e0ea91ed03a1075606e90ae83a31bec37e86b70d7a072e0738a9e83831bf407388c2837b29640dcccdf002906d66168e78835f05bc06e8a9e815f0ecc1888c46814b02bc0528bb68357007c15841a9882e2c144ae831d08ae126a0c9c6c72345063638c868d171900061a3800081bf037c000418988ba00020bec3cd000105e6261800082eb06ac000416f82fa00020b4c20b0001058e1c4800082bf124c00041598b5200020abcbd5000105363e48000828f47ac0004145a17200020a1c9af000104fe4f28000827b32ac000413b8f6e0002099ce81000104c687c8000825f202400041278f1a0002092cd9d0001048e1b5800082432ccc000411f9e42000208ec5790001046e358800082332b440004113989a000207ec52f000103ee295800081f314c400040f78a660002079c681000103be251800081cf19d400040e58a5a0002071c50f00010386338800081bb19ac00040d581aa0002069c0d30001036628a800081af144c00040d1894a0002067c511000103360728000818b129c00040c181ce000205dc67b000102e633e8000816b1f3400040af8f7e0002056c7bb000102963d9800081471f1c000408f8a720002045c685000102265f78000810b132400040838f860002040c25b04ba27a40c1916c80ef1b247de40759912172c65e406d8dce1c544038be909063852034c0c9036a06cc0348e4509e205fa034c1b5036639142e784ec80c310645ff8461004d01760f6848a80af1a8438b40558d4214340258bfe80a7471c2c585890d1a18e438a40458dc2122c0f68ad304b2443c0e08ef68073000425284a312f900de23c8c451f89009639b8d6905ba29f200cc2b91bf2122a00acb6b0001004626984b3221d00360708000800f000430584a5179630dc64d4001802a0034000895f0071000600a8009003200dc3f18007001a00440008025076e1004074880f01c62bbc57c8af118ee283c49d80d11f823f2401dc5290bee2ea2012c015000200342b280250142015200ac019006e1f8c000800d0022009400a803b0766011434e894506523e5c08584331ee6294c52b8a5919d6282466f84bf2002470c0f282cf21de01bc71140458022006401d8025006e1f8c074832b101e01b47cf8af880770004006803b002a011201dc03b0032056401b403b800200940508037003200443f1800d00da03a401d829f0586203c8b3804f90fe2be201dc0e9006e00643f1803b02f1005600a80368077000401280a1001a15940088397076a18b40e6871302ce1ad401d877100ed00ee01b8ba71abe35e201bc00d000200dc2008001006e003401d8045928a3b2a01dc01100320a0c01d404185c242da01dc025062e0004050800d0aca04d40278e7d110500e60008d75002100de01280f7000e00e401b86d500321f7c0088437076a11f45298a5714b235746448a0919be3f2c6a281e5007601143da8bb70082018c0378bb0808300440038fcb21ba3e040de8f368077009400680010aca028418b8135000e00e436a8037086e004423e8a531aba3f2c52b8ca5076a009400080eb11062f9488d823d001e07546c38169000a180c4ce80811d6900de012800d006e1a740008565013e39f444181328073003401b80190fbe00042b28295004a045c03683170116398452b8a591412337c40782eb018a04ca01bc025006e168c07b4037804a03a400c87df002201b418b831b006343246b5402581ba001a009c85722a5))) (q (q (ReplayFast.packedGroup 6 0x7ac197825b030a06dc472822a800300d405d8001006e00ec0978bdc807700d436180bb024603a430286f3157e2af463b8c8911de23c477c909d1f9a20bc0938bb714f232f40bb817c806f000401a80bb004210941898437086204bc5ee80350d8602ec09180e90c0a1bcc55f8abd18ee36bc2dd8cbd02ce0952000c0e9004200d405d80c9037e22c445986c3024a2b0449d803700022f7201bc0c9076a3f1201ac03505be0b04186803505be008404981230762030403d8037041610dc6548fa314ae3294504803b0cd203cc070831703562e0201dc02101d210dc7d18a55019a294c6ae8c770daa23bc45988b501aa34ec6a040378126048c01a82c105be00dc01d408d8862023203fd0ed186e17da01bc07b00420ec4003860b01d210dc36a8fa3051a06c452a87e50fd631dc01b80e1024d00d6049812300fe03040cf803500421f7c87b81170c5e1094123869b02aa08ac17b8cff09f9067e0748021102e2bb46448c9115f21aac3ef84370daa11e448f844b074a0e6445a813d09a2041c2b0407f81d201fc010403581d2008440b8af119a62be43558a0f15de31dc3ef83b100f6375423c82af21da0f041338431085609fc01a89b88127024c16f8310812700843ef8f7115f22bb43558c89012604bc07982d7086e1b5423c891f1242037c141839d03ed04be3ef80211ee22bb46448af90d562bbc63b80e911e20cb416b83130daa11e449088870505024e091812f022e067c1b9866901160c441a580870526024c0f5822b043e2d641ae8b150269067e091812f022e1f7c0108f7115de31dc07488f110560dcc06083110696021c14981eb026a063e21290f6826b065c6c7825b078e0e4c3838703115904be2cc80208247008409180bb025e01c47a6809f022e063c16082dd0269063e09180bb004204bc0388f4d022e027c36180e912de1f7c7b88aef15da2bdc0608c77191232ec4788dd90de617ac2ca818f0fce16ec2e0909b182e060c21284fd11ca091410d81531226094a0c7c0e9004202ec5778c7711e223bc57b8cbb15f21aac36183b31ce611e42188dac825f2f6c05082c9004203a449582b68247048c160828482470b9c3ef8f7115f21aac097862b0246027c01080c102620c4c162847902a22ba2091c12300421f7c7bd8f70821b269c086412f8042048c17383b312d6468409d4123804204bc0918bda830f0b2408b836e825f373416482e70619048e3ef81f1004300840978b05057e048c0c38963182a26140608d308247008409782bf0245061e01086c30176002404a86f3158224ec5618a77157e31dc55e80e9033e0de2097c1d30041048e582802f85ba0892010c02105be048c15f8967005e04bc6ed80a7028b030410540a7801204e40538e57026d04be01082df12ce04bc09dc0c1080904be1bb802f8042259c16f80091a9204bc017866901161c5c38d85d50c723a7c2d5822b031d04be15f8fb6805f008415f82df005e00ee08b8136805f048c0108d490012182c074807b076e001c5e4882f005e23bc59c8a7702be3494548883112ce0afc16f86d5177e1f446458c8d10b6215c21e818717a627ac09d8145016627c2017c8b111663f1448a8c428043048c00480e90fbe3dc45778af915e231dc507899319a604bc06680d5004201ec87681ad078200bc4778273130e2f4c21d8db2805f01ec87688b521e204f4300830e8043048c3ef8f71025e03540668af112762be4507800905ce008433480f301c2100c1db803a80430e24173812f005e0304010402f8fbe048c7b88af1127600241db85f715f2283c5778c7701d223bc79c8daf116622d41b58235034200ba1c4c12f06ef03040144225826e043c1928138825f0ae4094812f0012048c03d87df1ee22bc466990ed127603a4305828b131635dc64b8d25203209ca097c0c11e3904a615c82848247002411280bb0d8602543798abf15862af463b8a9119120ddc5ed812917ba03a405d88ef116223c46ec87f10d863be4418882f019a2454643856108820424091412985ea089436180bb001202543798ac306ee2c145ed8a77157e31dc08b80c11dae258c08f812900b635dc0974377844a074e36180bb001202540e986f2844b0bd4112837706ff0b7c0a44379851636ba1bbc22505ea00241bb837307b21b9c0608e4086ef0bd41a843738c1603a43ef880d15de2bb45788c7719a624ec692819f02be0a2c6d7827306e303544c3436f85ce028409a422585ea002407486d5018200a41128f1d050a1f7c305880d15de2bb45788c771922334c49d8d25033e057c1458daf01e609cc0a38987020304042af436b91623f121b1ca551b450d8623c80cd14ae282406a906886af016c098407181923792010c6e71ca9000605d80e901920d5c01081bf0002331c3ec807086af02ec07480c90042243c0df41d985ea3b3c0ec435185ce028409c427f91de23ac139834d17a500d6520827f0c0243c2006c00d00690d2e0068b92825300340944349801a1dea00bc00d002d0d1e00684ac831f00340c74345801a137219ec00d09d10cc600684b0865f00348d542fb801a0bea196c00d10c90ca60068b8e864f00347014325801a2c9a190c00d18790c7e0068bc0863b00347cb431b801a371a18cc00d1f510c5e0068b9a862b00345b74313801a3c32159c00d05650c460068f86861b) (ReplayFast.packedGroup 6 0x25400983b70002028c40b8aef15f22bc45078cd3127617dc44b828b112a215c03a807b09e6057c0a683c1055e13d4023802280eb002402c809500260edc051881715e224ec44a85f715ee32ec5768c9115f2283c00087df07761b0c14a816f01fe1bcc29480dd1a3e1564067814700de3ed202cc009002600044af8059057e030420b86a11c3a26641c088de80b300044af801300120edc0518059052a1f844078af11276030420b86a1053a182c87440598146004c000895f00120edc06084170d4200ec305881721a62bc201dc0290251008e0778a0b01ba092a00bd0891129004e009801717b9008616f8964802f00840008013058e01648038435002e008c3f886c300860b2c8e0802f0c0a026c23c8a5314b633ac6488c8900ea32ec1118fcd0d5a1bcc07f885b01ba28045968105118a00ec0a141058fe204ba07fc1af0de5026e14f815106020d22021c3b501923592011c013002e02e400082c700b2401c010843508fa296c65d8e8917b5005e00982c700b20dfa009c0590042000400980170086008c16583dd238207345fd863102a20474180813080871b0c3f08174802f004c02c80010136005c16583dd02d5005e000809b00260164021800100b2004c00b8021188e2be4355843508f2026c3508aed1912255c3f081250d6a1c545f488fd119e0642021c6a112ae18a472788a30e29005e17a83d91c31004e01087e10146204c5778af915da2bc457b8a19150e264c3558c911912334c65d80ff086a010c3618127074235140b7885b10b205dc30286f301aa11e406e83a9002e28e400989bd13fa04120bbc3a110b21b0c0b784351a8a11e444486f301ba28e453580f91049010e02c809b00021a8402182cb02d60f145ff84ba82d74704350916b039a36fc18c40438042010c07f413985ce089207fc09b00421f84051881315ee32ec5768c8915f2264c02c800100120bd420b82170d8603240b786f30cd2037407f84251c2e305c1a1885b10ae216454f8a01146a04be16689bd020b0bfc084828681ff0bd428f8494813700843f080a310262be435580590002368c00482f50b8a257c064815880b304145ee809b0042041402c812f0daa03fc30291010df503fe16582c705be04e202cc09b00420414222800113ae296c65d812f0c1601645d782df12b61a8475140598c1611144eb8a57194a0ed47e1844513ae294c6448ceb1aba1fc436a810b174e3f3402c80ff060a05ac7ee412f820a2f6a006c00d09e5041601087e10ede026a07fc0ff1f49026e1bb802080b3041484940218592026c01082cb056d0086000805905920084097812b01362c5408b86c301921bec5648abd0d5632240608135061205dc6b487d1173a346448f8b1b115e096c6c785e10576275c0ed4177859204bc09581350622206c16a4135962a045c6a9834103da2dca04dc05917ba0164060809b06220b7416580010592008409784370d86181437d8ac913e61aac23d833d02a2047c617829e813701645ee802101362b24355800105920164254812f960a401a02cc02105920164188811d01420ada093caf915ee1aac65d81c080b3028c49587df00b20082043cbd3046100d607186f6804300040438001004200d4076412580021a844ab823280270004490891f07e227ac00989f50e3e1e7417680cd04d9004e42d8bd3165e004c46280d10c8207d2080c0d70201048e26685f502da174a07ec151067902c65a2889480430b244af8021016230d43784035800200d4043c2df12b61fd201ac42500020b240108437062600d44ab89650592030416b86a1100e393c314811f010e0a4c0f58134806b00041648425004210dc01a83b505ad00d600082c9084a008421b8187188e2bc449d8cd315da32443ef8313006902360468584806b0b2406a80cd023e0cb402d860b09ea225469280fd122e04342af402192be12744cc83bf1da900060108001086a00d405d8a16812713440848eb31b65024604f8397076618c40e78151060204c408f832b05b900ee075811e806b00ec01a80e1011603cc0108001086a1fc40748091024a294c52c8ceb1922337c06680d51b6631bc4f882df153a1b3c26680750ac2042c1054091807600d407080f30cd2008400084350fe203a406680d50122294c52c8ceb1912337c6d98c6f13e22a74367892110b218ac18b409185ce00ec0108001086a11e404883b10656027c09c403b806a00043f880e9024a294c52c8c9119be31bc16f80f909fe0c9a01ac021000210d43f880e9006a00ec0498c77019a035447788f1116222d40928a5314ae33ac5048db3027a416c06f88391b6e0aaa01dc0350042000421a87f101d20e641138d1114aa294c52b82df18ee33ac50480cd01aa23bc6d98a2d11622ec407583571f6900d60108001086a03a40498c77024604945298a591912337c01d8034824b00846d18000824703a4010809318ee23c400084350fe203040918a5314b2322466f8c6f05be2f741938ef9105e1b54643412386d2008400084350fe203a423c9037072e0e6c1b68bdd059618bc37f899716c20734075810b048e0d041fb8298812700841b18000812300840008435033611e201dcdaf024e1b3c7e6403598de2f72000c021006a02ec50b80350176048c01080011e9a045c0388425018200dc15b8131023a0b0201bc2f70122)) (q (ReplayFast.packedGroup 6 0x1d401080350172285a043c075006a11fa021c01300ea00843618035017a008c02182c100ef2c540b54073a3821134867827080d7156437980fb09d501a600b8c31008701d401a80ec806f133450940358086030401180750626109401080170002470401b8d8f211600d2021c07500421b0c00980c90a121bea01fc9c9013a01a201ac5190399008600b800112ae00d435a80210162145a010c03f002601d40008023002e0ad4010403f806a1ad40118075002e0004158803f0c5e0614492403f806a1b3c364801300ea0004011801700421f7c4b282e7102a2bc466983b11baa01ec12b8263011900d600980750002008c00b80210fbe2594173881515e2334c5768c8919222be43558957007e248448f88551f4618bc021806b165a2c3c039803507ce0cdc66c808680e7156426784af10d1010e0008023002e00843ef801312ca0b9c40a8aed191200fc4908af119a6324426685c110c215641878eaf01ae033c06280d1130500fe00980750002008c00b80210fbe2594173881515e2334c5768c9115f21aac21a8431085600fc0218fb100d725941738aad02fa019c268830f09de03bc307404399a613342b0855901ae010c08680730491010e2668cd300ce090a01fc81515e2334c5768c9115f2283c1d88dd500f6095c157826504ce098c876811913d6157c2ac89ff007e133c144402380ea005c0098001086e1b5403b806b0652008c3f287eb186202540928a5514a6296c6448cbb03aa2ebc01c85f9153e2cb45808b0f176e02d4846883d0666010a011c02300ee1b5403a843701e203fc0928a5314b632446448cbb0202247c0ea8baf0bf216144f08fad01e201dc0928a5b1976075407f8baf0bf216144e58075086e294c6448c171aba01ac36a80990472041c1034125992a01d207fc06b002e0ca461840f180d601dc00b8075065210dc618809599960faa011c075004601da035c07700ea01ac0094077802e000403b8095066202c606086a0812b25cc03a40878e7a071443440778002005c36a8075086e004c04382df012a042c7d18a531aba33ac64488270fe22e9c18183051242247c03b83f302da1e740d288c515662c1a04ac2c11b85021e03a80130762468203ac0b10012021c04a86c30002005c4ac8075068e311c57b8cbb0de619a45768c890fbe056420b84251c2e247c42388af120102c60048087012a1b0c000801712b201d41a38c4715ee32ec37986690fbe056420b822d03e5021e000801700ea0304350825080eb01d40ff8b0480eb000400b837700b3256415c80471c0e1054725404792b214ec4cc4043808e3102011c0b91e99005e00980170766008c07884350d861fc402186050162216c42b885902ea225c23c8a5514a6295c52d8a1919d632445048cbb1b6605bc37980dd010e2a7486e883500e6399c0894043824a000402c801701e2008c02191c100ea00bc16e809f01fe17ac18a813081ff03c43f880230d86005c21a801307660004094812f02ea225c058847914aa294c52d8a1919d632446448cbb1b661ab40b786f301fe037459680871a3e0cd401a8558825f005c07884350026008c1d98859044633ec5a5412981e21fc401186c3002e10d400983b310b602c2043c017002603c41d98001010e282c16680b5197d049607880230026005c1d980b9233903c602c80230026005c1d9800101e2181409282c1025204bc361816b084a118c58a8bff02a633f46c086f282eb33ec58f416b822e00dc15b412f802603c40118017076602e46824129804625b400b41258026005c1d980a3102e2be43558479004603c4009801707661814051881715e224ec44a885b21322bdc65d8af9141e10ac48b80ff140228d413190dd0556019c87340f180ea0b0401780598026005c01180591ee6296c65d8a53191233ac6ae84370d8e0ecc0c981e300d644dc06e85851396088c3f88ba710b603c202cc023002e10dc009805909b21b1c1d9807f0c0a273a03fc2dd0209008e00980170766000406086a1004601d416f895b0332132c02b8b1700f61ad4727807f0b1e049421a87f10162215c23c8a5314ae33ac6448a0919a636cc3568e1302be3cbc0818e22824f071c11582f68047000406086a10026005c1d98437024e11bc094802305be256c38d8717162e1ad42ea87f102163a7c37780b10c72197c32e885512062ffc23c821b14a6070c0dd8ceb18960e52094c017024e11bc00984370002030435082e70046256c823871b0e2e0f8c4eb87f10daa042c5c68a530cba35746758c8912062e9c182906f05222ffa011c1270fc2008a093c00101821a84093805905be256c160871b0e2e175474f86390619036616980d90f41049e00b801307660a148d082c0824b045c1608136820b0b046a540af814615ea03ac013015e005a02cc017222a004a023c3351189008e0098017086e0ecc8b140178026000400483b700b2025401182bf12ba2c1406081a9082e3874017849b00f6109470b834306b2005c02389070cd21b0c3f886f301622afc5648ac31582215c5078a77127614a4709815f09ea225c07781e11415011e009800900460afc02c8b05018200bc03d80010352025477a856b0515005e01182bf000225740608e1d00b22c1420b849b1c2e0d641c084250026002404a83b70b761afc42c918b115e005a011c00900b2) (ReplayFast.packedGroup 6 0x1e000800700461b84015808585be015e06080568057000400380230dc2001401580c10d420d942f580851f362d3a042c81515e224ec1da8897112a0004415808508c2106448340858002215429a8c5f11920822040c2e7031a022a029c293069500ae00080070046021423486e1022e096c015825d02ce001402984910101021600086e108d2045c12e91db16f206147a040818766182c68a40538002045c23480af05960202011c001000e001401183b3010a0b7c7c180530866023403d80c10d423a3438b858f0d6a042c799827d012711dc5298a57192228247098112811b000474a868d0d323db42ce405380020214029408b80020b9c7664085804601e600283b3149101de00082e70c5a0d7c18e40238002001c01182df0579008e0028351004610cc40a8af915da264c3558c910216058c1d683db08f240dc1d48bd3146a16142ff80ef02fa1344757402380020d44003800501821a841888023059601ac5fa841900f22d82035c0010596013c5ff84111aa60f143a090e30ffe23da027c32d058a05441104023809e2052009c77d010a142a003c001000a004c3708023076600c416f87190e2e01ac09d80c10022443c03d85db0bb2001c025842508f2294c0668ceb026e03ac711404b80021b8412c81ed193901160008b7904b100ae00086e105ce1c640fe87168047004c1bf8013000a011c011801515f22bc43558cd31276035481b80c1005611e41cb83b5059645ac8b3910f06923c0c180402b80021094213807500960b2c022916b05f6459c1a49133221e0c04015821a80eb182c0af8d2500fa0a3a011c001000a1b8417387190e2e18b45c6818f0045011e00086e108d2045c12d80c1003b07ac149811e80270014009801d0766011c035806d886611e452a8a5302d233ac06682a680d70004029c2df1779011e00e8031800a020c018401d8026011c00e82df0182014a034ce95221e1a3c36e859c80a70004085800501d210cc6bc8a5514a631dc6ae8ceb19220f6c18183ad02c60b44029805991e223bc4178c8280a719a4079871711221ad44134047803a0b7c3fa401d802600360068004802f3a6c609400d810620345788cd315da324457c86ab15de31dc87b80970af602dc8138bbb085228d44cf800d04e623c46d5817d020e058a006c5f3099a0eb40068eae8027000417382851f06387c002c001000a004c02c801706ee259437080c1025a1a8403640178002254c0238455089e3b545e14013800200144a980130dc2116c01480c11c9a04b403682db0e120f0c822401380260ddc15c4013800200140608e4c800b00044a98005002e1b8422d80510026105c350849b06ca04b412d825d044207bc2ed8eea802700044a980170dc200d4002803b00a20b7c004801300f60a9422d83b700a604b4051825d003a2a5a029c0010026116c3708953001212744cc8ed5081e0e1402940518002116c37089530eae015c38c8c0d0bb61764183401385ce004a021c00108b20ae424d401786ee005a01dc00105ea3b8200bc001000a254c22c82b90936030420b40138002254c009868d0d322e347b68718800b00044a98009002e1b8422d82a500520b7c1738083101a2bbc57c8af1141e334c49d815f1a4a00d401d83b700f6425c44a8bcb21da35dc0d6885510d6317c58388af1472292c06c80048077000422d86e112a6002417a834517420efc44283fb07fa46fc17440358002116c15c831b022e126c12e8353070a464a014c00108b61b844a980090eae1c642d38023023616342ed85d90e9a3272011c0010cb2195c010c05118bd005e0008953002e0afc16f831f1b3e2efc05387fa802f00044a980090106005c173860b101a2bc4669893b1a4a03040148ed708b20ae41db807b093635dc6988369192e3f4414489891621005e0418009002e182c4068aef15da2bc46488cd302be349401080290216022c0b183ad01a6261c5f98089210e1612010c0010012005c3058083101a2bc4669815f12762bb4648895308b20ae424d849d072e225442a8d270182443c76b8d310e2e01ec1b486b509e6112c1f28c96802f030401d40138002254c76640018002004c00b807500460084361803500861fc43ef82c1017a02340398076808700d401086c3004601d400b8013000202f4034808d00e6010c0498013002e01d401086c3006a0004034808d004602f4039804300d6027460b803d07320e9404c8753099e21840598a25145228246698a93055a13bc2ac826501de051a04cc013004201a4035803d013202c4678803681671d4c26782ff22fa3dd450680c5132213ba058c01300421b0c034806b007a026401b8d350161026601a80210d86004c03a8017017a01a40468001004601cc021806b013a305c1cc8098816313342f6855901f21bca04ec03d07320e945a18b4b1432283c4c98db322fa0a8404e827d0129027616682cf0279025617680ad010f02d40be8bb680d7023400080170046004c03a80210d8600d405e8073008601a40438a5314ae296c6758c91191228246698cbb182e36cc04a806b01321d4c17f830505560b34059905a813321a40be8b0e80d713342f6806a812b00d4009808714a633ac0468001002e008c03a80210d8602f403980431b66322460b8a57141212fc1bd886302060bfc1688323055501ce20c8072811b)))) (q (q (ReplayFast.packedGroup 6 0x1f6c3ea80a305c211e4214803080270004164806b08ca117c5ff848b004d00460058009001a028c00280110766205c5778af918ee1aac23c80131df203dc85440138faa0b8400940118002002c004800d0182028c00282c90faa0a1400a8aef15f22bc463b86ab127600a484b84790852004c00882e10be63be486c80e11b9100a60008009002a2bbc63b87d501460e5c1d4839d004e005c1f389eb17a6436c170402786420cf200bc2cb0592005c004400d80020304005894b005618bc01382e700521a84006871519b23db43148eec80530304005802700560b9c00287db0faa0024051801515de2be45788a190d5600a423c8429006a099c06880d505da2a6416c8839142242da01ac429130200c685b826305da03548a840298146002c00480c1004e00ac173801515de03345788cd315da324457c8a0f18ee00143ed87d5073200f4014826701a2035415683e509dd00a601e8009074a2edc5238aad15f605f408384d1061e13bc2c9860f107e1b4447880fb0ab50036000800b0c5e252c86a820d00621c547b6862900a9002e0008005001a1b8400589530fc600d2011c02900a1002e00287e3001a02bc00086e108d2045c12e825b000a1f444a58acf0a6a1994204886f0d662fa42c6800b05f2080434d4013800210a459590b7106243144784011979601f4020400d8002003400287d10022004c4a987e30086116415c849d06a60f8419f8383070e0b8a009c0af00190046000800d000a1f443f182c9015e254c22c86f1068a2e841df83fd13be0fe414b87651cfd00360008005129603043f1830b002200044a580c1000a1f8c185802b05ce1f6c3ea800d0d42004a006c0010046005457c8af10d5602fc20e8b1104e6219c00640238002028c5e38c77150e23bc00a8af90d5602fc23e8b2f0e4610a406881f5118d00460de8e60800f43b411d4005800e001400882df028900460008005000e252c00881410182008c350910f0452061443783d508c2012a002c007000a0b7c060802b8002252c01540058002001c008862f1296030400286a104be1c52002c001000e0044051800510262be43558aef18ee030487b8481084a0e5c0238001000e18bc4a580050e2a3db40aa85c31f1d0156000916e802300147d78010806300044a58c0d10de302c47988ac8023001c5ee80010022001c4a580c11caa00c4350836517d2232c030820e8063001c00880c1014600144098aef18ee2b9c0c780010dc200c417c80478cd2443c47788af181500c6000894b113e2fa2008c00700222f72015cbeb0d36443c7b68614804f00044a583dd0c5e0b2c4cb8b611eda1c54350910f0d1e21bc63e4011800a1dbc00080071296004406086a10622004e00987151eda18a449488ad1dda0f4a009c00112962fa4465820f17fe11940134011800a3dc457c86ab090203041648285000e00141cb80df002218bc16580fd039d00467b88af119a62bb46488af90d5602fc20e90f7165e10a451a801104e61b44225806521d900460008f7115da32445778c77010623bc0be810709a207a40b188c6801b1b440914007800200344a280070dc200ac04240078002004c0088005076600344a2800700560b7c160808d0866182c03d80c10d421c5c74686b50b1e042c6b984cf012500ae03c8011800200344a28013000e001416382c9014620445778af915e228643558cd31276004437080c10d420d942f58055076a057c6928897112a215406a903708f2261c4f88425084e27ac62f8535069a20d446482ef05da1d241024011800e0b1c051801310222bb46488af90d56264c00282c90866042c1d683db060a058c23c9037075228bc51a89fd153e17fc0778eaf099e3eec143400d8002004c0038005001a1b84060802b076600c44a782df0582394438b8ed1002203a4334910f179201ec2dd85db0bb220b4417804b084a11e41b08a5314b2035406680cf05a22ac46758d5b05fd00c6018802b818200340028013000e0b1c1648083101e2be457886ab19a624ec06a802b0596324c011916722d6443c10d402b800240dc1da860b02be11e403e842717a627ac51a8b1113e201942238fd0801b00140098007001a0ecc015806d058100ae018800c802700040098945000202041ad808a80270004002801305ce001c0608047080a253c19580010dc211a408b802b04b607ac19240478002004c00280071ad629545298a5918ee33ac66f8f71129e0b0404580cd0866042c3348c248027001c06080470586000431680a105ce07340e7815502a23db4389910f0bca004a023c007058e020c8648001001a1b8400283b50182001c163808301420b24173903708f2109c01580eb1ee22bbc5768af118ee324449d8d330f1e011c6d287130b7619a417988ef11e2157c3238daa808f17ac5c68189112a225c31d8bd3105a36ac42e872280570b9c098400d800a001c1638e1f0591001e0008005000e25144a78083101a2be43558d6b0019008e000829b02a20c02006c00100460034003894f128a001401580c1008e0b2c1a4830102a20524386870f04423c0c1fd815a808f020c4068af11276334c57c86ab076a035481b8479084e01d2015c00d008d008e09c800d80020014003894f001a10cc87b8944801b00040038945129e020c002880d15f21aac6b58001050a001c4a7800d1289) (q (ReplayFast.packedGroup 6 0x2c0008151185a0c045a0400f800a028c08e8c29062100362758549011d0026004800b800a0004011801d08b60324060800b12a20afc24e849b0242105c698840d070a0e1c850800d0de61ad47128c5f0fe62372006c001000a0034060801d0046116c0058951057e126c20b80e90242003c017807b045e0edc55f8ac918ee283c06a80cd11de131c45c90688017000400280c1001e00341db801d0192028c40b8af11276225c415800b128e105c8c68001000a003c00683b70146205c57c8a0f003a008c00582950a52251c0648af11276225442a8897008e2bdc65d8aef150e116c37986b50d6e1af47128c5f11920bbc3a483710b0a167c419808f019e1c8a006c001003a25340068c310146007c01a830b0fc600a40028001003a25340068c31003e0c2c3f18023006a032401086b5185a00ac35380f4805700146338f708043000400e894d00560082014cc31115e00a47b88c7911dd00ae000801d004607bc0f6861916aa0e3200fc005001a30c4064801f0fc60562014c0011bcd007e000801d0046253408b82b900860c6c4c28b5507f600a2006c01d003e0afc060800c80430004011801d08b60082014c0010046007422d8d8f032e013408f401f80020014007807b003a253406480a3003e0c2c3f18a9715de2be45788a0f19a606b41e084f309ea057c692814d006e095c2678f75028e03540be8089146a2edc46087a0803f00ac002401d800a00ec00783b10192007446d807109021adc35e80e714ae1614652893b137e007c199889506fa34ac0e5401f80020014007801d005201044a188db0d6e1af403880e7007e01fc1d8848114ae28246528a9d003e01bc03180d513e1007e002803b0192008c00783b10b0a272c8e2801f03660aa413d8d2e807f003c1d8848114ae282401d807b03ca168200ec041186200040028023007601044a4801d0176242c030803f001e01ec06e80e7076203242408de307d6295c00f8585194a282415489cb036609ec13c817e807f003c03d83b115922b0c6c58a0f0d5629dc23b8227084e0f0401f406585e2025201fc005001e01ec01d83b1004600fc51a40618002008c23481170ff60b0439b8d6917f22c6c6c7838f16e50106002800f0192398452c8a5b19be32ec4978d9703a20294236401d803a001201dc00501720076038800f800200140118041007602ec17a80c900c203040068aa9010601945778af7143231dc65d86f30d6a1af400e8301001e01b60028001017623c477c88ef042a20c44178a9f165a27dc13682ed059a365200ec00105ea116c00e825a80cb0004020803b01822aa40418a9700c3000402082f50046116c08b80c100a23b044938d6903b20f2c09a4041800a018402083b50046032403282c711b6120435b86bd14ae296c0608ca5127632ec09986fd03c604ac3348585139626fc0368369112e47141a780cd029d01b6011834117fe4432035c5610abe134414040698ac2050c0b04065800a120452c8a5b19be32ec0eb913a80c3001402080231a12236c05c86b500a101060208bdd000a032405187e310262be457b86ab19761204866847d03a20e6c2b3405781ca13aa029c18b0009010601180410d6a0304028c001022e11a412d81eb00a5010600280c90df62b0c66f801517b9008e0028023160a010436288da8083008c0208c308097035406689f08083001402586c500a20014020804b0d8a008c58283b1086603246604051800a0374073810b00462c1406a80cd01f2361c5d389ef1522156c2688d6c8097008c02080511862012c33480558002252486b4051800a008c0148b048097001403d8023160a0ec406486c50dea2b245618d8b141e29dc06a80cd158e0934157404197ba008e00280c9004606540024023800a000401180a3019231ec05d8121128e010a01ac005000219a405d824e805703240ab4029800a02ec0384023800a028c064801518f6460457c80e701ba1b0435580bf0b09004e3ff82688023340c5d6400d80023932005c1fb0009001e4638b290ac60ce2002c001000a1f44005894f05be001c37087170e320034259859d0c5e195c10e400d8002002c16f8007129e1b8402b80010022003400582df000e253c37087190e2e008c002801301820a7488787e90bb6176401a84250095004e000800b05be001c4a780c11ca9001e00380c10002002c4a782df00d1001e000801300160b7c4a78005001a10cc01482bd0762030401586a100821c5c764807b0d6a1fa43f7847714a6295c6ae8a0919a6209c023906903ba001a023c06f1f0100a600680130866002c16f80c100560ed423b8a5719a624ec06a8041076a00143f487ef006a00a2020c00100160b7c4a7808b221e1b743098718806b0ed403d83608053002c5ed860b179634940af89828027000400582df129e00143e882bf177d0046000800b05be253c00287d1058e2efa006c00100160b7c4a780050fa20b045df400b800a1f8c0608001001600343708469022e09740c0818504b606d47fb81eb03da443c77f841b05ee0d4c0fc400d800a1f8c000800b0012028c060800d0022251403b86a1002a2be45788a0f0d56004c1d9802904ce03447098a9900ce20ac41a890717fe11e41b484290063035409e4029800200340058009000a0304008894500ee1a8400983b3002a2be43558aef1432) (ReplayFast.packedGroup 6 0x4242a78089011d00ce002800900961adc35e804d143231dc07488f1009223bc543803d084e0b3445c80330fde153401c808e8093000407482a31076372201ec00500020024074804d18ee23bc02586b7007a12045298a5b19d632ec32a8b2d146a36542168ef0807b0024002800b01aa012c35e803d073204f451a84d104f6272432a817b00922b22026c009000a295455f82271cca120432a80df1469012e0028009000203a409f86f901be0e6455f8ac9158631dc3558a9101aa23bc732813d17a613440848b2f0ab6050c07188c68057001c6188005001200a43628047021600ac07380dd009a294c6ae8ceb1922209c02584cd01f2156a025c0090866042c0608a9d11223534025404d801235e4014402b800a002401486c50056011c219810b009a28640298ac91586264c355822708ee428c01e8055059a017c8e14055800a29dc54880470052042c36289eb17a6003458180b504ce053454d883d02f1014e0028009001600a43628047009a2a1c219810b018224b437a85f900a6294c6ae8ceb19222e9c413814300aa038c4e38337066a3ba202ac55b09ca13442678087011d014e00280090002002c36286f50bf217ac49680290056011c0268a19000e030448584331292089c23b90a3072e00f4456873d1436211c3fb88c9126e014c1f382cd06820e2c0e682f701520184066805480c3001400482cd0866042c36281df104e27bc5488a2702c6017e6a682fd0fde0a8404a4055800a0024219810b0d8a161454e898704f635345128a2914122a4c15682670019014e0238029146a2a7c0718005001210cc08586c502fa134413d855b152a283c4c982ad05ca3532026c009000a002c219810b0d8a27b45118a55151e2afc5d38827044e428c4968b630de900ae0028009017609aa014c0071862014c0158c770016000402380070ff60b044a480c1005a11a408b81b51ad2188c01480e911de22bc08f893710da0e42015c005005602ec026402b8016011c00380c100560f54423841902a60d9c190826e809b00240028001009a2b0c5488ac90d561b140298c77008e001c3fd894901d204fc23e80cb019a23c4477839701be10942148a3517a620ac457817d165e294453a81070dd201ac31d8f8b118d014e00480050016000402380070ff60b044a480c114aa2afc026802d08d2045c00e81b51ad2188c24086f9072e1ad40e7853502ca0e42026c005000e008433480bb00a9011e0038bdc808735ac00440418002002400387fb0582250c0958bf5183e1dac4648db5052e0e4c14f403b85e20aaa015c001000a001c3fd894917ea098443788710682233453a80550ca61ba200ac00500021814560893b158629dc4ca400d82864304034400780160004002800d013e005405d80b9001e00140518007005633840ce402b8012001c0638af90d56409c04b80ab146900560048005002a1f8c051881315ee32ec57c86ab03ce001a00ac0010016002400a800d013e001c2348117018200740da81730c4e073c0e38181065a0f7c1a98355044208642d681eb178900560518ce10041003e7cd8ad5007500360058009000a0474060800f002a003433480bb005600fe005801d04560bdc8e08bfb078a122c5ff8e0a801b0014000800b01460304007801d000e00543f1881515ee32ec5788cd315de31dc5438a190c0a1bcc00f86b50d7a003416580c500da47044ea8bfb08c200d624581ed04b1007600581550039008e0008d38802b00040058005000e030400781170146205c57b8cbb0c0a11a400980bb238240a2009c6fd0009003e002800901b6001e002800b0146030400a80070176037401686c5001e1f8c085805f00a5003e00580011bce2504318800f19b22f5c0d383bd1159003e00280011bce250422f84110ef2004a003c00b0012001400a8631013e003c06080a30046008401d80350fc60cac4098aef15f22bb450c8a8718ee1aac64888f1023e03ac01f86b70d7a001a01fc00500161bcc2af85610b2a038c2df87e6806b002c0008631013e11a408b8035036a05544cb81c719b2091410c88ab11422f5c3fe89de8077002c8e08029003a071a003c00900160004048809f11de23c41138479084e047c1808151000e00de06782d1011e12846a840358002002c234811709f9008e0dc8ac2802b0014004800f0182005457c8af70d5632ec01180e701ba00b406583eb153e120423e83a5085228d2016c0050002002c05d86691f364704867812700520072011c0050012002c007801515ee32ec08e8021004600ae195814a80470004005800f002a2bdc65d802101462bbc5438af119a6007c2f580c108d2045c0da802900461ad412d84fd03d60bda014c00b02aa161c8e082bb024d008e002800f002a2bdc65d8021022e028c5778a8715e2334c00f85f915da324463b8a19023a23bc47880cd00461f6c3ea80d50262016c01480e31176023c06882e122a22bfc01682ec805300142fc85ed153a00e43414023800a03342fc85ed089600a4071814700ce008a014cc23011d008e00285f90bda2a744f884d104861562010ccb50009007e002830f0de61adc35e800d01aa0222007cbf10002002c00280c105960f744cb80a3023a0c443f1881315f227cc00f85eb219e003c05d8f9b0d8a45c200fc00b000a00240e781cd02ce00743628ba6803b))) (q (q (ReplayFast.packedGroup 5 0x6c00a83b30c0a0042012c0010016045c00387fb058211a46b4873701823fdc12d825d06762c6c0c0823e80332b2450782af00b6047a00bc00900360ecc6818020802b0024002801b0c0a005400c80050016005c1f3848b002a001c16382cb0036030400e815b17f606140c1881d0682057425d40178012001400a801b0c0a030400b8669017600fc00cc6c518e9005e0028009002a009c00382c70182005c074812b0982000400582cb0031005e00280250d7a005a013c00b000e0b1c0758348804b001400480010016001c16382cb0182005c35a86c5004a04ac8e08461006a0bea012c00b000a002400b86b70d8a005400382c70596006c3028025004e2cf459b86ab127640dc6d588970012002c0028007058e0d2408780c1003a006c04d8b99030a090440e821a804f000402c40258182007400d87e905a200946d588f1167a2ce450f8a89006e0c0408f4025801210b44d19036802f001400480010016005400382c70596006c30280c10de62b243558d79002e04ac00cc03f2382118415d82fb00ba2b4a00bc009000a006c30286f315921aac81b8ac315222afc63b8ef911e200341084015800a002c06080390036181401680250de62b0449d8ac315222afc63b8019002a16ec2668033007600ac1f3848b002e009a01dc0cf1f16156201cc00b05ad00ce004800b0002001c3fd82c70596030409582bb17ea013c5ff84111aa60f1407e88f717f60e4c6da402b800a000400485830c0a23c44778831118e2ca419c839d0425005600280090016006c302802d004a1bcc56489f30596030416b832d01fa03ac00a83e70852122c11e816717f5009600280090016000400387fb058e030433480bb007e250c0958bf5009e2ffc2088d5319460acc47b87ab1e0624d432f8202802b00140058001003200b400d860501821bcc0158abf15862b042c080e3150e31dc548893b0ab6023c2af84d1099e139c068817d01fa2c045878bb716d23e2c42080410666005200cc0090002002c00280070ff60b1c00d80c101d21dac4a1812b183e2fd4464802500320a5c49a8b67022e044408a903f01861ba2016c00501821ad436280508057002c0028009003618143798ac112762b0c53b8a91159227cc55f8c77018200ac268855b0ac20b5c07e80cf02e20bcc020802d00721d2c44a402d800a13445b8801a80570014005801b0c0a1bcc56489f30182035406682d71a5227c41ba88a7046d00a601d82ec80370004014800712920304015802d008e006c01980071861006e0058001003a006c0398f9b238211841a090cf024e068c0e44033800a03a402586b70d7a013454380d50066) (ReplayFast.packedGroup 4 0x295c52d86ab1412334c49d8cbb003e225444b86f301d202b405a86b70d7a09d401180ef1fd9000e002800b0022030400686b50d7a00a456480250d56470400180268053001400580010012003435e86b70d6a004400c801b002a0ecc30280c10056470401880ad016a000c5298a5719d62824669893b112a225c13a80ef09d6133c2a88553097e008a001c005001202d405680110032006c00a83b30c0a40dc23c842504ba03ac0018a7b152a2c7c44a80230fde133c02b855c8007002400c801b002a0ecc5078029000600b2014c009141e287c00c801b002a0ecc17580288063007c3558026803f001400d80150c0a29ec545801e804f002400a801b076611e400c9037143e283c06a8027005b019c263402b800a002400686bd0d6e006400d8015076618140748bc91b5640dc52a8a57150e334c00f400d800a002400c801b002a0ecc30286f3157e2b245618a19141e1aac5488a77206e11e41878027016a00a4131905b13d6040c0064029855609f4032402781aa416c01440258012001400d8605002a2b0c53b830f00322b243559037158224ec71e80308033001400580150036181406080070582004400e80250d6a0064379866904560bdc15b4019801200040088469000e1fec16081171ad209dc00d801507660062008c0050012)) (q (ReplayFast.packedGroup 3 0x2e9c41388911f21003e004800b000a00040088ac90d562afc63b8abd000e000c16e801b0182004c6bc9037005e0c9c006800f012203a447888ef0c4e2b5423c80d5106222bc616863b03de1094213813d04b201146d584db02ce208435e893f10aa17ac51e4013800e000c16e82c10622005c01740118042003c2f58012801f0024005800700060b7404f80c1064e007400d81cf038e345c1ef83531c4e04c2006c0010016000c04f80c1001d000e002800301ba039c00d80150c0a003452b8cd3019a035418789f1153a133407b84ea801b006c02180148007002400280010032006c00a83b30c0a000c19b842708f2) (ReplayFast.packedGroup 1 0x80050012002c00380c10036000c16e800f0176039c06e8943057a003408283b30d8a3dcc0858433139e294c2f78d5d19d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697827 : (runProg 6 (evenMask 217) (s697827,get4 s697827 0) p697827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  intro h6 h16 h22 h24 h30 h39 h40 h64 h80 h116 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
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
  have good : Claims4 f s697827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2834 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z669 u73 73),Z3505,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1485 89),Z2238⟩,⟨⟨Z164,(R Z3049 u121 121),Z164,Z164⟩,⟨Z946,Z3666,Z946,Z946⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2346⟩,⟨⟨(R u39 Z315 39),Z3207,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1171 u24 24),Z3848,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1859,Z2464⟩,⟨⟨Z543,Z3324,Z543,Z543⟩,(R u89 Z1368 89),(R u41 Z2086 41),(R u116 Z2672 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z723 u70 70) u80 80),Z3536,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,(R Z1551 u86 86),Z2261⟩,⟨⟨Z186,(R u116 Z3087 116),Z186,Z186⟩,⟨Z991,Z3706,Z991,Z991⟩,Z1712,Z2371⟩,⟨⟨(R Z352 u103 103),(R Z3236 u64 64),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1244,Z3865,Z1244,Z1244⟩,Z1905,(R u49 Z2495 49)⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,Z1403,(R u41 Z2126 41),Z2705⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z2971 u57 57),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z761,Z3581,Z761,Z761⟩,Z1571,(R u41 Z2282 41)⟩,⟨⟨(R u65 Z233 65),Z3125,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u116 Z1031 116),Z3760,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1756,Z2389⟩,⟨⟨Z472,Z3291,Z472,Z472⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3881,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R (R Z1973 u70 70) u118 118),(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z601,Z3422,Z601,Z601⟩,Z1426,(R u41 Z2173 41),(R u22 Z2747 22)⟩⟩,⟨⟨⟨Z148,Z3016,Z148,Z148⟩,⟨Z883,Z3632,Z883,Z883⟩,Z1595,(R u105 Z2319 105)⟩,⟨⟨(R u22 (R u6 Z263 6) 22),Z3158,(R u22 (R u6 Z263 6) 22),(R u22 (R u6 Z263 6) 22)⟩,⟨(R (R Z1090 u81 81) u86 86),Z3792,(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,(R (R Z1817 u97 97) u103 103),Z2418⟩,⟨⟨(R Z507 u73 73),Z3307,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1322 89),Z3911,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R (R u39 Z2002 39) u40 40),(R u113 Z2612 113)⟩,⟨⟨Z638,Z3449,Z638,Z638⟩,Z1444,(R u105 Z2209 105),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2839 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z678,Z3510,Z678,Z678⟩,(R u89 Z1492 89),Z2242⟩,⟨⟨Z174,Z3062,Z174,Z174⟩,⟨(R Z962 u17 17),Z3675,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1639,Z2354⟩,⟨⟨(R u39 Z319 39),Z3211,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1195,Z3853,Z1195,Z1195⟩,(R u116 Z1864 116),Z2472⟩,⟨⟨Z547,Z3328,Z547,Z547⟩,(R u89 Z1378 89),(R u105 Z2102 105),(R u116 Z2676 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2890 u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z737,Z3542,Z737,Z737⟩,Z1556,Z2265⟩,⟨⟨Z194,(R u116 Z3095 116),Z194,Z194⟩,⟨(R Z1010 u24 24),Z3726,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1727,Z2375⟩,⟨⟨Z385,Z3249,Z385,Z385⟩,⟨(R Z1248 u86 86),Z3869,(R Z1248 u86 86),(R Z1248 u86 86)⟩,Z1924,(R u113 Z2511 113)⟩,⟨⟨Z581,Z3392,Z581,Z581⟩,Z1407,(R u105 Z2145 105),(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z113,Z2988,Z113,Z113⟩,⟨Z765,Z3591,Z765,Z765⟩,Z1579,(R u41 Z2289 41)⟩,⟨⟨(R Z244 u70 70),Z3133,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1036,Z3764,Z1036,Z1036⟩,(R Z1763 u97 97),(R u39 Z2396 39)⟩,⟨⟨(R Z480 u9 9),Z3295,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u25 Z1292 25),Z3885,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R u39 Z1988 39),Z2575⟩,⟨⟨(R Z614 u80 80),Z3428,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1430,(R u41 Z2182 41),Z2751⟩⟩,⟨⟨⟨Z152,(R Z3023 u57 57),Z152,Z152⟩,⟨Z898,Z3641,Z898,Z898⟩,Z1599,Z2329⟩,⟨⟨(R u6 Z269 6),(R Z3179 u64 64),(R u6 Z269 6),(R u6 Z269 6)⟩,⟨(R u22 (R u6 Z1105 6) 22),Z3809,(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,Z1827,(R Z2430 u103 103)⟩,⟨⟨Z517,Z3311,Z517,Z517⟩,Z1341,Z2069,(R u116 Z2660 116)⟩,⟨⟨(R Z644 u9 9),Z3458,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1458 25),Z2221,(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2863 u24 24) u40 40) u52 52),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z703,Z3522,Z703,Z703⟩,Z1536,Z2247⟩,⟨⟨Z178,(R Z3075 u64 64),Z178,Z178⟩,⟨Z970,Z3684,Z970,Z970⟩,Z1647,Z2363⟩,⟨⟨Z329,Z3227,Z329,Z329⟩,⟨Z1199,Z3857,Z1199,Z1199⟩,(R u39 Z1874 39),Z2482⟩,⟨⟨(R Z560 u73 73),Z3337,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1382 89),(R u41 Z2118 41),(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z2959,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z741,Z3557,Z741,Z741⟩,Z1560,Z2269⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z3107,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3733,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R Z1733 u33 33),Z2380⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3254,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1253 u86 86),Z3873,(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u6 Z1933 6),(R u49 Z2528 49)⟩,⟨⟨Z589,Z3397,Z589,Z589⟩,Z1411,(R u105 Z2150 105),Z2736⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2996 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z769,Z3613,Z769,Z769⟩,Z1584,Z2300⟩,⟨⟨(R u22 (R u6 Z255 6) 22),Z3140,(R u22 (R u6 Z255 6) 22),(R u22 (R u6 Z255 6) 22)⟩,⟨(R u22 Z1046 22),Z3771,(R u22 Z1046 22),(R u22 Z1046 22)⟩,(R u39 Z1772 39),(R u39 Z2400 39)⟩,⟨⟨Z496,Z3299,Z496,Z496⟩,⟨(R Z1314 u30 30),Z3897,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u39 Z1994 39),(R u49 Z2589 49)⟩,⟨⟨Z618,Z3436,Z618,Z618⟩,Z1434,(R u41 Z2186 41),Z2787⟩⟩,⟨⟨⟨Z156,Z3032,Z156,Z156⟩,⟨Z924,Z3651,Z924,Z924⟩,Z1604,Z2337⟩,⟨⟨(R u39 Z304 39),(R (R Z3184 u30 30) u64 64),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1159,Z3828,Z1159,Z1159⟩,(R Z1842 u52 52),Z2435⟩,⟨⟨Z529,Z3316,Z529,Z529⟩,(R u25 Z1345 25),Z2073,(R u116 Z2664 116)⟩,⟨⟨Z652,Z3465,Z652,Z652⟩,(R u25 Z1465 25),Z2230,(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u116 Z2871 116),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z718 u70 70) u80 80),Z3528,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,Z1545,Z2257⟩,⟨⟨Z182,(R u116 Z3080 116),Z182,Z182⟩,⟨(R Z985 u81 81),Z3699,(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1655 u80 80),Z2367⟩,⟨⟨Z340,Z3231,Z340,Z340⟩,⟨Z1234,Z3861,Z1234,Z1234⟩,(R u39 Z1886 39),(R Z2486 u80 80)⟩,⟨⟨Z567,Z3349,Z567,Z567⟩,Z1399,(R u41 Z2122 41),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2964,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z747 u16 16),Z3568,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1567,Z2273⟩,⟨⟨(R u1 Z212 1),Z3114,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u116 Z1024 116),Z3752,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1749,Z2385⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3260,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3877,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1945 u40 40),(R u49 Z2532 49)⟩,⟨⟨Z594,Z3415,Z594,Z594⟩,Z1415,Z2169,(R u22 Z2743 22)⟩⟩,⟨⟨⟨Z139,Z3005,Z139,Z139⟩,⟨(R Z773 u80 80),Z3617,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1588,(R u105 Z2309 105)⟩,⟨⟨(R u22 (R u6 Z259 6) 22),Z3147,(R u22 (R u6 Z259 6) 22),(R u22 (R u6 Z259 6) 22)⟩,⟨(R Z1068 u17 17),Z3778,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R u39 Z1782 39),Z2411⟩,⟨⟨Z500,Z3303,Z500,Z500⟩,⟨(R u89 Z1318 89),Z3904,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R (R u39 Z1998 39) u40 40),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z627,Z3443,Z627,Z627⟩,Z1438,(R u105 Z2199 105),Z2792⟩⟩,⟨⟨⟨Z160,Z3043,Z160,Z160⟩,⟨Z941,Z3658,Z941,Z941⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2342⟩,⟨⟨Z308,Z3200,Z308,Z308⟩,⟨Z1165,Z3832,Z1165,Z1165⟩,(R u116 Z1850 116),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z533 u9 9),Z3320,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u25 Z1355 25),(R Z2077 u103 103),(R u116 Z2668 116)⟩,⟨⟨Z659,Z3496,Z659,Z659⟩,(R u89 Z1478 89),Z2234,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2836 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z670 u73 73),Z3506,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1486 89),Z2239⟩,⟨⟨Z165,(R Z3051 u121 121),Z165,Z165⟩,⟨Z953,Z3668,Z953,Z953⟩,Z1634,Z2348⟩,⟨⟨(R u39 Z316 39),(R Z3208 u118 118),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1172 u24 24),Z3849,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u116 Z1860 116),Z2466⟩,⟨⟨Z544,Z3325,Z544,Z544⟩,(R u89 Z1369 89),(R u41 Z2090 41),(R u116 Z2673 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 Z2883 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z724,Z3538,Z724,Z724⟩,(R Z1552 u86 86),Z2262⟩,⟨⟨Z187,(R u116 Z3092 116),Z187,Z187⟩,⟨Z992,Z3708,Z992,Z992⟩,Z1723,Z2372⟩,⟨⟨Z353,Z3240,Z353,Z353⟩,⟨Z1245,Z3866,Z1245,Z1245⟩,Z1906,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,Z1404,(R u41 Z2127 41),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2983,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z762,Z3582,Z762,Z762⟩,Z1572,(R u41 Z2283 41)⟩,⟨⟨(R u65 Z237 65),(R Z3126 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u116 Z1033 116),Z3761,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1757,(R u39 Z2390 39)⟩,⟨⟨Z474,Z3292,Z474,Z474⟩,⟨Z1288,Z3882,Z1288,Z1288⟩,(R (R Z1974 u70 70) u118 118),(R u113 Z2556 113)⟩,⟨⟨Z607,Z3424,Z607,Z607⟩,Z1427,(R u41 Z2174 41),Z2748⟩⟩,⟨⟨⟨Z149,Z3017,Z149,Z149⟩,⟨(R u22 Z894 22),Z3633,(R u22 Z894 22),(R u22 Z894 22)⟩,Z1596,(R u105 Z2320 105)⟩,⟨⟨(R u22 (R u6 Z264 6) 22),Z3164,(R u22 (R u6 Z264 6) 22),(R u22 (R u6 Z264 6) 22)⟩,⟨(R (R Z1093 u81 81) u86 86),Z3801,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,Z1818,Z2424⟩,⟨⟨(R Z509 u73 73),Z3308,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1323 89),Z3914,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u39 Z2003 39),(R u113 Z2614 113)⟩,⟨⟨(R Z639 u9 9),Z3452,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1445,(R u105 Z2210 105),(R u39 Z2797 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u6 Z680 6),Z3512,(R u6 Z680 6),(R u6 Z680 6)⟩,Z1497,Z2243⟩,⟨⟨Z175,Z3068,Z175,Z175⟩,⟨Z967,Z3679,Z967,Z967⟩,Z1641,Z2357⟩,⟨⟨(R u39 Z320 39),Z3222,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1196,Z3854,Z1196,Z1196⟩,Z1866,Z2473⟩,⟨⟨Z548,Z3331,Z548,Z548⟩,(R u89 Z1379 89),(R u105 Z2106 105),(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2946,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z738,Z3543,Z738,Z738⟩,Z1557,Z2266⟩,⟨⟨(R u6 (R u1 Z195 1) 6),(R u116 Z3096 116),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3729,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1728,Z2376⟩,⟨⟨Z386,Z3250,Z386,Z386⟩,⟨(R Z1249 u86 86),Z3870,(R Z1249 u86 86),(R Z1249 u86 86)⟩,Z1929,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z586 u16 16),Z3393,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1408,(R u105 Z2147 105),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z766,Z3594,Z766,Z766⟩,Z1581,(R u41 Z2293 41)⟩,⟨⟨(R u6 Z249 6),Z3134,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1042,Z3765,Z1042,Z1042⟩,Z1765,(R u39 Z2397 39)⟩,⟨⟨(R Z481 u9 9),Z3296,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u25 Z1296 25),Z3886,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R u39 Z1990 39),(R u49 Z2586 49)⟩,⟨⟨Z615,Z3430,Z615,Z615⟩,Z1431,(R u41 Z2183 41),(R u22 Z2752 22)⟩⟩,⟨⟨⟨Z153,(R Z3025 u57 57),Z153,Z153⟩,⟨Z899,Z3644,Z899,Z899⟩,Z1601,Z2331⟩,⟨⟨Z300,(R (R Z3180 u30 30) u64 64),Z300,Z300⟩,⟨(R u22 (R u6 Z1114 6) 22),Z3823,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,(R (R Z1839 u40 40) u52 52),(R Z2432 u103 103)⟩,⟨⟨Z518,Z3312,Z518,Z518⟩,(R u25 Z1342 25),Z2070,(R u116 Z2661 116)⟩,⟨⟨Z646,Z3460,Z646,Z646⟩,(R u25 Z1459 25),Z2223,(R u39 Z2804 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z704,Z3524,Z704,Z704⟩,Z1538,Z2254⟩,⟨⟨Z179,(R Z3076 u52 52),Z179,Z179⟩,⟨Z971,Z3686,Z971,Z971⟩,Z1650,Z2364⟩,⟨⟨Z331,Z3228,Z331,Z331⟩,⟨Z1200,Z3858,Z1200,Z1200⟩,(R u39 Z1875 39),(R Z2483 u80 80)⟩,⟨⟨(R Z562 u73 73),Z3339,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1383 89),(R u41 Z2119 41),(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z88,Z2960,Z88,Z88⟩,⟨Z744,Z3559,Z744,Z744⟩,Z1561,Z2270⟩,⟨⟨(R u1 Z206 1),Z3108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u116 Z1019 116),Z3735,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z1734 u33 33),Z2381⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3256,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u25 Z1256 25),Z3874,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R u6 Z1942 6),(R u49 Z2529 49)⟩,⟨⟨(R Z590 u16 16),Z3399,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1412,(R u105 Z2151 105),Z2737⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2997 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z770,Z3614,Z770,Z770⟩,Z1585,(R u105 Z2303 105)⟩,⟨⟨(R u6 Z256 6),Z3141,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u22 Z1052 22),Z3773,(R u22 Z1052 22),(R u22 Z1052 22)⟩,Z1773,Z2401⟩,⟨⟨Z497,Z3300,Z497,Z497⟩,⟨(R u89 Z1315 89),Z3898,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R u39 Z1995 39),(R u49 Z2590 49)⟩,⟨⟨Z620,Z3437,Z620,Z620⟩,Z1435,Z2195,Z2789⟩⟩,⟨⟨⟨Z157,Z3034,Z157,Z157⟩,⟨(R (R Z932 u81 81) u86 86),Z3652,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z1605,Z2339⟩,⟨⟨Z305,Z3190,Z305,Z305⟩,⟨Z1160,Z3829,Z1160,Z1160⟩,(R (R Z1843 u40 40) u52 52),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z530,Z3317,Z530,Z530⟩,(R u25 Z1352 25),Z2074,(R u116 Z2665 116)⟩,⟨⟨Z653,Z3467,Z653,Z653⟩,(R u25 Z1466 25),Z2231,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u116 Z2872 116),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z719 u70 70) u80 80),Z3531,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,(R Z1547 u86 86),Z2258⟩,⟨⟨Z183,Z3081,Z183,Z183⟩,⟨(R Z986 u81 81),Z3701,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1656 u80 80),Z2368⟩,⟨⟨Z343,(R Z3232 u64 64),Z343,Z343⟩,⟨Z1235,Z3862,Z1235,Z1235⟩,(R u39 Z1887 39),(R Z2487 u80 80)⟩,⟨⟨Z568,Z3351,Z568,Z568⟩,Z1400,(R u41 Z2123 41),(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2965,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z748 u16 16),Z3570,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1568,Z2276⟩,⟨⟨(R u1 Z213 1),Z3115,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u116 Z1025 116),Z3756,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1750,Z2386⟩,⟨⟨Z459,Z3261,Z459,Z459⟩,⟨(R u89 Z1272 89),Z3878,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1952,(R Z2548 u52 52)⟩,⟨⟨Z595,Z3417,Z595,Z595⟩,Z1417,Z2170,(R u22 Z2744 22)⟩⟩,⟨⟨⟨Z141,Z3006,Z141,Z141⟩,⟨(R Z774 u80 80),Z3618,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1589,(R u105 Z2313 105)⟩,⟨⟨(R u6 Z260 6),(R Z3154 u121 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1082,Z3780,Z1082,Z1082⟩,(R u39 Z1783 39),Z2412⟩,⟨⟨Z501,Z3304,Z501,Z501⟩,⟨(R u89 Z1319 89),Z3907,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R (R u39 Z1999 39) u40 40),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z632,Z3445,Z632,Z632⟩,Z1439,(R u105 Z2200 105),(R u39 Z2793 39)⟩⟩,⟨⟨⟨Z161,Z3044,Z161,Z161⟩,⟨Z942,Z3660,Z942,Z942⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2343⟩,⟨⟨(R u39 Z309 39),Z3203,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1167,Z3842,Z1167,Z1167⟩,(R u116 Z1856 116),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z535 u9 9),Z3321,(R Z535 u9 9),(R Z535 u9 9)⟩,(R u25 Z1356 25),(R Z2079 u103 103),(R u116 Z2669 116)⟩,⟨⟨Z660,Z3498,Z660,Z660⟩,(R u89 Z1479 89),Z2235,Z2822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z2837 u103 103),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z671,Z3508,Z671,Z671⟩,(R u89 Z1490 89),Z2240⟩,⟨⟨Z172,Z3052,Z172,Z172⟩,⟨Z955,Z3670,Z955,Z955⟩,Z1636,Z2349⟩,⟨⟨Z317,(R Z3209 u118 118),Z317,Z317⟩,⟨(R Z1173 u24 24),Z3850,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u116 Z1861 116),Z2467⟩,⟨⟨Z545,Z3326,Z545,Z545⟩,(R u89 Z1370 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u116 Z2674 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u116 Z2884 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z735,Z3539,Z735,Z735⟩,Z1553,Z2263⟩,⟨⟨Z190,(R u116 Z3093 116),Z190,Z190⟩,⟨Z997,Z3716,Z997,Z997⟩,Z1724,Z2373⟩,⟨⟨(R u6 Z354 6),Z3244,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1246,Z3867,Z1246,Z1246⟩,Z1907,(R u113 Z2506 113)⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,Z1405,Z2143,(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2984,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z763,Z3586,Z763,Z763⟩,Z1573,(R u41 Z2287 41)⟩,⟨⟨(R u65 Z238 65),(R Z3130 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u116 Z1034 116),Z3762,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z1759 u97 97),(R u39 Z2391 39)⟩,⟨⟨Z475,Z3293,Z475,Z475⟩,⟨(R u25 Z1290 25),Z3883,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R (R Z1975 u70 70) u118 118),(R u113 Z2557 113)⟩,⟨⟨(R Z612 u80 80),Z3425,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1428,Z2177,(R u22 Z2749 22)⟩⟩,⟨⟨⟨Z150,Z3018,Z150,Z150⟩,⟨(R u22 Z895 22),Z3637,(R u22 Z895 22),(R u22 Z895 22)⟩,Z1597,(R u105 Z2321 105)⟩,⟨⟨(R u22 (R u6 Z266 6) 22),Z3166,(R u22 (R u6 Z266 6) 22),(R u22 (R u6 Z266 6) 22)⟩,⟨(R u22 (R u6 Z1101 6) 22),Z3803,(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,Z1820,Z2427⟩,⟨⟨(R Z510 u73 73),Z3309,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1324 89),Z3915,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z2067,(R u113 Z2616 113)⟩,⟨⟨(R Z640 u9 9),Z3455,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1446,(R u105 Z2211 105),(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R Z2861 u40 40) u52 52) u64 64),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u6 Z689 6),Z3514,(R u6 Z689 6),(R u6 Z689 6)⟩,Z1529,Z2245⟩,⟨⟨Z176,(R (R Z3073 u52 52) u64 64),Z176,Z176⟩,⟨Z968,Z3680,Z968,Z968⟩,Z1643,Z2358⟩,⟨⟨Z321,Z3224,Z321,Z321⟩,⟨Z1197,Z3855,Z1197,Z1197⟩,Z1871,Z2475⟩,⟨⟨Z556,Z3333,Z556,Z556⟩,(R u89 Z1380 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u116 Z2678 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2957,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z739,Z3553,Z739,Z739⟩,Z1558,Z2267⟩,⟨⟨(R u6 (R u1 Z199 1) 6),Z3101,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3730,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1731,Z2377⟩,⟨⟨Z389,Z3251,Z389,Z389⟩,⟨(R Z1250 u86 86),Z3871,(R Z1250 u86 86),(R Z1250 u86 86)⟩,Z1930,Z2522⟩,⟨⟨(R Z587 u16 16),Z3394,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1409,(R u105 Z2148 105),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2991,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z767,Z3608,Z767,Z767⟩,Z1582,(R u41 Z2294 41)⟩,⟨⟨(R u22 (R u6 Z250 6) 22),Z3135,(R u22 (R u6 Z250 6) 22),(R u22 (R u6 Z250 6) 22)⟩,⟨(R u22 Z1044 22),Z3767,(R u22 Z1044 22),(R u22 Z1044 22)⟩,(R u39 Z1770 39),Z2398⟩,⟨⟨(R Z483 u9 9),Z3297,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u25 Z1297 25),Z3893,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R u39 Z1991 39),(R u49 Z2587 49)⟩,⟨⟨(R Z616 u80 80),Z3433,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1432,(R u41 Z2184 41),(R u22 Z2753 22)⟩⟩,⟨⟨⟨Z154,Z3030,Z154,Z154⟩,⟨(R Z907 u17 17),Z3647,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1602,Z2332⟩,⟨⟨Z302,(R (R Z3181 u30 30) u64 64),Z302,Z302⟩,⟨(R (R (R u22 Z1117 22) u24 24) u30 30),Z3826,(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,(R Z1840 u40 40),(R Z2433 u103 103)⟩,⟨⟨Z519,Z3313,Z519,Z519⟩,(R u25 Z1343 25),Z2071,(R u116 Z2662 116)⟩,⟨⟨Z647,Z3462,Z647,Z647⟩,(R u25 Z1460 25),Z2228,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z707,Z3525,Z707,Z707⟩,Z1539,Z2255⟩,⟨⟨Z180,(R (R Z3077 u52 52) u64 64),Z180,Z180⟩,⟨Z979,Z3688,Z979,Z979⟩,(R Z1653 u80 80),Z2365⟩,⟨⟨Z332,Z3229,Z332,Z332⟩,⟨Z1232,Z3859,Z1232,Z1232⟩,Z1880,(R Z2484 u80 80)⟩,⟨⟨(R Z564 u73 73),Z3340,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1392,(R u41 Z2120 41),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2961,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z745 u16 16),Z3560,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1562,Z2271⟩,⟨⟨(R u1 Z207 1),Z3109,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1021,Z3745,Z1021,Z1021⟩,(R Z1736 u33 33),Z2382⟩,⟨⟨(R Z402 u70 70),Z3258,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u25 Z1257 25),Z3875,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u6 Z1943 6),(R u49 Z2530 49)⟩,⟨⟨(R Z591 u16 16),Z3412,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1413,(R u105 Z2152 105),(R u22 Z2738 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2999,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z771 u80 80),Z3615,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1586,(R u105 Z2307 105)⟩,⟨⟨(R u22 (R u6 Z257 6) 22),Z3145,(R u22 (R u6 Z257 6) 22),(R u22 (R u6 Z257 6) 22)⟩,⟨Z1056,Z3774,Z1056,Z1056⟩,Z1774,(R u39 Z2402 39)⟩,⟨⟨Z498,Z3301,Z498,Z498⟩,⟨(R u89 Z1316 89),Z3901,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R u39 Z1996 39),(R u49 Z2591 49)⟩,⟨⟨Z621,Z3439,Z621,Z621⟩,Z1436,(R u105 Z2197 105),(R u39 Z2790 39)⟩⟩,⟨⟨⟨Z158,Z3035,Z158,Z158⟩,⟨(R (R Z934 u81 81) u86 86),Z3654,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z1606,Z2340⟩,⟨⟨Z306,Z3191,Z306,Z306⟩,⟨Z1162,Z3830,Z1162,Z1162⟩,(R (R Z1844 u40 40) u52 52),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z531,Z3318,Z531,Z531⟩,(R u25 Z1353 25),Z2075,(R u116 Z2666 116)⟩,⟨⟨Z654,Z3493,Z654,Z654⟩,(R Z1471 u30 30),Z2232,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u116 Z2873 116),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z720 u80 80),Z3533,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1548 u86 86),Z2259⟩,⟨⟨Z184,Z3082,Z184,Z184⟩,⟨(R Z988 u81 81),Z3703,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1657 u80 80),Z2369⟩,⟨⟨(R Z348 u103 103),(R Z3234 u64 64),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1236,Z3863,Z1236,Z1236⟩,Z1891,(R u49 Z2490 49)⟩,⟨⟨Z569,Z3352,Z569,Z569⟩,Z1401,(R u41 Z2124 41),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2969 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z749 u16 16),Z3575,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1569,(R u41 Z2277 41)⟩,⟨⟨(R u65 Z231 65),Z3119,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1027,Z3758,Z1027,Z1027⟩,Z1751,(R u39 Z2387 39)⟩,⟨⟨Z470,Z3262,Z470,Z470⟩,⟨(R u89 Z1273 89),Z3879,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1955,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z599,Z3418,Z599,Z599⟩,Z1418,(R u41 Z2171 41),Z2745⟩⟩,⟨⟨⟨Z146,Z3007,Z146,Z146⟩,⟨(R Z775 u80 80),Z3619,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1593,(R u105 Z2314 105)⟩,⟨⟨(R u22 (R u6 Z261 6) 22),(R Z3156 u121 121),(R u22 (R u6 Z261 6) 22),(R u22 (R u6 Z261 6) 22)⟩,⟨Z1083,Z3784,Z1083,Z1083⟩,(R u39 Z1784 39),Z2414⟩,⟨⟨Z502,Z3305,Z502,Z502⟩,⟨(R u89 Z1320 89),Z3908,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R (R u39 Z2000 39) u40 40),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,Z1440,(R u105 Z2207 105),Z2794⟩⟩,⟨⟨⟨Z162,(R Z3046 u121 121),Z162,Z162⟩,⟨Z943,Z3663,Z943,Z943⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2344⟩,⟨⟨(R u39 Z310 39),(R Z3205 u118 118),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1169 u24 24),Z3843,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1857,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z536 u9 9),Z3322,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1357 25),(R Z2081 u103 103),(R u116 Z2670 116)⟩,⟨⟨(R Z666 u73 73),Z3500,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1480 89),Z2236,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z2838 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u6 Z676 6),Z3509,(R u6 Z676 6),(R u6 Z676 6)⟩,(R u89 Z1491 89),Z2241⟩,⟨⟨Z173,Z3056,Z173,Z173⟩,⟨(R Z960 u17 17),Z3672,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1637,Z2351⟩,⟨⟨(R u39 Z318 39),(R Z3210 u118 118),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1184,Z3852,Z1184,Z1184⟩,(R u116 Z1863 116),Z2469⟩,⟨⟨Z546,Z3327,Z546,Z546⟩,(R u89 Z1371 89),(R u105 Z2101 105),(R u116 Z2675 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u116 Z2885 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z736,Z3540,Z736,Z736⟩,Z1555,Z2264⟩,⟨⟨Z191,Z3094,Z191,Z191⟩,⟨Z1003,Z3719,Z1003,Z1003⟩,Z1725,Z2374⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3245,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1247,Z3868,Z1247,Z1247⟩,(R (R Z1923 u97 97) u103 103),(R u113 Z2507 113)⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,Z1406,(R u105 Z2144 105),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2985,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z764,Z3589,Z764,Z764⟩,Z1576,(R u41 Z2288 41)⟩,⟨⟨(R u65 Z239 65),(R Z3131 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u116 Z1035 116),Z3763,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z1762 u97 97),Z2392⟩,⟨⟨Z479,Z3294,Z479,Z479⟩,⟨(R u25 Z1291 25),Z3884,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R (R Z1976 u70 70) u118 118),(R u113 Z2558 113)⟩,⟨⟨(R Z613 u80 80),Z3427,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1429,(R u41 Z2181 41),(R u22 Z2750 22)⟩⟩,⟨⟨⟨Z151,(R Z3021 u57 57),Z151,Z151⟩,⟨(R u22 Z896 22),Z3639,(R u22 Z896 22),(R u22 Z896 22)⟩,Z1598,Z2326⟩,⟨⟨(R u22 (R u6 Z267 6) 22),Z3175,(R u22 (R u6 Z267 6) 22),(R u22 (R u6 Z267 6) 22)⟩,⟨(R u22 Z1102 22),Z3806,(R u22 Z1102 22),(R u22 Z1102 22)⟩,Z1822,(R Z2429 u103 103)⟩,⟨⟨Z512,Z3310,Z512,Z512⟩,⟨Z1340,Z3916,Z1340,Z1340⟩,Z2068,(R u116 Z2659 116)⟩,⟨⟨(R Z643 u9 9),Z3456,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1447,(R u105 Z2212 105),Z2802⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z2862 u24 24) u52 52) u64 64),Z35,Z35⟩,⟨(R (R Z694 u16 16) u30 30),Z3515,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1530,Z2246⟩,⟨⟨Z177,(R (R Z3074 u52 52) u64 64),Z177,Z177⟩,⟨Z969,Z3682,Z969,Z969⟩,Z1645,Z2359⟩,⟨⟨Z328,Z3226,Z328,Z328⟩,⟨Z1198,Z3856,Z1198,Z1198⟩,(R u39 Z1873 39),Z2478⟩,⟨⟨Z557,Z3335,Z557,Z557⟩,(R u89 Z1381 89),Z2117,Z2681⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2958,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z740,Z3555,Z740,Z740⟩,Z1559,Z2268⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z3105,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3732,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1732,Z2378⟩,⟨⟨Z398,Z3253,Z398,Z398⟩,⟨(R Z1251 u86 86),Z3872,(R Z1251 u86 86),(R Z1251 u86 86)⟩,(R u6 Z1931 6),(R u49 Z2527 49)⟩,⟨⟨(R Z588 u16 16),Z3395,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1410,(R u105 Z2149 105),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2993 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z768,Z3611,Z768,Z768⟩,Z1583,(R u41 Z2295 41)⟩,⟨⟨(R u6 Z251 6),Z3139,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨(R u22 Z1045 22),Z3769,(R u22 Z1045 22),(R u22 Z1045 22)⟩,(R u39 Z1771 39),(R u39 Z2399 39)⟩,⟨⟨(R Z484 u9 9),Z3298,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u25 Z1298 25),Z3896,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R u39 Z1992 39),(R u49 Z2588 49)⟩,⟨⟨(R Z617 u80 80),Z3434,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1433,(R u41 Z2185 41),(R u22 Z2754 22)⟩⟩,⟨⟨⟨Z155,Z3031,Z155,Z155⟩,⟨Z923,Z3649,Z923,Z923⟩,Z1603,Z2333⟩,⟨⟨Z303,(R (R Z3182 u30 30) u64 64),Z303,Z303⟩,⟨Z1148,Z3827,Z1148,Z1148⟩,(R (R Z1841 u40 40) u52 52),(R Z2434 u103 103)⟩,⟨⟨Z521,Z3314,Z521,Z521⟩,(R u25 Z1344 25),Z2072,(R u116 Z2663 116)⟩,⟨⟨Z648,Z3464,Z648,Z648⟩,(R u25 Z1464 25),Z2229,(R u39 Z2806 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z716,Z3527,Z716,Z716⟩,Z1542,Z2256⟩,⟨⟨Z181,(R (R Z3078 u52 52) u64 64),Z181,Z181⟩,⟨Z980,Z3697,Z980,Z980⟩,Z1654,Z2366⟩,⟨⟨Z334,Z3230,Z334,Z334⟩,⟨Z1233,Z3860,Z1233,Z1233⟩,(R u39 Z1885 39),(R Z2485 u80 80)⟩,⟨⟨Z565,Z3341,Z565,Z565⟩,Z1394,(R u41 Z2121 41),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2963,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z3561,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1563,Z2272⟩,⟨⟨(R u1 Z211 1),Z3113,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u116 Z1022 116),Z3749,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z1737 u33 33),(R u39 Z2384 39)⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3259,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u25 Z1261 25),Z3876,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u6 Z1944 6),(R u49 Z2531 49)⟩,⟨⟨Z593,Z3413,Z593,Z593⟩,Z1414,(R u105 Z2153 105),Z2742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3004,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z772 u80 80),Z3616,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1587,(R u105 Z2308 105)⟩,⟨⟨(R u6 Z258 6),Z3146,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1057,Z3776,Z1057,Z1057⟩,Z1775,Z2405⟩,⟨⟨Z499,Z3302,Z499,Z499⟩,⟨(R u89 Z1317 89),Z3903,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R u39 Z1997 39),(R Z2600 u52 52)⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,Z1437,(R u105 Z2198 105),Z2791⟩⟩,⟨⟨⟨Z159,Z3042,Z159,Z159⟩,⟨Z936,Z3656,Z936,Z936⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2341⟩,⟨⟨(R u39 Z307 39),Z3194,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1163,Z3831,Z1163,Z1163⟩,(R u116 Z1847 116),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z532,Z3319,Z532,Z532⟩,(R u25 Z1354 25),Z2076,(R u116 Z2667 116)⟩,⟨⟨Z658,Z3495,Z658,Z658⟩,(R u89 Z1474 89),Z2233,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z721 u70 70) u80 80),Z3534,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,(R Z1550 u86 86),Z2260⟩,⟨⟨Z185,(R u116 Z3086 116),Z185,Z185⟩,⟨Z989,Z3704,Z989,Z989⟩,(R Z1658 u80 80),Z2370⟩,⟨⟨(R Z349 u103 103),(R Z3235 u64 64),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1237,Z3864,Z1237,Z1237⟩,(R Z1896 u33 33),(R u49 Z2491 49)⟩,⟨⟨Z573,Z3355,Z573,Z573⟩,Z1402,(R u41 Z2125 41),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2970 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z750,Z3579,Z750,Z750⟩,Z1570,(R u41 Z2281 41)⟩,⟨⟨(R u65 Z232 65),Z3121,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u116 Z1028 116),Z3759,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1755,Z2388⟩,⟨⟨Z471,Z3263,Z471,Z471⟩,⟨(R u89 Z1277 89),Z3880,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1972 u70 70),(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z600,Z3420,Z600,Z600⟩,Z1425,(R u41 Z2172 41),Z2746⟩⟩,⟨⟨⟨Z147,Z3009,Z147,Z147⟩,⟨Z776,Z3620,Z776,Z776⟩,Z1594,(R u105 Z2315 105)⟩,⟨⟨(R u6 Z262 6),(R Z3157 u121 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1084,Z3787,Z1084,Z1084⟩,(R Z1789 u33 33),Z2415⟩,⟨⟨Z503,Z3306,Z503,Z503⟩,⟨(R u89 Z1321 89),Z3910,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R (R u39 Z2001 39) u40 40),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z634,Z3447,Z634,Z634⟩,Z1442,(R u105 Z2208 105),(R u39 Z2795 39)⟩⟩,⟨⟨⟨Z163,(R Z3047 u121 121),Z163,Z163⟩,⟨Z945,Z3665,Z945,Z945⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2345⟩,⟨⟨Z314,(R Z3206 u118 118),Z314,Z314⟩,⟨(R Z1170 u24 24),Z3847,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u116 Z1858 116),Z2463⟩,⟨⟨(R Z538 u9 9),Z3323,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1366,(R u41 Z2085 41),(R u116 Z2671 116)⟩,⟨⟨(R Z667 u73 73),Z3503,(R Z667 u73 73),(R Z667 u73 73)⟩,(R u89 Z1484 89),Z2237,Z2831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697827 ok697827)
