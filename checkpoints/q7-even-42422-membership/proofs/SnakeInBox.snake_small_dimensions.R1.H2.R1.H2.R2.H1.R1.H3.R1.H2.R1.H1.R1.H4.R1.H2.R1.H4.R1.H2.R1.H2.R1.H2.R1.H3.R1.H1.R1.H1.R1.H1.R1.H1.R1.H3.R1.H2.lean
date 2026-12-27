import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s649810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141302345490641) (lf 57349) (lf 57349)) (node (lf 10330428896601853558792) (lf 141303956119745) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 168229171806260) (lf 3506559) (lf 168229171806260) (lf 168229171806260)) (lf 58829979623499)) (node (node (lf 40134925950981) (lf 1117024664420122824) (lf 40134925950981) (lf 40134925950981)) (node (lf 103914386186389) (lf 3293467) (lf 103914386186389) (lf 103914386186389)) (lf 66524816023577) (lf 1008921229187940496)) (node (node (lf 9887797112474236461060) (lf 17248952559) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 25841275035655) (lf 3473729) (lf 25841275035655) (lf 25841275035655)) (lf 139100906021021) (lf 53332287332425)) (node (node (lf 936845489248256140) (lf 8389615723) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879669901) (lf 3539297) (lf 11879669901) (lf 11879669901)) (lf 1153027620096901296) (lf 53332555702301))) (node (node (node (lf 2483200005) (lf 1925349) (lf 2483200005) (lf 2483200005)) (node (lf 972878684850667668) (lf 3318163) (lf 972878684850667668) (lf 972878684850667668)) (lf 93091568025198314593222676) (lf 42336231399437)) (node (node (lf 92919001325701) (lf 109412288176133265261412394) (lf 92919001325701) (lf 92919001325701)) (node (lf 34636696870935) (lf 3326245) (lf 34636696870935) (lf 34636696870935)) (lf 136901614280857) (lf 6241820741)) (node (node (lf 13758603405) (lf 68727329300533) (lf 13758603405) (lf 13758603405)) (node (lf 100617059360903) (lf 3424585) (lf 100617059360903) (lf 100617059360903)) (lf 35738356211759) (lf 119311441666201)) (node (node (lf 10182981059645553156100) (lf 68727732084845) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34637770711055) (lf 3178861) (lf 34637770711055) (lf 34637770711055)) (lf 125907840344261) (lf 139103322218701))) (node (node (node (lf 1006706695) (lf 15369543845) (lf 1006706695) (lf 1006706695)) (node (lf 10404369013426366930954) (lf 3178765) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 7986421815) (lf 121509793800333)) (node (node (lf 2885787659) (lf 13429734148749317144652) (lf 2885787659) (lf 2885787659)) (node (lf 122606218076311) (lf 3359023) (lf 122606218076311) (lf 122606218076311)) (lf 8254906427) (lf 16443416725)) (node (node (lf 2080497671) (lf 8121147495) (lf 2080497671) (lf 2080497671)) (node (lf 92919941079177) (lf 3490127) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372703) (lf 6241869899)) (node (node (lf 30238650343447) (lf 141304224719069) (lf 30238650343447) (lf 30238650343447)) (node (lf 131404458746027) (lf 3211639) (lf 131404458746027) (lf 131404458746027)) (lf 5839052807) (lf 53332690034719))) (node (node (node (lf 13355835527) (lf 16712081639) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3326229) (lf 15944730714125) (lf 15944730714125)) (lf 9076653869361651826838) (lf 1504253957554880526)) (node (node (lf 11476885643) (lf 7449927727) (lf 11476885643) (lf 11476885643)) (node (lf 55528894308389) (lf 3473719) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 14564384967)) (node (node (lf 1224988445433233416) (lf 13872496543863466033208) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 58827831894059) (lf 3277145) (lf 58827831894059) (lf 58827831894059)) (lf 175926223011896) (lf 14967070875)) (node (node (lf 100615985488007) (lf 7986864191) (lf 100615985488007) (lf 100615985488007)) (node (lf 106114751783057) (lf 3244411) (lf 106114751783057) (lf 106114751783057)) (lf 13490512069) (lf 123160269373654)))) (node (node (node (node (lf 1106053) (lf 141302345441489) (lf 1106053) (lf 1106053)) (node (lf 10330573028832560988168) (lf 1157563659344150720) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12483739828) (lf 1277980) (lf 12483739828) (lf 12483739828)) (lf 6107521035)) (node (node (lf 40134926082057) (lf 1117024664419893416) (lf 40134926082057) (lf 40134926082057)) (node (lf 121508719730843) (lf 3473693) (lf 121508719730843) (lf 121508719730843)) (lf 94300641405253634983526424) (lf 745557)) (node (node (lf 10537246859) (lf 17248952497) (lf 10537246859) (lf 10537246859)) (node (lf 56627600613383) (lf 3178821) (lf 56627600613383) (lf 56627600613383)) (lf 12953559197) (lf 48933972287513)) (node (node (lf 15944596496389) (lf 68727732002875) (lf 15944596496389) (lf 15944596496389)) (node (lf 12684927117) (lf 3260771) (lf 12684927117) (lf 12684927117)) (lf 42336097181701) (lf 68725718556701))) (node (node (node (lf 9463472261) (lf 7852630117) (lf 9463472261) (lf 9463472261)) (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 16443187381) (lf 51132458639373)) (node (node (lf 110511187435657) (lf 16846250187) (lf 110511187435657) (lf 110511187435657)) (node (lf 34636696838159) (lf 3260711) (lf 34636696838159) (lf 34636696838159)) (lf 136901614182553) (lf 5704818709)) (node (node (lf 25839664226315) (lf 13724936101521842143284) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981128999046) (lf 3244363) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 4362592303) (lf 123709622493337)) (node (node (lf 99516071190661) (lf 68727732019261) (lf 99516071190661) (lf 99516071190661)) (node (lf 11142328850567594852390) (lf 3375473) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 125908377247941) (lf 121510330736797))) (node (node (node (lf 1543626759) (lf 7449927719) (lf 1543626759) (lf 1543626759)) (node (lf 120407194837147) (lf 3326221) (lf 120407194837147) (lf 120407194837147)) (lf 3691307031) (lf 990906280989769868)) (node (node (lf 5033287691) (lf 7584211051) (lf 5033287691) (lf 5033287691)) (node (lf 105014031999119) (lf 3506479) (lf 105014031999119) (lf 105014031999119)) (lf 94905178124558541550600218) (lf 5973401671)) (node (node (lf 96216999387275) (lf 136905775440055) (lf 96216999387275) (lf 96216999387275)) (node (lf 11342766217) (lf 3227987) (lf 11342766217) (lf 11342766217)) (lf 864796144299327662) (lf 8255168603)) (node (node (lf 47830836371463) (lf 1153060609606975676) (lf 47830836371463) (lf 47830836371463)) (node (lf 8781505959783715651750) (lf 3309943) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 126458200129735) (lf 794719))) (node (node (node (lf 1122313) (lf 16711999657) (lf 1122313) (lf 1122313)) (node (lf 51131384569883) (lf 3277079) (lf 51131384569883) (lf 51131384569883)) (lf 66524816023607) (lf 12322920488879004368910)) (node (node (lf 1155085) (lf 132507192058031) (lf 1155085) (lf 1155085)) (node (lf 1315106069458231300) (lf 3309881) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 35738221977629) (lf 16577716439)) (node (node (lf 149534722326536) (lf 141303956299993) (lf 149534722326536) (lf 149534722326536)) (node (lf 1342130966965346314) (lf 3473755) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 106115691389105) (lf 9224371956933029609626)) (node (node (lf 963870386017198214) (lf 1720442135784570942) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11879653521) (lf 3375485) (lf 11879653521) (lf 11879653521)) (lf 14027399365) (lf 1843297)))) (node (node (node (node (lf 1089541) (lf 1153045214564942032) (lf 1089541) (lf 1089541)) (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639445) (lf 1572928) (lf 3825639445) (lf 3825639445)) (lf 129207314784459)) (node (node (lf 92918464454791) (lf 7315742795) (lf 92918464454791) (lf 92918464454791)) (node (lf 846763051944411276) (lf 3408159) (lf 846763051944411276) (lf 846763051944411276)) (lf 101717107875993) (lf 1794261)) (node (node (lf 9731940485) (lf 2007157) (lf 9731940485) (lf 9731940485)) (node (lf 56628540137479) (lf 3342661) (lf 56628540137479) (lf 56628540137479)) (lf 16980091061) (lf 66526963769369)) (node (node (lf 46730922074117) (lf 13946297033705294348346) (lf 46730922074117) (lf 46730922074117)) (node (lf 103365905563788) (lf 3424613) (lf 103365905563788) (lf 103365905563788)) (lf 55531042086981) (lf 139103322218715))) (node (node (node (lf 10000375941) (lf 7852564517) (lf 10000375941) (lf 10000375941)) (node (lf 50029725442059) (lf 3514795) (lf 50029725442059) (lf 50029725442059)) (lf 12148056213) (lf 12249052438445024641036)) (node (node (lf 7379382255801213173892) (lf 68727060930667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551816850382935736334) (lf 3457321) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 9150449853405299277976) (lf 14564368581)) (node (node (lf 1140973575) (lf 136905641205973) (lf 1140973575) (lf 1140973575)) (node (lf 10920724715757726105608) (lf 3375437) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228341791) (lf 123709622395033)) (node (node (lf 117108525670533) (lf 68727329235005) (lf 117108525670533) (lf 117108525670533)) (node (lf 91277957943849737030778894) (lf 3482023) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1026937276696404100) (lf 8265136760400524181660))) (node (node (node (lf 4764917767) (lf 13208400242012120989734) (lf 4764917767) (lf 4764917767)) (node (lf 102815008776331) (lf 3457297) (lf 102815008776331) (lf 102815008776331)) (lf 12819308727) (lf 5033746447)) (node (node (lf 80396297311661228071944203) (lf 62129856897071) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 855771350710796430) (lf 3227955) (lf 855771350710796430) (lf 855771350710796430)) (lf 16845873339) (lf 6376054855)) (node (node (lf 96217938911371) (lf 2039929) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716168319113) (lf 3375445) (lf 101716168319113) (lf 101716168319113)) (lf 860289795624386718) (lf 8255135771)) (node (node (lf 10256777044238889312262) (lf 1153060609204125884) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8781505959233624260750) (lf 3424633) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48933166964745) (lf 6376087583))) (node (node (node (lf 22541666164743) (lf 16175112361) (lf 22541666164743) (lf 22541666164743)) (node (lf 51131384569869) (lf 3408153) (lf 51131384569869) (lf 51131384569869)) (lf 35737953542185) (lf 132506252353741)) (node (node (lf 15944059559941) (lf 131407344877742) (lf 15944059559941) (lf 15944059559941)) (node (lf 15369314469) (lf 3506491) (lf 15369314469) (lf 15369314469)) (lf 11658630518499585720348) (lf 9076798002144061472918)) (node (node (lf 114908697059465) (lf 16712114393) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550758539) (lf 3244381) (lf 12550758539) (lf 12550758539)) (lf 141300197728441) (lf 53332555816989)) (node (node (lf 31337759301653) (lf 141304224751857) (lf 31337759301653) (lf 31337759301653)) (node (lf 16174686353) (lf 3473789) (lf 16174686353) (lf 16174686353)) (lf 13490495625) (lf 1585320401457348696)))) (node (node (node (node (lf 4630585349) (lf 876645) (lf 4630585349) (lf 4630585349)) (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 7852236853) (lf 1966192) (lf 7852236853) (lf 7852236853)) (lf 128657491845258)) (node (node (lf 110512261111943) (lf 7449960491) (lf 110512261111943) (lf 110512261111943)) (node (lf 8117414155484147122316) (lf 3522847) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703129) (lf 6241853525)) (node (node (lf 13758505101) (lf 66528306045013) (lf 13758505101) (lf 13758505101)) (node (lf 100617059377319) (lf 3293511) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 103972048106303450790821912)) (node (node (lf 46732801187861) (lf 138555311341786) (lf 46732801187861) (lf 46732801187861)) (node (lf 34637770743847) (lf 3539303) (lf 34637770743847) (lf 34637770743847)) (lf 11953940561512800755716) (lf 139103053766813))) (node (node (node (lf 13221666949) (lf 1876165) (lf 13221666949) (lf 13221666949)) (node (lf 50031738740763) (lf 3178761) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 121510062301387)) (node (node (lf 7379454317793767399556) (lf 62129722662989) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10551960982613777367054) (lf 3244331) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4094124059) (lf 16443482325)) (node (node (lf 25840603750411) (lf 1135043461982748852) (lf 25840603750411) (lf 25840603750411)) (node (lf 1333096278779019272) (lf 3539277) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 4228243487) (lf 8265118743802991411352)) (node (node (lf 954862087250813060) (lf 14020088513050675216444) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015105904807) (lf 3195253) (lf 105015105904807) (lf 105015105904807)) (lf 6912811079) (lf 9298167940976408625308))) (node (node (node (lf 10134560903) (lf 1892519) (lf 10134560903) (lf 10134560903)) (node (lf 981886983952629915) (lf 3195157) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819292311) (lf 6375923727)) (node (node (lf 13624254603) (lf 909419) (lf 13624254603) (lf 13624254603)) (node (lf 999903581552427150) (lf 3391797) (lf 999903581552427150) (lf 999903581552427150)) (lf 12550758555) (lf 5839052823)) (node (node (lf 783713206178758790) (lf 66528305946681) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416524425) (lf 3359063) (lf 12416524425) (lf 12416524425)) (lf 1441187619047702584) (lf 16846135515)) (node (node (lf 118208171548823) (lf 8255299679) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686383) (lf 3539321) (lf 16174686383) (lf 16174686383)) (lf 1477220814650114056) (lf 6376054815))) (node (node (node (lf 22541129293829) (lf 16712081609) (lf 22541129293829) (lf 22541129293829)) (node (lf 10478164998020038606860) (lf 3522841) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 66524279119913) (lf 123709085524113)) (node (node (lf 9887580933094851559428) (lf 202317723713644) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15369281669) (lf 3350935) (lf 15369281669) (lf 15369281669)) (lf 106115557187741) (lf 53332287348761)) (node (node (lf 114910844559497) (lf 17249018041) (lf 114910844559497) (lf 114910844559497)) (node (lf 129204361715851) (lf 3440993) (lf 129204361715851) (lf 129204361715851)) (lf 9445602264933595545776) (lf 53332555767885)) (node (node (lf 31337759285257) (lf 141304224686273) (lf 31337759285257) (lf 31337759285257)) (node (lf 8855301943827497287824) (lf 3383707) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 123710025212113))))) (node (node (node (node (node (lf 90117) (lf 123709890961617) (lf 90117) (lf 90117)) (node (lf 10330573011789929414664) (lf 141303419248833) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499317) (lf 3539327) (lf 1499317) (lf 1499317)) (lf 50032947060747)) (node (node (lf 22541666230281) (lf 1117024664420122792) (lf 22541666230281) (lf 22541666230281)) (node (lf 121506572230805) (lf 3375389) (lf 121506572230805) (lf 121506572230805)) (lf 66524279021593) (lf 1080978823225868432)) (node (node (lf 86321394720907) (lf 16175194321) (lf 86321394720907) (lf 86321394720907)) (node (lf 56628003282983) (lf 3506497) (lf 56628003282983) (lf 56628003282983)) (lf 12953559221) (lf 66526963769429)) (node (node (lf 936845489248256136) (lf 8389615707) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12684976293) (lf 3162467) (lf 12684976293) (lf 12684976293)) (lf 1613893) (lf 68725987057693))) (node (node (node (lf 4630683653) (lf 1925351) (lf 4630683653) (lf 4630683653)) (node (lf 7969822186296669536392) (lf 3326211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685090997) (lf 59929625469003)) (node (node (lf 110511187370117) (lf 16846282987) (lf 110511187370117) (lf 110511187370117)) (node (lf 34636696870927) (lf 3162407) (lf 34636696870927) (lf 34636696870927)) (lf 106115288604825) (lf 7852499029)) (node (node (lf 7526974222789667537028) (lf 68727329169461) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005875364007) (lf 3457353) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 136903762043033)) (node (node (lf 86321931657349) (lf 68727732084829) (lf 86321931657349) (lf 86321931657349)) (node (lf 61027123585063) (lf 3244397) (lf 61027123585063) (lf 61027123585063)) (lf 112713432342661) (lf 123709890863261))) (node (node (node (lf 1543577607) (lf 1892455) (lf 1543577607) (lf 1543577607)) (node (lf 10404369013426501148682) (lf 3244301) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4228309031) (lf 990906280989769924)) (node (node (lf 5033271307) (lf 13429788191944845590604) (lf 5033271307) (lf 5033271307)) (node (lf 105014032031887) (lf 3408175) (lf 105014032031887) (lf 105014032031887)) (lf 3959775259) (lf 9003002018649834291348)) (node (node (lf 3154239495) (lf 8121147479) (lf 3154239495) (lf 3154239495)) (node (lf 11342766245) (lf 3539279) (lf 11342766245) (lf 11342766245)) (lf 106115691307167) (lf 8255152219)) (node (node (lf 47830836387863) (lf 141304224522429) (lf 47830836387863) (lf 47830836387863)) (node (lf 131403384971407) (lf 3228023) (lf 131403384971407) (lf 131403384971407)) (lf 12027736550504451858438) (lf 6510338135))) (node (node (node (lf 11208417415) (lf 16175128777) (lf 11208417415) (lf 11208417415)) (node (lf 33537051025429) (lf 3162391) (lf 33537051025429) (lf 33537051025429)) (lf 1515577) (lf 1504262753647902734)) (node (node (lf 13624369291) (lf 7449927727) (lf 13624369291) (lf 13624369291)) (node (lf 55528088969221) (lf 3506487) (lf 55528088969221) (lf 55528088969221)) (lf 35738222026781) (lf 16577667287)) (node (node (lf 1224988445433233416) (lf 1693419988264353848) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1342104577880973322) (lf 3342681) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 106115691421881) (lf 16846119115)) (node (node (lf 118208171532423) (lf 7986733119) (lf 118208171532423) (lf 118208171532423)) (node (lf 132504104607919) (lf 3277179) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013063) (lf 123160269373598)))) (node (node (node (node (lf 1138821) (lf 9445746397716005191888) (lf 1138821) (lf 1138821)) (node (lf 10330573028832560971784) (lf 1157563658807279808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1482805) (lf 1294366) (lf 1482805) (lf 1482805)) (lf 7181262859)) (node (node (lf 79791760533807327459983364) (lf 1117024664285675688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103914386137229) (lf 3490077) (lf 103914386137229) (lf 103914386137229)) (lf 106115288719529) (lf 745559)) (node (node (lf 112710479093899) (lf 16174948529) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239724199943) (lf 3195205) (lf 30239724199943) (lf 30239724199943)) (lf 16980123837) (lf 66526426865689)) (node (node (lf 29139004497941) (lf 68727731871803) (lf 29139004497941) (lf 29139004497941)) (node (lf 846773498378748044) (lf 3309923) (lf 846773498378748044) (lf 846773498378748044)) (lf 55531042054213) (lf 68725718491165))) (node (node (node (lf 10000343173) (lf 7315693637) (lf 10000343173) (lf 10000343173)) (node (lf 17044376608779) (lf 3424517) (lf 17044376608779) (lf 17044376608779)) (lf 12685058213) (lf 59928551661581)) (node (node (lf 110512261177481) (lf 16846250155) (lf 110512261177481) (lf 110512261177481)) (node (lf 52228882882575) (lf 3309863) (lf 52228882882575) (lf 52228882882575)) (lf 7084382990303170461848) (lf 7852433429)) (node (node (lf 1140973579) (lf 139104933028069) (lf 1140973579) (lf 1140973579)) (node (lf 1035927981531652230) (lf 3260747) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4362592287) (lf 119311307448473)) (node (node (lf 117108257235077) (lf 68727731888189) (lf 117108257235077) (lf 117108257235077)) (node (lf 11142328842320922066958) (lf 3408241) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 117111747289221) (lf 139103053717661))) (node (node (node (lf 2617368583) (lf 7986798663) (lf 2617368583) (lf 2617368583)) (node (lf 102814874558603) (lf 3375377) (lf 102814874558603) (lf 102814874558603)) (lf 7986405415) (lf 990904631520952460)) (node (node (lf 2885902347) (lf 62129856929839) (lf 2885902347) (lf 2885902347)) (node (lf 122606218043535) (lf 3522863) (lf 122606218043535) (lf 122606218043535)) (lf 12819341499) (lf 7986683991)) (node (node (lf 87420906365063) (lf 136905775308983) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716705222821) (lf 3277139) (lf 101716705222821) (lf 101716705222821)) (lf 864796144299327646) (lf 6376087579)) (node (node (lf 47832447049751) (lf 9445872513900345000124) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781442908838841073806) (lf 3342711) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 126458200121478) (lf 6510338079))) (node (node (node (lf 13745036271623) (lf 15503794345) (lf 13745036271623) (lf 13745036271623)) (node (lf 33537050976269) (lf 3293463) (lf 33537050976269) (lf 33537050976269)) (lf 31339772715033) (lf 123709085556937)) (node (node (lf 15944059559947) (lf 131957436268774) (lf 15944059559947) (lf 15944059559947)) (node (lf 1315106070263537668) (lf 3326265) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 68723839311925) (lf 14967038103)) (node (node (lf 79724190736521) (lf 17249018101) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550791339) (lf 3490139) (lf 12550791339) (lf 12550791339)) (lf 141300197744825) (lf 1810525)) (node (node (lf 963870386419851398) (lf 1720442135784439870) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16174686377) (lf 3391869) (lf 16174686377) (lf 16174686377)) (lf 114912455598217) (lf 53332690051161)))) (node (node (node (node (lf 872488965) (lf 1153045214564909264) (lf 872488965) (lf 872488965)) (node (lf 101715094462601) (lf 3195139) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852204085) (lf 1638472) (lf 7852204085) (lf 7852204085)) (lf 120410282221707)) (node (node (lf 110510650499207) (lf 7315742763) (lf 110510650499207) (lf 110510650499207)) (node (lf 990878240020267148) (lf 3440927) (lf 990878240020267148) (lf 990878240020267148)) (lf 136901614297257) (lf 1794263)) (node (node (lf 112709673787525) (lf 68727597867109) (lf 112709673787525) (lf 112709673787525)) (node (lf 10846928735012546469894) (lf 3211591) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 139100905971869) (lf 66526426767385)) (node (node (lf 46732801155093) (lf 139105067163867) (lf 46732801155093) (lf 46732801155093)) (node (lf 103365502861452) (lf 3506533) (lf 103365502861452) (lf 103365502861452)) (lf 46734412128261) (lf 123709890977949))) (node (node (node (lf 11074117765) (lf 6778560549) (lf 11074117765) (lf 11074117765)) (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (lf 16443154597) (lf 12249124496039062568972)) (node (node (lf 7379454313395251101828) (lf 62129722712141) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960965571011592206) (lf 3506473) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1531963) (lf 16443449557)) (node (node (lf 25840603766799) (lf 139104664461493) (lf 25840603766799) (lf 25840603766799)) (node (lf 1333096278779019300) (lf 3391821) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 34638307647519) (lf 136904298930329)) (node (node (lf 117110136348821) (lf 68726792364093) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015240155307) (lf 3506545) (lf 105015240155307) (lf 105015240155307)) (lf 1026937276964839556) (lf 9298167940976811344028))) (node (node (node (lf 4765048839) (lf 1958119) (lf 4765048839) (lf 4765048839)) (node (lf 120407194820747) (lf 3490065) (lf 120407194820747) (lf 120407194820747)) (lf 12416639143) (lf 6375956495)) (node (node (lf 9597722763) (lf 925807) (lf 9597722763) (lf 9597722763)) (node (lf 999886538786652302) (lf 3277107) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819325099) (lf 7986733143)) (node (node (lf 96217938911367) (lf 66528440393817) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524453) (lf 3391829) (lf 12416524453) (lf 12416524453)) (lf 1581121) (lf 104576584825608357357895706)) (node (node (lf 10256777044239291965446) (lf 8255365231) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879702697) (lf 3449251) (lf 11879702697) (lf 11879702697)) (lf 48933166948361) (lf 6376087583))) (node (node (node (lf 40133852209159) (lf 16711983305) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478020865789331144716) (lf 3424537) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35737953542169) (lf 123709085556881)) (node (node (lf 42332338626565) (lf 1974385) (lf 42332338626565) (lf 42332338626565)) (node (lf 99517145063557) (lf 3178813) (lf 99517145063557) (lf 99517145063557)) (lf 11658900736126696767540) (lf 1777753)) (node (node (lf 114910844559503) (lf 16712114361) (lf 114910844559503) (lf 114910844559503)) (node (lf 15772115115) (lf 3318163) (lf 15772115115) (lf 15772115115)) (lf 141300197728433) (lf 68725718605901)) (node (node (lf 48929945346069) (lf 141304224751841) (lf 48929945346069) (lf 48929945346069)) (node (lf 106114751733905) (lf 3506557) (lf 106114751733905) (lf 106114751733905)) (lf 14564335817) (lf 193520556818524)))) (node (node (node (node (lf 1409392645) (lf 876647) (lf 1409392645) (lf 1409392645)) (node (lf 119307280490633) (lf 3260675) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557072917) (lf 2031736) (lf 3557072917) (lf 3557072917)) (lf 1679437)) (node (node (lf 84122371432581) (lf 8255266891) (lf 84122371432581) (lf 84122371432581)) (node (lf 990895282651824268) (lf 3178789) (lf 990895282651824268) (lf 990895282651824268)) (lf 136902151184565) (lf 5973385285)) (node (node (lf 10537246853) (lf 66528306044981) (lf 10537246853) (lf 10537246853)) (node (lf 96218610196615) (lf 3342663) (lf 96218610196615) (lf 96218610196615)) (lf 35738356244527) (lf 123709622509769)) (node (node (lf 10182836931263069331460) (lf 138555311210682) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 25841409253391) (lf 3359083) (lf 25841409253391) (lf 25841409253391)) (lf 11953940565910847266820) (lf 123709890928845))) (node (node (node (lf 13221798021) (lf 1876133) (lf 13221798021) (lf 13221798021)) (node (lf 50031738707979) (lf 3326217) (lf 50031738707979) (lf 50031738707979)) (lf 4228325431) (lf 121510062301381)) (node (node (lf 1138699) (lf 68727060930637) (lf 1138699) (lf 1138699)) (node (lf 86441664369572064459407374) (lf 3260715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8254890043) (lf 14832803989)) (node (node (lf 2080497675) (lf 1117027413064843444) (lf 2080497675) (lf 2080497675)) (node (lf 1333096278779002888) (lf 3359055) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 106115691405487) (lf 9150562459341049888920)) (node (node (lf 954862087519248516) (lf 14020088513050138345532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96218744414351) (lf 3228021) (lf 96218744414351) (lf 96218744414351)) (lf 4899528711) (lf 1826911))) (node (node (node (lf 11208302727) (lf 16040911015) (lf 11208302727) (lf 11208302727)) (node (lf 981886983818403978) (lf 3227925) (lf 981886983818403978) (lf 981886983818403978)) (lf 16577454263) (lf 7449665551)) (node (node (lf 10403045515) (lf 7449960495) (lf 10403045515) (lf 10403045515)) (node (lf 8191210140077751713934) (lf 3506485) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16845856939) (lf 7986667543)) (node (node (lf 1187857) (lf 1693419988264583256) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3424599) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1441187619047702584) (lf 14832853147)) (node (node (lf 100615582834823) (lf 8255299647) (lf 100615582834823) (lf 100615582834823)) (node (lf 106114751783081) (lf 3187075) (lf 106114751783081) (lf 106114751783081)) (lf 12101460469257547055112) (lf 778271))) (node (node (node (lf 40133315338245) (lf 16712081577) (lf 40133315338245) (lf 40133315338245)) (node (lf 85837127663780156267462668) (lf 3162395) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 66524279119897) (lf 132505178546321)) (node (node (lf 81000833945388945089052676) (lf 202317723713644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026919682362613892) (lf 3375425) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139101174472891) (lf 66526426882121)) (node (node (lf 792713258540826760) (lf 16711884985) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1053944579064422538) (lf 3473761) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1153027620231151800) (lf 68725987057749)) (node (node (lf 48929945329673) (lf 141304224555201) (lf 48929945329673) (lf 48929945329673)) (node (lf 450613) (lf 3408255) (lf 450613) (lf 450613)) (lf 6107537483) (lf 141302345490653))))) (node (node (node (node (node (lf 90119) (lf 141302345474265) (lf 90119) (lf 90119)) (node (lf 10330573028832560988180) (lf 1157563659344281824) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1532085) (lf 1179664) (lf 1532085) (lf 1532085)) (lf 58829040082955)) (node (node (lf 40133852274697) (lf 1080990369708572840) (lf 40133852274697) (lf 40133852274697)) (node (lf 103914386186381) (lf 3391773) (lf 103914386186381) (lf 103914386186381)) (lf 94298575369917379513745432) (lf 1080987069898621072)) (node (node (lf 9731940491) (lf 141303419363537) (lf 9731940491) (lf 9731940491)) (node (lf 30239321546759) (lf 3522881) (lf 30239321546759) (lf 30239321546759)) (lf 106115557138589) (lf 53332287332377)) (node (node (lf 936845489248239752) (lf 8389615675) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11476967565) (lf 3195235) (lf 11476967565) (lf 11476967565)) (lf 46734412161093) (lf 68725718556749))) (node (node (node (lf 4630814725) (lf 15705358564) (lf 4630814725) (lf 4630814725)) (node (lf 972878684850667656) (lf 3350935) (lf 972878684850667656) (lf 972878684850667656)) (lf 12416622757) (lf 51132458688525)) (node (node (lf 110512261111941) (lf 16040943819) (lf 110512261111941) (lf 110512261111941)) (node (lf 52228882915343) (lf 3211559) (lf 52228882915343) (lf 52228882915343)) (lf 136902151184553) (lf 6241820693)) (node (node (lf 1171471) (lf 13724936103172250566708) (lf 1171471) (lf 1171471)) (node (lf 127005338427527) (lf 3490121) (lf 127005338427527) (lf 127005338427527)) (lf 4362592311) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 68727732084797) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049777679) (lf 3260781) (lf 61026049777679) (lf 61026049777679)) (lf 125908377215173) (lf 139103322218653))) (node (node (node (lf 2617319431) (lf 7986864231) (lf 2617319431) (lf 2617319431)) (node (lf 87421711769739) (lf 3260685) (lf 87421711769739) (lf 87421711769739)) (lf 4228309015) (lf 8117504253868195217548)) (node (node (lf 1812062219) (lf 1957999) (lf 1812062219) (lf 1812062219)) (node (lf 122606218076303) (lf 3440943) (lf 122606218076303) (lf 122606218076303)) (lf 8254873643) (lf 1761367)) (node (node (lf 3154370575) (lf 8121147447) (lf 3154370575) (lf 3154370575)) (node (lf 101716168335497) (lf 3162451) (lf 101716168335497) (lf 101716168335497)) (lf 105015911243935) (lf 6241869851)) (node (node (lf 47830433718279) (lf 139104664395965) (lf 47830433718279) (lf 47830433718279)) (node (lf 131403384938639) (lf 3252619) (lf 131403384938639) (lf 131403384938639)) (lf 127008023060679) (lf 6510338135))) (node (node (node (lf 13356032135) (lf 16175128745) (lf 13356032135) (lf 13356032135)) (node (lf 33537051025421) (lf 3211543) (lf 33537051025421) (lf 33537051025421)) (lf 35737953558569) (lf 1504262754990112782)) (node (node (lf 13624500363) (lf 909359) (lf 13624500363) (lf 13624500363)) (node (lf 55528894275589) (lf 3178809) (lf 55528894275589) (lf 55528894275589)) (lf 68723839311931) (lf 14564384919)) (node (node (lf 149534722342924) (lf 1693419988130136120) (lf 149534722342924) (lf 149534722342924)) (node (lf 1342130966965370923) (lf 3359067) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 106115691421873) (lf 14698504347)) (node (node (lf 118209782210711) (lf 7449862207) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849681) (lf 3309947) (lf 132503030849681) (lf 132503030849681)) (lf 14027399367) (lf 123160269340830)))) (node (node (node (node (lf 1138823) (lf 1013431976714764496) (lf 1138823) (lf 1138823)) (node (lf 84122774184073) (lf 1157561459784024256) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094107701) (lf 1376296) (lf 4094107701) (lf 4094107701)) (lf 58829979607051)) (node (node (lf 79791760605869319544422404) (lf 1925227) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 121506572181645) (lf 3522845) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719513) (lf 185823505596500)) (node (node (lf 13758472331) (lf 141303419117745) (lf 13758472331) (lf 13758472331)) (node (lf 56628540203047) (lf 3260741) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 66526963769417)) (node (node (lf 46731190542357) (lf 8255266907) (lf 46731190542357) (lf 46731190542357)) (node (lf 103365905563812) (lf 3342691) (lf 103365905563812) (lf 103365905563812)) (lf 46734143692805) (lf 105181121517887267174711324))) (node (node (node (lf 11074084997) (lf 7315693605) (lf 11074084997) (lf 11074084997)) (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (lf 12685058197) (lf 59929625468941)) (node (node (lf 110512261243017) (lf 15772246187) (lf 110512261243017) (lf 110512261243017)) (node (lf 52231030431767) (lf 3326247) (lf 52231030431767) (lf 52231030431767)) (lf 9150449853405433594024) (lf 102762974726248130400518164)) (node (node (lf 17043571204103) (lf 139104933028053) (lf 17043571204103) (lf 17043571204103)) (node (lf 1384489) (lf 3293515) (lf 1384489) (lf 1384489)) (lf 34638576082975) (lf 136903762026649)) (node (node (lf 117110136316053) (lf 68727329366109) (lf 117110136316053) (lf 117110136316053)) (node (lf 11142328850567594852366) (lf 3441009) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1026937276964864197) (lf 139103053652125))) (node (node (node (lf 4764852231) (lf 7986798631) (lf 4764852231) (lf 4764852231)) (node (lf 120407060603019) (lf 3408145) (lf 120407060603019) (lf 120407060603019)) (lf 7986405399) (lf 990906280989720716)) (node (node (lf 5033385995) (lf 7584211047) (lf 5033385995) (lf 5033385995)) (node (lf 122608365592727) (lf 3162419) (lf 122608365592727) (lf 122608365592727)) (lf 12685107371) (lf 5973401623)) (node (node (lf 96216999387271) (lf 136356019618006) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121808009) (lf 3293523) (lf 97318121808009) (lf 97318121808009)) (lf 864796144299262110) (lf 8255135819)) (node (node (lf 10256632915856673923078) (lf 1153060609606779068) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8781505959783715651726) (lf 3375481) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1646665) (lf 6510338079))) (node (node (node (lf 22541129293831) (lf 16712081637) (lf 22541129293831) (lf 22541129293831)) (node (lf 51129237020685) (lf 3326231) (lf 51129237020685) (lf 51129237020685)) (lf 66524279136297) (lf 132505178579145)) (node (node (lf 42332338626571) (lf 131957436268718) (lf 42332338626571) (lf 42332338626571)) (node (lf 12148088997) (lf 3359035) (lf 12148088997) (lf 12148088997)) (lf 68723839311901) (lf 14430036119)) (node (node (lf 114908697059469) (lf 141303956283609) (lf 114908697059469) (lf 114908697059469)) (node (lf 11745452171) (lf 3539291) (lf 11745452171) (lf 11745452171)) (lf 141300197744817) (lf 53332555817037)) (node (node (lf 1253401) (lf 1720442135247568958) (lf 1253401) (lf 1253401)) (node (lf 12953460881) (lf 3416479) (lf 12953460881) (lf 12953460881)) (lf 14564270277) (lf 1585320401457348696)))) (node (node (node (node (lf 1409359877) (lf 1153045214430691536) (lf 1409359877) (lf 1409359877)) (node (lf 119307280507017) (lf 3219847) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074917) (lf 1671244) (lf 4094074917) (lf 4094074917)) (lf 129206375243915)) (node (node (lf 92919001325703) (lf 8255299691) (lf 92919001325703) (lf 92919001325703)) (node (lf 990895282651873428) (lf 3473695) (lf 990895282651873428) (lf 990895282651873428)) (lf 136901614297241) (lf 14631485652)) (node (node (lf 10537279629) (lf 68727597867093) (lf 10537279629) (lf 10537279629)) (node (lf 10847144912192706764806) (lf 3227975) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16980091037) (lf 103971162662587912732344344)) (node (node (lf 29139004465157) (lf 139105067163835) (lf 29139004465157) (lf 29139004465157)) (node (lf 103365905514636) (lf 3359079) (lf 103365905514636) (lf 103365905514636)) (lf 55531042021381) (lf 139103053766861))) (node (node (node (lf 13221601413) (lf 13134604257418382180388) (lf 13221601413) (lf 13221601413)) (node (lf 32437673615371) (lf 3383707) (lf 32437673615371) (lf 32437673615371)) (lf 16443154581) (lf 12249124504285601153036)) (node (node (lf 7379454317793297612932) (lf 68726792478797) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551960982613777399830) (lf 3522857) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228358203) (lf 14564368533)) (node (node (lf 2080514063) (lf 139104664330421) (lf 2080514063) (lf 2080514063)) (node (lf 1333088032240467976) (lf 3457357) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 4228309039) (lf 136903761928345)) (node (node (lf 117110136283269) (lf 14020088513050675347548) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524510351) (lf 3539313) (lf 97318524510351) (lf 97318524510351)) (lf 1630279) (lf 9298167940976811278492))) (node (node (node (lf 79187223900077411688054791) (lf 2023655) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 120409073901723) (lf 3522833) (lf 120409073901723) (lf 120409073901723)) (lf 12416639127) (lf 7449698319)) (node (node (lf 10403029131) (lf 7584210991) (lf 10403029131) (lf 10403029131)) (node (lf 999903581552459926) (lf 3309875) (lf 999903581552459926) (lf 999903581552459926)) (lf 12819325083) (lf 6376054807)) (node (node (lf 711647915559436422) (lf 66528440393785) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11342749833) (lf 3490133) (lf 11342749833) (lf 11342749833)) (lf 35738356260921) (lf 14967087323)) (node (node (lf 87421443301511) (lf 8255365215) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953460911) (lf 3473785) (lf 12953460911) (lf 12953460911)) (lf 1477229061188665412) (lf 778327))) (node (node (node (lf 40134925950983) (lf 16711983273) (lf 40134925950983) (lf 40134925950983)) (node (lf 10478164980977407000588) (lf 3473689) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 66524816023605) (lf 132505178579089)) (node (node (lf 42333143965709) (lf 202317723713644) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148056197) (lf 3244349) (lf 12148056197) (lf 12148056197)) (lf 11658900734477227950108) (lf 53332287348809)) (node (node (lf 114908697043081) (lf 136905641107641) (lf 114908697043081) (lf 114908697043081)) (node (lf 15771984011) (lf 3375457) (lf 15771984011) (lf 15771984011)) (lf 141300197695665) (lf 51133398229021)) (node (node (lf 31337759301641) (lf 141304224751809) (lf 31337759301641) (lf 31337759301641)) (node (lf 132504104607913) (lf 3539325) (lf 132504104607913) (lf 132504104607913)) (lf 14027399305) (lf 193520556818520)))) (node (node (node (node (lf 2483134469) (lf 194620672491620) (lf 2483134469) (lf 2483134469)) (node (lf 828746454143238280) (lf 3285391) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7852171301) (lf 2064508) (lf 7852171301) (lf 7852171301)) (lf 51132458688581)) (node (node (lf 92918464454789) (lf 8255266859) (lf 92918464454789) (lf 92918464454789)) (node (lf 1302559) (lf 3260709) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 7852466261)) (node (node (lf 112710479093893) (lf 66528305913909) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338443943) (lf 3375433) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 136904298930391)) (node (node (lf 10182981046451145187332) (lf 138004414546106) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34637770743823) (lf 3391851) (lf 34637770743823) (lf 34637770743823)) (lf 11953940565911115702276) (lf 139103322218709))) (node (node (node (lf 7231862348606289805445) (lf 16443547845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404224882845128286218) (lf 3358987) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 3825655847) (lf 114912724033677)) (node (node (lf 1006739467) (lf 68726792429645) (lf 1006739467) (lf 1006739467)) (node (lf 87421577519247) (lf 3309867) (lf 87421577519247) (lf 87421577519247)) (lf 4228341803) (lf 16443416773)) (node (node (lf 3154239499) (lf 1135041811574325428) (lf 3154239499) (lf 3154239499)) (node (lf 97318121824421) (lf 3408207) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 1794139)) (node (node (lf 1237015) (lf 14020088509751603462204) (lf 1237015) (lf 1237015)) (node (lf 131403384971431) (lf 3309941) (lf 131403384971431) (lf 131403384971431)) (lf 56629748359175) (lf 6510338139))) (node (node (node (lf 10134610055) (lf 16577781959) (lf 10134610055) (lf 10134610055)) (node (lf 981886983952621706) (lf 3277077) (lf 981886983952621706) (lf 981886983952621706)) (lf 12282290327) (lf 7449862159)) (node (node (lf 11476787339) (lf 7449960495) (lf 11476787339) (lf 11476787339)) (node (lf 1351717) (lf 3522869) (lf 1351717) (lf 1351717)) (lf 16845856923) (lf 103367511432038939215052822)) (node (node (lf 9346855575561) (lf 1693419988264583224) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400875) (lf 3178841) (lf 1400875) (lf 1400875)) (lf 175926223028284) (lf 14967070923)) (node (node (lf 118207768879239) (lf 8255168575) (lf 118207768879239) (lf 118207768879239)) (node (lf 97318524493969) (lf 3195259) (lf 97318524493969) (lf 97318524493969)) (lf 1477229061188665352) (lf 123710025195679))) (node (node (node (lf 22541666164741) (lf 16174882985) (lf 22541666164741) (lf 22541666164741)) (node (lf 10478164998020038557708) (lf 3244315) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 35737953443865) (lf 132506252353681)) (node (node (lf 9887797105876965343236) (lf 24696987758) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1368103) (lf 3408193) (lf 1368103) (lf 1368103)) (lf 12685107357) (lf 48934106505241)) (node (node (lf 936828446616682632) (lf 9445854497302812229816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11879669925) (lf 3490145) (lf 11879669925) (lf 11879669925)) (lf 1153027620231151792) (lf 53332555767837)) (node (node (lf 48932092846101) (lf 141303956250849) (lf 48932092846101) (lf 48932092846101)) (node (lf 483381) (lf 3441023) (lf 483381) (lf 483381)) (lf 7181279307) (lf 123710025179345))))) (node (node (node (node (node (lf 141837671120900) (lf 141302345474257) (lf 141837671120900) (lf 141837671120900)) (node (lf 84628054252196339615170568) (lf 1157563659344281792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1532087) (lf 1245208) (lf 1532087) (lf 1532087)) (lf 7181393995)) (node (node (lf 40134926016521) (lf 1117019166727536808) (lf 40134926016521) (lf 40134926016521)) (node (lf 121506572230797) (lf 3440925) (lf 121506572230797) (lf 121506572230797)) (lf 94300641436780481776877592) (lf 712789)) (node (node (lf 112709673787531) (lf 17248952529) (lf 112709673787531) (lf 112709673787531)) (node (lf 56628540153895) (lf 3547567) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472885) (lf 66526426865737)) (node (node (lf 1220629) (lf 68727732002907) (lf 1220629) (lf 1220629)) (node (lf 12684976269) (lf 3228003) (lf 12684976269) (lf 12684976269)) (lf 55530505183301) (lf 51132995575837))) (node (node (node (lf 78582687194285503361908741) (lf 1876069) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 972878684850651272) (lf 3391749) (lf 972878684850651272) (lf 972878684850651272)) (lf 12416622741) (lf 59928551710733)) (node (node (lf 92919001391241) (lf 16040943787) (lf 92919001391241) (lf 92919001391241)) (node (lf 52231030431771) (lf 3227943) (lf 52231030431771) (lf 52231030431771)) (lf 136902151184537) (lf 7852433477)) (node (node (lf 17043571204107) (lf 13724918087123332661300) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035923583082487942) (lf 3539273) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356146207) (lf 136904298930389)) (node (node (lf 117108525703317) (lf 68727732019293) (lf 117108525703317) (lf 117108525703317)) (node (lf 11142112669538808283150) (lf 3285391) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 117111478853765) (lf 139103053717709))) (node (node (node (lf 4764803079) (lf 7449927751) (lf 4764803079) (lf 4764803079)) (node (lf 102815008792731) (lf 3293453) (lf 102815008792731) (lf 102815008792731)) (lf 7986470967) (lf 936861435992506508)) (node (node (lf 2885804043) (lf 7584211051) (lf 2885804043) (lf 2885804043)) (node (lf 122608365592731) (lf 3457327) (lf 122608365592731) (lf 122608365592731)) (lf 8254873627) (lf 6376071255)) (node (node (lf 87420906365067) (lf 13798705064517816729654) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416524455) (lf 3195219) (lf 12416524455) (lf 12416524455)) (lf 105015642808479) (lf 6376087627)) (node (node (lf 30238650327047) (lf 1153060609606975708) (lf 30238650327047) (lf 30238650327047)) (node (lf 7010555477762724118670) (lf 3277175) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 118210990497927) (lf 53332690001951))) (node (node (node (lf 7305658333200028598407) (lf 16711999689) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51129237069837) (lf 3227927) (lf 51129237069837) (lf 51129237069837)) (lf 35737953558553) (lf 1504262754990080014)) (node (node (lf 7453250302387237781643) (lf 132507192090799) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1315079681179164676) (lf 3211577) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 68723570860061) (lf 14967038151)) (node (node (lf 149534722342920) (lf 136905775554745) (lf 149534722342920) (lf 149534722342920)) (node (lf 1342130966160039946) (lf 3391835) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 141300197744829) (lf 16846119067)) (node (node (lf 963857191877664902) (lf 1720442135784570974) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953460905) (lf 3342715) (lf 12953460905) (lf 12953460905)) (lf 114912455614601) (lf 122610177982622)))) (node (node (node (node (lf 9262121092) (lf 1153045214564942040) (lf 9262121092) (lf 9262121092)) (node (lf 101715094462613) (lf 3162371) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639461) (lf 1425454) (lf 3825639461) (lf 3825639461)) (lf 12175328519691929477130)) (node (node (lf 84122371432583) (lf 7449976939) (lf 84122371432583) (lf 84122371432583)) (node (lf 121508719730837) (lf 3359007) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184567) (lf 1761493)) (node (node (lf 86321394720901) (lf 1153054011731607728) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628003266567) (lf 3293509) (lf 56628003266567) (lf 56628003266567)) (lf 12685058205) (lf 53332287234073)) (node (node (lf 29138736029701) (lf 8255135803) (lf 29138736029701) (lf 29138736029701)) (node (lf 96768433094796) (lf 3391845) (lf 96768433094796) (lf 96768433094796)) (lf 55530236715013) (lf 123709890977997))) (node (node (node (lf 13221568645) (lf 7852564549) (lf 13221568645) (lf 13221568645)) (node (lf 50029859676187) (lf 3482023) (lf 50029859676187) (lf 50029859676187)) (lf 16443220149) (lf 12249124504285601153092)) (node (node (lf 6198790635083801870468) (lf 1126030764498567338) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52231030431759) (lf 3424553) (lf 52231030431759) (lf 52231030431759)) (lf 9150418326558640242840) (lf 14832836821)) (node (node (lf 25839664226311) (lf 139104933028021) (lf 25839664226311) (lf 25839664226311)) (node (lf 31338833174537) (lf 3342667) (lf 31338833174537) (lf 31338833174537)) (lf 4228341807) (lf 136904298930377)) (node (node (lf 99516339626117) (lf 68727329366077) (lf 99516339626117) (lf 99516339626117)) (node (lf 11142328850567594819598) (lf 3457393) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1026932878649892996) (lf 9298167940976811344076))) (node (node (node (lf 2617434119) (lf 6912794663) (lf 2617434119) (lf 2617434119)) (node (lf 120409073885339) (lf 3440913) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730989123407757334) (lf 7449698375)) (node (node (lf 5033517067) (lf 7584211047) (lf 5033517067) (lf 5033517067)) (node (lf 122608365592719) (lf 3195187) (lf 122608365592719) (lf 122608365592719)) (lf 12685107355) (lf 52232775720983)) (node (node (lf 96217938927759) (lf 135805122822326) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653541) (lf 3342675) (lf 11879653541) (lf 11879653541)) (lf 864796144030826654) (lf 6107521051)) (node (node (lf 10256777044239291973655) (lf 1139548161054572732) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8781505959783715618958) (lf 3408249) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 40136939708425) (lf 778331))) (node (node (node (lf 40133315338247) (lf 16175112393) (lf 40133315338247) (lf 40133315338247)) (node (lf 51131384569877) (lf 3375385) (lf 51131384569877) (lf 51131384569877)) (lf 66524279136281) (lf 114912724066449)) (node (node (lf 42333143932939) (lf 131957436235950) (lf 42333143932939) (lf 42333143932939)) (node (lf 11342749829) (lf 3391803) (lf 11342749829) (lf 11342749829)) (lf 68723570810909) (lf 16577650839)) (node (node (lf 97316511015049) (lf 141303956283577) (lf 97316511015049) (lf 97316511015049)) (node (lf 15772016811) (lf 3178845) (lf 15772016811) (lf 15772016811)) (lf 106115557171377) (lf 68725987057755)) (node (node (lf 13745439023113) (lf 1720439936224313406) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174817457) (lf 3441021) (lf 16174817457) (lf 16174817457)) (lf 119310502109321) (lf 1585320401457348696)))) (node (node (node (node (lf 2483101701) (lf 843877) (lf 2483101701) (lf 2483101701)) (node (lf 119309428007063) (lf 3227907) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074901) (lf 1835104) (lf 4094074901) (lf 4094074901)) (lf 119860459298954)) (node (node (lf 110511187370119) (lf 7449960523) (lf 110511187370119) (lf 110511187370119)) (node (lf 990895282651873420) (lf 3490079) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115288703145) (lf 1744981)) (node (node (lf 112710479126669) (lf 68727597867061) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109417990) (lf 3260743) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9298023808194401697948) (lf 103972048137830297584173080)) (node (node (lf 46731190509573) (lf 139105067032763) (lf 46731190509573) (lf 46731190509573)) (node (lf 1433647) (lf 3424615) (lf 1433647) (lf 1433647)) (lf 11953868503918762827780) (lf 121510733389981))) (node (node (node (lf 11074183301) (lf 2007269) (lf 11074183301) (lf 11074183301)) (node (lf 50029859659787) (lf 3490055) (lf 50029859659787) (lf 50029859659787)) (lf 9002857885867424645268) (lf 12249124504285601103884)) (node (node (lf 7379454317793767399558) (lf 68727060930661) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10551960982613777399822) (lf 3195179) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4094124075) (lf 14832804037)) (node (node (lf 3154255887) (lf 1135043461982748884) (lf 3154255887) (lf 3154255887)) (node (lf 10920724715757726105608) (lf 3490125) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228309023) (lf 9150593986187843240136)) (node (node (lf 954848893111279748) (lf 14020088513050675347516) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97318524477583) (lf 3178869) (lf 97318524477583) (lf 97318524477583)) (lf 5839069255) (lf 9298154428528259072156))) (node (node (node (lf 9597689991) (lf 1892551) (lf 9597689991) (lf 9597689991)) (node (lf 981871590655615114) (lf 3178773) (lf 981871590655615114) (lf 981871590655615114)) (lf 12819292327) (lf 7449862215)) (node (node (lf 11476770955) (lf 7584210991) (lf 11476770955) (lf 11476770955)) (node (lf 999903581552459918) (lf 3326259) (lf 999903581552459918) (lf 999903581552459918)) (lf 16845889723) (lf 7986667591)) (node (node (lf 783705509597364358) (lf 66528440164409) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879653513) (lf 3539285) (lf 11879653513) (lf 11879653513)) (lf 1441187619047702584) (lf 14832853195)) (node (node (lf 100615985504407) (lf 8255365183) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702673) (lf 3506553) (lf 11879702673) (lf 11879702673)) (lf 12101460469257547055112) (lf 6376054815))) (node (node (node (lf 13745036271621) (lf 15369576617) (lf 13745036271621) (lf 13745036271621)) (node (lf 10478164998020038606868) (lf 3490073) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 31339638497305) (lf 132506252353737)) (node (node (lf 42333143932933) (lf 202317723713644) (lf 42333143932933) (lf 42333143932933)) (node (lf 15369412773) (lf 3309885) (lf 15369412773) (lf 15369412773)) (lf 12953559227) (lf 66526963769431)) (node (node (lf 114910844559501) (lf 17249018073) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816082649227) (lf 3408225) (lf 102816082649227) (lf 102816082649227)) (lf 869299194305118384) (lf 68725718605853)) (node (node (lf 48929945346057) (lf 141304224686305) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607889) (lf 3359103) (lf 132504104607889) (lf 132504104607889)) (lf 7969930299079227113608) (lf 193520556802136)))) (node (node (node (node (lf 4630618117) (lf 1892581) (lf 4630618117) (lf 4630618117)) (node (lf 972861642219094152) (lf 3293443) (lf 972861642219094152) (lf 972861642219094152)) (lf 7852171285) (lf 59928551710789)) (node (node (lf 110510650499205) (lf 7181262891) (lf 110510650499205) (lf 110510650499205)) (node (lf 17044242358287) (lf 3309861) (lf 17044242358287) (lf 17044242358287)) (lf 136901614280873) (lf 5973385237)) (node (node (lf 13758472325) (lf 68727329300565) (lf 13758472325) (lf 13758472325)) (node (lf 100616656707719) (lf 3408201) (lf 100616656707719) (lf 100616656707719)) (lf 4362592315) (lf 123709622509721)) (node (node (lf 10182981059645284720644) (lf 2072701) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 61027123585067) (lf 3457387) (lf 61027123585067) (lf 61027123585067)) (lf 117111747322053) (lf 123709890928797))) (node (node (node (lf 1105927) (lf 16443547813) (lf 1105927) (lf 1105927)) (node (lf 10404368998033204142090) (lf 3391755) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 3825655831) (lf 121510062301325)) (node (node (lf 1812045835) (lf 13429788193594314408036) (lf 1812045835) (lf 1812045835)) (node (lf 105014032031895) (lf 3326251) (lf 105014032031895) (lf 105014032031895)) (lf 4228341787) (lf 14295802005)) (node (node (lf 25840603750407) (lf 2023543) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716168335525) (lf 3457359) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 6376104027)) (node (node (lf 17044108140551) (lf 141304224768221) (lf 17044108140551) (lf 17044108140551)) (node (lf 105015105904783) (lf 3342709) (lf 105015105904783) (lf 105015105904783)) (lf 6912925767) (lf 6510338139))) (node (node (node (lf 11208351879) (lf 15503777959) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3293461) (lf 1286173) (lf 1286173)) (lf 16577388695) (lf 1504262754990112838)) (node (node (lf 13624270987) (lf 909415) (lf 13624270987) (lf 13624270987)) (node (lf 29139809902597) (lf 3424567) (lf 29139809902597) (lf 29139809902597)) (lf 9224227824150619963546) (lf 14967054551)) (node (node (lf 1224988445433233416) (lf 13872496543863466033208) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32438747488267) (lf 3211609) (lf 32438747488267) (lf 32438747488267)) (lf 175926223028280) (lf 16846151899)) (node (node (lf 118209782161559) (lf 7986864223) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 3219847) (lf 132503030849705) (lf 132503030849705)) (lf 1477229061188648968) (lf 123710025162911))) (node (node (node (lf 40133852209157) (lf 16711753897) (lf 40133852209157) (lf 40133852209157)) (node (lf 86322065875085) (lf 3277083) (lf 86322065875085) (lf 86322065875085)) (lf 66524816023593) (lf 1080987069898653896)) (node (node (lf 9887797112474035109892) (lf 24696987756) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239724216359) (lf 3440961) (lf 30239724216359) (lf 30239724216359)) (lf 16980091067) (lf 66526426882073)) (node (node (lf 7674638247921714299016) (lf 2056315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12685025451) (lf 3514795) (lf 12685025451) (lf 12685025451)) (lf 1153027620231119024) (lf 68725987057741)) (node (node (lf 48932092846089) (lf 141303956250817) (lf 48932092846089) (lf 48932092846089)) (node (lf 483383) (lf 3473791) (lf 483383) (lf 483383)) (lf 5167996939) (lf 141302345490649))))))
set_option maxRecDepth 524288 in
private def p649810 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x364e37c87050d19362e28c84591b160b4a6c8cd190ab9363e2b08d6f9a3623fa11fcd6f047d363624087111b0b1fdc6becb7d14622c0c2b0423f803602fc1308d3f181630440c380e9181208a41488293182e301c6c2823f01fe186c3d787551a6a075c6be423f982e35046c28c0704c2302c0c380e9181208a414884e1052608fc60a87970d2a0764110821d0dbe01a416a82d30a32362e0928d898aba361e68c8166847f305c6c28c071816061c0748261181208a4149876b052202fc00d861b0f5e1a4c39e87551a6a08fc0eb8a7b14fa088410e82d514222864379873700d2151c52b8a170fee02b4607819b000e2de46068411083628b41808aaf066136166038c0b030e03a41308c0904520a4427082930ed602fc00d86970d5e067452b8a1114f634d411e823f03ae12fc3a582210fe6118c6c1cb811b03359c2ad4d7f8ea2107c4dc4d7d88a20b526bdc6ab137135e63fb8d7782ce35d65bd8d73976229426b8c1670ac2346668c8a509adf006c05f82611a7e302c6088187181208a46038d6501fd35b63dd87f29acb03a414982911aca13843b58c170c361ebc3aa8d35092a075c16a82210a321bcc6b5cd2b0fed35a62ae8d6794662c126b2c6af1a6a12546b1c1d7044135061308c09030e03a411482910a1235026b0c071060208246afc33914ea2ac65d88ab09973090465c819a9abb337c60d4d5b9a761fda6a5ca11168a1a32634cb7d18d226ea671cce319bd35060c380e904c230241148291182e352c21c8d411ab3145460e4d5794622df43f94d55946a2fdc4f64d53875a2dd46a8cbf915813506608818701d20984604822905221384149876b017e006c07c8a41148633bc69f8a11143229ec5668a5b1a81341e683855a9a9f02740074d419a9e12fc6a04d4f9a9e10040d084c70e0a1aac4dc8c4d0fed353e1fe84110482156c3e08d4d960a1fcc5198b809a97061c0748261181208a469a82909a0f2c1468389b89a9310046a3ca7d1a8b2f145684d438d1e1a4c3d74d41854e09042008751083e26e45f58a2916ee1fca69fca431432296c5208a1114f608f411f83fd0d12068269ec7f31a77339447f4d3997622eba69bcd1516f134d628784fd081134ce16a82d7029607a2698c41f137934be110822700b207aa689cd13137134b637987f11a572df45188d2996061572693c4810e22156c692cb031a4728c45be87f69a43156c3f88d1f960634765bf8b7c9a372ebc68ccbb11601345e57f8d1597a629ca689cbeb1452344657e855c9a1f306c686c7271a09342e5da8d0986722ad65198ab49a0f28cc5fa4d059296337a681c8d313d9340624681df19f133fe5fc8bf699fb26143a8824114fa28645688b490802064c3464cfb8e4e337a67cc71f044133de5178baf11fd33d6379870d044e02a46094cf3975633c65f68bea99df29045218a11143229ec52d8ced833606741fe8ceb8d120902674c7930f3e1a540f287df05a9339e04f8c1299cb2ebc5d88b7a989b31345f54ce388be0b543aa87e099c32ddc3f64cdf92fa1ae441b893c99bb15040eb848d05aa088466dc7550d5e1b7c34a4cd98136003a66bc1d70442087c228809b05a2051c0074cd588c611fc662821c99a721b44124cd193d627b44228946999f2fac5f68afc999b11441104ccb8bbe304a664c4510811331e2318465044e33160538c0c998726e44dd8829124d33062dd8660997f22ec47f4cbd8b76175a522ca1d148932ee4dd89bd130a260c20f86ab0482068465cca7b17b6295a65bc5190a56302c0a782d8996b02742768c09021e0fa40c24cb392fa214c41b8824996313b42ae44ab880a101c2554caf8afa160429e854109361022656ccad102620443c88726995b1f743ef8727194e2052655c81310221d6c39341f389c20e2a0f7c1ef03e6177a654cc210c3203941e84ca78f3a1e4434a4ca589c2326a651cc9305d62b345ed8a9a9943144c2808408993f06f40c381ef193b087460347278e3a1c9a64dc92b13a132660c4818d18a9325e1268292992b16242c28c55800e315434647278e4e1a52649c4e909c61002648c14d0292003a647c125191b1f6c15b4c8b88022b3c5688a1514322a9455c8c8b07520eb418a82ab109a27ba645c3691036227418a89ed05560eba644c35f02720eb2643c083010a32166098c8390fa3032640c8530c9219344528839104931fe295855698fb31e46064c7b90e22092439c87310ce209263cc87b1835319e60d887910f6319a63bc91312c931d60b28c7394a6234c5188bb311f931c65428bed179d31be5bb8c6d97da2cca635ca8b18d32dfc5f94c67981a02246094c65921e3062631c863104930e65c5881c98671e0c61c8c33168a31865ed8bb698bf21fc6094c5d8f1e1a5262dc849062931660038a21143d315e3e587f498ab2d2c629cba71435314624584970811313e62487f6989b2fb45bb4c4b91ce303a624cb77188f2fb45424c458fea310e5478bf916e9310624f8493081130fe3088648987b259460d4c3b8e361c9434a4c398ee21df43464c378f061fda61ac561182130ce351892898631cbc4f98814985f04141b6838e985b14743e08239056a0adc02481d098571b0421a893a9853303418e8c0e984f1ef43e1868c984b3034178839498472324467881c9843037c30c4c1f91fa23fc422888f1039) (ReplayFast.packedGroup 6 0x30407c463b8522091467182470eb610246fe863b125e10dc1a782f302f634a60a5800e8c7710246718c17182230743d7863b196b0fa40bd463b99c61dac0a7814b181e003c29487c905e61fc401e8b7d0c7628c465a8d2899c702446a74261981230440c382610902301c66a8cd783ae34d2130cc090512118c60880e9183609840f6847d181a338c34886930eaa1e646998cd710fe1ce2699cd33099615240a783dd05a605ec02c81e899c70a2469a851507d2335c357869503ca1b7c16a82d308ae051c0a5800f05de02741ad4cd7880634146f9845b19c5098660d8c090512118c0c38c0719ae1d5469a81d7043a0b4c047826099af36946fd8695001a1abc35c8cd71c0f25f4702c855129d380e43a882499bf1abc3d58cde9c03118c240847f180e303466a80a703b2089c6ffc6af0d2937f635c87a9086e21ec43f834f06aa19fc0c24dfb9b4a1a543578221044e075466c4df18a3235aa6d2c7231a8307641104d07937613245f48bf915d933b61d788fb19d72b045fc8ba899d306040c28261828e336211ec18701d208a41308c091b4a08f265dc8d511ed29ee393848f1a0908f6676818704520984604823d1822341c65d8c1b19d602fc00d80e905260a443b587930f4a1e7c2708c1d0d2a1b1469a84391be20984604818701d208a41488a7b047a0a4c69a84390f261e7c34a86c50f4a30742708d070ff61dac6768c111976306c67580bf0036302c0f28ce905a61464092855b15fa33f45148beb1372107c3558d411bb533ae07484630902301c14982910f261e7c40286950442077c69a4cbb982208f468389fd183227cc60e8261181202fc114801b030e03a414982910ed61e8c2708c15117632ec69a8beb087228a457e85610aba10446754df986762abc5168a4f02cd37de427831499a721846694dcf82ce36a61d68d8b9aa2292a69fcc19121e303c63d8c0c9a272f5c53bcb7f14ed343e0e1855b15f62bfc51a8a2d151e29cc15c86c704112a065b98a809a0f344c6058ced182208f41308c09017e08a400d818701d20a4c148876b0f261e943cf84e10d2a3074362850f1a6a10e46d48d0708c6343a689cced14f6304411e8261181202fc114801b030e03a414982910ed61e4c3d287a30f3e138434a8c1d182a1f7c69a8ce90a32157457e8a2917d632ec45d8d8b190f321c60c4cef8cee304a676ca7b182208f41308c09017e08a400d818701d2301c676800705260a443c9879f09c21a5438f8d3503be366c67c806908c611446748c0b025a14ac6ed4a7b982208f41308c09017e08a400d818701d20a4c148876b0f261e943cf84e10d2a30743628cef1a7e14ac53d84671b5233f46894a7b84c2302411e818701d208a4149879f0f261a5436287a5183a0a44270876b017e006c2ad8afd01f228a469a8a4117d610e45088dcf14f537d6295855c9a1f12046874cc98846132c6644d3f84c202fc00d8d3f01f137ce66f842f12f937c66d48d069bdf2bec6f6cbf9151d33be13080bf003633bc07c4deb847232526f4ca351495379e5e089469b7709046dd868c9bcb303418c8c0e9bc71fbc5ba8b79146a28b45478a731ba1378631585de9bbf1aa46a4c5df1a9133b65078a171422286452b8a7d19d9377650b80069bb7059c6eccd190aad316e1d68c5b074d375e60682ed072930f643c8c3c9b9f0ffc6e74dd5800e09046dccdb9142d35de6bb87f49ba713e428284089ba3070415c843b04112bce57984f49aff2f145a441c5838a082253dca7b159a09046bf84009b9f131c6d489b89b9b0dbc6e5c87110ca20926e4ca8f057106760ce87c70fe5371e59d8bf91639371638787111b8736dc6094dc1983236fe240847d18f9341e2958cfd1a0d36f660682ef0729364e6c982411b772d246dccbc514f936de43c8c1a9b6b34942af4db38fe6347e68f855e9b632dfc5814daf8cf6304a665c87f199536b662f8c0c9b572b342004ceb897e10045668ad11422286452b8a7d19d606826d3c7f7189a26f211ecda7047936a620f86ab0342295c5088acd168a100411c868c9b4f09840c380e9181208a46d2c5090521368e26389b89b4328bc5288d57826a059a6a0c1a100d632e652e8a9798a6001a11fca31152d08f660b818701d20984604822905260a446a08c11047a32e4270876b047d0a9610482a10ab508fe15287f716fa28c458185610aba07e4151823e854b07f40fd8561047e2c0c1528d5698c721bc6314d9f8a46071c15c419d8fee1fcc34f87c1033a36763468d9794ae2f6c5a24cb9847a305c60882611812061c074822905260a446a084e10ed602fc00d8cb91a6931ee47488e718f532e6603818719722c0c5188b7d0fee1fcc37982a51b2e366e10f8455044d32e665c85610aba1a2411c8411087606742008a571b332f6c5664d9780d208fa6cac8e911ce209265cc5610aba104425f8cb89b1b02b4606423f82ce29445178b0116f6157415387f2847b305c60882611812061c074822905260a4428a84e10ed608fc11e8d8d183508f660b8c1104c230240c380e904520a4c1488515183a08fc00d80bf09c21dac4a88d951a4a08f26a4c879182508f62b0855d08ce11cc25f8d490479365638281fd0ac22bf45148beb1b2a0ff420f823d137229f43a88a191692364a6cac1a114ae297c5088a2114f62ef411e84c71985)) (q (ReplayFast.packedGroup 6 0x1a7c0cf8a5714be28445108acd177a100461684110d3e067c52b8a11168a305c3b58c270fe5262e23f8c1b08ca301c60b841108c608f400d81871812066c52b8a11141e2b34200898b0f561eb43cc8c150d2a03b4003806d1b4a302c28e812d0f96059c7268cbd9bda292a4c5c41108ca006c0cd8a5714222b342008a5f14422ef423f8c170ed630744c587f7185b13945bb8b7d145228c45f58b030aba13046bd8cc293171044232801b0336295c5088acd080230742728c1714be28845de8b4514c6302423f8c1b180e1dac23181870d3e32f43d487970d2a1b14346898b19862fa451a8a8f185a36946054cbd8d3e1bcc20884650036066c52b8a11159a100460e84e5182e12cc5078c0908fe306c6038463047a061c60a80ed000e387c01f8c0b044e08846b281d7048a1d6c1448409001e1ebc01686b9086d09863b58c17182208f40748c0504c209ac65e848103e211f40fe8c1b181a396c7318c0a9ccb15746f782b09cc721a443a88251c9e0fa43fb817b16ea049451a8a8f1cbf1f2c1594e5b982e304472d83e90ed603a44348875104a1fdc5be8a311606397c6078e618a52157272fc14f06de0e441c7851109fe0d0c72ec4090a8e0f1a72dc25f0ed6305c72cc0e91ca1395e2008a2515ad394643d886910ea306441287f716f628bc5d78e511cab303c729c8d711f939461f4814f06de0e441c7842b0686145c2a283c69c9f0fa467183551c170dd41c74cbd84c2304465e8e0a9c9b0ad415b8049000e283c5098a11142a295c532819f0d0e0742725ca8f056d3926581823f0569391e46288fc9c8b1dac3fb4e1b8ed6386a721c4111c72317a720c7c7017a0ada71fc2ef007938f634f86f71c6d1ee63e587f28f6b1ee434887b49c7712cc2044e398d3e1bd471bcd9d033d38c61358e309c6b2dd4719cbf9167538c62ae8b0314622df43fb8e2f84d6157457d8a35151e08f400d869f033e387c52b8005017a284453186ce9c5b03f4715c007148238a65ed8a0e9c4f2a3c51a8e2596ea1fca70fc19f1c3e295a711cbf915f5387e5088a0f14c62b345a280070802147470e8a8f146a387a70ec51d1c3a30b43464e218daa074270fcafb0ab91b3e15882b70d9e074270ec7c703920ad2705cc0b180e09ac3b58463182e08f40c38e0b0de6386e3fb8df596fa28c45818df49c33149c6074e0b98160884703c1bd18871f342958c430fe538064978511139137ee28882fa997b301c60284631822061c0748cbd183611fc7008c0d0d221a4c05382270e6e0fa42f98ce89be31fdc6b5cce511f532f66038c0504c209ac3b5841108c6305c608818712a2369465e832d014e089c37986af0d2a1d543ad8d6b0a3210ec16b8489029e2b946078a110a3636aa65ecc07180a0984135876b0822118c60b8c110036061c60684651c0e382c6fd87550eb61e5460a80ef1be21cd460987f716f22df45168a3116422c0c2ae851905ae053c607851b08022b345698a11143a295c50d819f000e1aa403a8cbc9bf7061c2318c071b4a1dac208801b0d2a37ec34b86af0d721e9c05d819f0442089c4be8c1514ae075c03480a910aa28446098a0f159a2e0c00384010fee12cc5bc8409145a144459084370bbe177441d85870b7a2094446881c9c17381c6038c0504c2097c3b58c1701d2382c34887b91c2233a41eb83f1181e306470bc8d71c2b23f4709cce50fed38463fb8b7b145e383e5d786751832383646988fc99d333a404781849be3088411381d50136003c0a38df105ad382e0c38463180e30146d2826104be104400d86951bf61a5c05d819f14b628645218e0a9c0f061c2318c07180a36942088c1700361bcc34f8221044e067c0eb80a914ae304c50886f5168a1a3439e86950d72381a705c01b0f6a186c07e4e098fee2de45bd8a2d145e2c845d78dff999618ac47f4dfd86de303a6a7c87b10d221fc43a8c191826209445d888d0fee2de45bd8a2d145e2c845d78ccb0bba23d43548587108e0684696c81d14ae331e5ed8b8284c330441308cc7182e07c40fe823d0ed6337e3e6852b0fe2310e62182b4998f104400d819b14b628645218a5714222b346028c09180e305c6088261053a08f40c380e91a5a1f342958cc70f321d6c60e829109c234d421c8401130a03e405e80c1056e13245488bed15dd331e6048c0708c6061c6638dfd08061abc66f845f0441331e208801b0336296c50c8a4314ae28445668c05180e118c0c38cb50e4608841138cc703ba1bbc04d84011a9e25f2696cc1718221dac2318c1b08fe11a466a8c0d0802029c28e82270d5e1b9434a8799183a13943e58d2c9bfb1a5439181df0441353e00784b30176102407d892f0c36350a66cc08f19b1341e69a8c08996b37fc697463b9b4a301a130cc051812302c3b58463182e30440c380e904c20a44122875b1c02306c6fd8c0708fa07f46068ce30c76341c3d5869503ca252c3fb8b75146a2b0465a8125029e0b0c60784610a52239417e83ae996b03a465a4d07980a3024122818708c61d6c7008c1b1bf6301c23e8c0d19c607f43b58c1701d23074683869503ca252c65a8125029e0b0c60784610a521f2447282fd0fe234ce5ba8a3515820eba683c47d181a119c604876b082208f400d86970f52068460a8a5714b621ec5088a1918322b3452188bb0802147c4c284e51a0e) (ReplayFast.packedGroup 6 0x26f44dd87f30fee1aac36387491c6d308e60e8c05182239d46114e799c3a100273acc1904d609b400d8cf50aba14ac6058d7b182610ec1368c070822006c0748e75182a03bc73c4e758cea33a41f28e749cf3301c28c83f119d2240c73c8c0f0a3610045668ad31422287452b8a1b033e001c34f86a90b761fdc2ea8e8396f23a065e98b209cf3053c0bd83cd06da336267acc070822118c0c38afd160628a45188beb16fa1fcc3fb86c70d3e067c52b8a5f142228845a28bbd0d1a1d2467a8cc29847304460e819d980e301420884630036061c0748c090336295c52d82930536284450c84e1159a2d145218e41181616f42ae801b15f62c0c51a8a31151e2df4611819c9c83133c122824919b2089c10e81d503b2075c007869508121ac4215803c9af721f443c8c0d08fe306a611c23d00361dec3bf876f01f6390434645bd887614742004261982e304400d876b04c216f4240847d03fa07e460d8c0d1b821fdc5bc8b7b145a28bc5908a51175e059c05e8c231af639e273fc3d3079e0f3418c836b081139e660b81f91b8207f43b587f716f628bc5d78b79145a2c8423e8c0d0902306c60487ad1bfe3052611cc17182209842de81f91b8207f43b587f716f628bc5288167017a2ebc5bc8a2d16422ddc5148b3308fa30342408c1b08ce104400d8c1d1cce2eec6118d7b81ea0634665c87f199623fc609882b1c3635962ce8d41800e38a45844c23817a006c0d08c1f01fd2eee5208a43142228645668bbb1af5307e35488bb11f61954317498b85e220922decc17182209843b5841108c6006c0c38c071316307c2de8c191846306c2348d4101ea03ac60a87a70f2a1a546b28e7f1cf2304a73fc0ad0e42089a73cc70d0fee2de45bd8a2d145e2c845288e1b1cef001c50d8a1d1c5f2b4c705c51f080135961358469180e104423181870aba2c0c5188b7d0fee1bcc3868e2f1826302c05681d9044535062348c070ed61044231823d0036061c0748c0903361eac3d6879914ae305434a8a1101da35045078acd16ea2de45bd8007080228d45168a2f007e2a3c5908baf0a3e382c60980ad0e42088c6b281bd181604b41584e0b8e1a01bc6f0cde111fd308e00d80e9184603d41358c150f4e1e5434a8c070e461dac2088463030e21a443f88751826209473b855d0a56302c0ec8223012a02841aa83571c16003a73bcb0314622df4725c7f70fe61efc71c4c23980e1dac2088463047a006c0c38c0903361eac3d6879914ae305434a8a1101da36946a08a0f18162dd400387cb0a5604b451a8e4a8b7b1dac208887b183616f41358c229a9f01bc616c13102cd308e0748e768b7b306c3b5801b1812066c3d68a57182a28440768a0f170616f40034c1f982e1dac00d8d4f04d630b473c8469182e30743b584111cfe1fdc5bb8b7916f62df45148a2d145e28c45f58bd1175e2c0c47e88ff196222dc6118401159a2b4c5088a1d14ae2e240cf8c1f0d56256a611cc1d0ed613044dc86ab033e295c5088b83184539fe60b8c0708c6061c379870d182602b41134e7981d239e273ec7c913dd39ee2ef85dd0d5216ec65c4e79983239de43e8c130e1a1fdc5be8a311606157428c8e6f1ceb14a46074e6f90ca21c441283eb11ce0dbc1e48343071d30b660b8c1d065a1dac2088bb9087632c457e8b03145228c45f58b7d0fee1fcc34f819f14ae29845088a25177e1b1c5a28cc30e921a325dcc41109122b945738a11142a2b3452c8bb90802067c616869f0fed366624484011b322b926a7cc17183a0cb43b5841108c6006c604819b14ae28445668d4f0c361ea43cb86951a822dd45be8a3514622a3c5818e6f08d21004272851f0ab939be208801b0336296c50c8a4314b228545738c0708c608f40c38c1b0912369421f843b18160ac409380fe9a83301c0c387f7033a1bcc6a08c0a9c3701bc2ee804d02cd353e208801b0336295c5088acd141e302460b8c1d180e1dac231818701d230540768007007e39bc60c8d4f1836386c2348c0b080214740ce84e51a55353e60b8c15183a1dac45d803f1812301c2088463030e21fc47f8c13175e01bc5178d4f16f61bcc0ce8d65181539be208801b0336295c5088a0f182a03b40038c1717061dac43d85bd1835386e6a18d650d5e1ebc39b875b015a0a4466b821c9acb089c11080a103ae003c69a8245052116f6438886510fa2094609888d0e1a01bc3fb8b79145a2c842ee85df0b7a161c40e498b84c2305c608823d003603a4606898b01ea09ac0758d65181a11fc60d8c07182a1e9c3ca86950e461dac2088463030e39bc70d8c0b03b2088c03487f716f22dec5168a2f164229440b38e75033e1aa42ef8c1310e617d404b80a30be2191c30a800e9ceb295c739ca11141e04c40034e71805a0bea737cc0d08fe306c60387230d8a11942088463030e1a7c0cf8e1f14ae302c50881d9141e2d1411180070d1a01a47354e6d99fe2bea735c1310f7a39a60b38e5b9aea1fca6b2cc0d08ca11fc60b876b082230746b28e5b0fee2ddc5bd8b7d145228bc5188beb175e2c0c2ae8e67033e1aac4dc89db11f9399e52b8a5f142228845668bbd1af5396e60b847f18361dac2088c1910f2304c04387f716f22dec5168a2f16422944726c5df0bba059c354804d197332e40cf4d7b985a10026b2cc1d181a11fc232876b0822))) (q (q (ReplayFast.packedGroup 6 0x157428d8401159a2b545088a2114822d3407e8c27018602f4332487f982230140ce8e031b7e11f4606848110fe306a72ece5d18153a7e3fb87f50d4a1db43e38d9d034121fe1f4887e9b2f1a946138d97034121fe30d80e910fd3a7612884de9a53051c694487f830a21fc33f4e5f863239fc2a284089cbb1f2c0fe81f1082208f400d8e590fea02f45c08e2385662a665198a989c13388c1d74a23800e28945114e03980a30440ce847d181a338c05d81fd03e209842088c17047a006c6df8c191c123974602847d181a338c2408c1b03fa061c074867b028e3024136826b0fee2dec5be8a2f14622ebc5818e5f02f2380a731c0fd1482284450780071c8f16ec2ee4e038aba14647298c0f1c8e0f3c1e6831d06f2380a72fcc15180a03a4671855d0a32394c60783dd1c8e0f3407286489c13304460b8261180a06746df8c1908fa303467180bb03fa07c4208823d0036382472ecc0b1cb31f2c3fa8b75146a2a3c15a82b30b7a05045dc4e55942a2c4a704c47d181a338c2408c1b03f207f40c380e90cf630241368e089ca30d041768e5c9c33151c2044cdf880220745698bbb974e2e2207dccdf182e304460e819d08fa30340fe81f10902301411e80e901f62eec13687f716ea2df451a8a31151e2c0c7288c0b1c3205ec0928e5e9c330f7470c8cb09ca309b412f8c1b1cb230125ddcc1117763072711ce2315812eee24081fd08ce104400d8bbb0ef6068452d8a19148604025ddc01b0fee2eec08040fb99be30440ce847d181a120460d81fd03e2098420880fa9c3f16742ef4dff945e2c8a07dcc0519c602ec04e80ab182a305c11e80e910d221d441286151bfe302c07d826d1cc503ee60a801b01d203ec5218a1914b6068434b85b10c9537fe0c380e90cf630241368e5099bf337c60c8c17182230740ce847d181a07e40fe84811bfd384605e8555056137fe3bf87f716f628bc5d78b79145a2c846ff8c1a9bc3249c663c81d198e2eda66fcc111b7e0672629c48118f12ee60038c5315a525c61e68c0e8cf70914149419d84c230440ce867b180a305c6f08c0d1c22305c2318c07182a2ee460580a7082208f400d818701d2089c10e86f30dca25c460d846919be09b41358e8d180e061c23180a7044e087437284110b7a149c5668c0f14220f7452b8185033e19bc34b873699bf302c0c38c0919be0a4c14d85010d2a138412e86970176387a5dcc0a7030e03a45dc822718121bcc13687f716f628bc5d78e551d37029c6fdc3dd19e925c643488750e5a25c46fd88249c23301460b8de1181a061c2318c0711e6186c05380e907d2384266fc73d037a267c0cd8a5b14322dc466f86a50f19383e50f8b73171537862328c050822383c6058de11d36383c605847f1836301c231823d030e03a4113821d0de61c8c3968971037a1a544e387670526337c1368c089d37301c602801b00d202a466c8c1301763a5c0cd80fb1d33296c5e28a429bc3383c6058de108fe306c6038463047a061c0748227043a1bcc391872d12e206f434a89c70ece0a4c66f878118113a5e11e801b04da09ac7428e1f16f21a7c3548e4b945a2c842ef4de1980e336405d8e0f18161194208823d0036061c0748de10f021a946048e1f09c20a6a6f0cc0719b2026c23f8c1b065a1044231818701d23784391822103be1bbc4be892f1256102417d84ff06e20e4a707c0e9030e118c6038bb9181209ac136847f1836369400d8e97182a392c11386f30e5a25c43fb8695138e2dec3b18a2f1c1e1922725c18708c611fc60d8c071b4a0cb4479841100d2023c0548cd9182602ec0a38e9902f2392c5bc8b7b16fa28b45178a3116422ebc5818e7b11fa157437988c511ae14641108c0f079e075c42c83289d331924326861310721a54442872d125a21544be4e9781d2061c2318c07177230241368da508223784113821d12e2075c4e885111d2b13fc2044de18c36301c00d818700d2026c0548c131d223a4c34a873d1c721fdc5bc8b7b145a28bc5908baf1bc13a4e396892d0d853a4641c85ae8cf70674130867b18213a366958e849c6338cc57d467b9832301460b867b18163a2c7468c0d183209b420880e910f6306c2348e310a32149c747ce6f181d3a36232826d082214ac7184e8b830e03a46048e898a2a0a6a743ca95167f2ec459f4e3f8d52175a33dcc07030e03a433d4c2383ae253a33dc3f119d219ec2318c23044e08740bd81d503b2051c0078e8718361cdc23f86b11c7e3032743ccd30e5a25c46fdc6951326271a611c3f10136029c66c8c0d08fe306c669886d06ea0e3c6fd839097730a4c720829a833b098460b8c11183a308c60b819d17723012742c7f30fee1b1c3e08e758d3e38da708c227030a17cc33f4cf5829e05ea5dcc01b04da09ac0748c07182e33d42ae852b181610ec479841108c6061c73a88bb116222dc60a8e850cde38446068bb9014e0fa44a88cd5044e05ec0ea81d9028e003c39b82ef0d6200f2708c66f19ea15742958c0b0876301c208832d1d0e284452b819f0d3e3842743cacd1706100440e851b1086303c442814f07ae20ec0bd8c2f19b13a16603843b0822118c0c38ce90c9219341eb83e91072303c606851b08fe100460d8acd15a636945088a1d14ae2e240cf881d0d2e210c34a8611104939d647f8bab175e28a45178beb16f6) (ReplayFast.packedGroup 6 0x102260fc53d048e0b525b8c5fb0bfe3252572c5410afd297e35d86b9044225f44308c2294b7088401581a7035a02cc00680570d9d1fae27d853d0af51b3e12d84090a820b42352c181030a051c67145bd8f4e1e5434a42618f9a14ac15b421d82f624340be41fd812e028c007419b9442297a07dcc11033611f46068481183607e40fe87eb182e03ec00d821d1832098413680eb031a1fdc5bc8b7b145a28bc5908a51175e332a130c47d181a120460d81f903fa104400d826102ce35dc5278a51145a28bc5908b7b0fee1a9439f81a114ae28445a2868d0da2177462f4261817a006c07f8e73148108766088dbf03371b3c3f58c17182203ec130841108c608f400d8187180e309c60c8ae51816066c0758227043a1bcc0de8e588337302c208823d0036061c0748c090336295c52d8a111432298c5668af516e216f460f8e4d000a02ec6cb8a8f146a2bec5ba8ba90aba3a1427086a5053238fc27a89b311fd307e05e8e4c95cb03ec6138c070d9e0984231801b030e03a466b8c0904da09ac0758c1f1822306460b841115ca11a46428b7516f62df451a8a2f14622cec5288b0302ce157428f840115a6287450d8007008e234c3e48666990b10443fb87f30f7a38f2572c4111cc610ec6428b7b145e29440b38e0b159a2b4c5088a1d15ca286c244806d000d398e6c4855d160628c45be87f70fe61a7c363819f14ae29645088a15141e2d7c003806f0e31307e07d80e9030e118c13086cf180e335c60480eb04d609b400d8c110822305c60f855d087604c473b4e5d983a24bc70ec51113a1321620887f70fe61a7c36387bd1c6d307e6038463030e2c0c5188b7d183d309e6088c1704c203ec3f586cf184e302c208801b026a3874136826b01d632147424e1d981604d4208823d0036061c074819b1c3a295c52d80050176284450c8a63159a2dc42de8d97151e28d457d8b751d0a1a9460585bd1812157427082991c7e1004234846518f938fe25984e504ba1cf43c64d9785620adc21f8e209af7021c0b34c2781d2061c2318c0719ae3024075826b04da104400d8c271af632165bd8b7d145e28c45288b0302ce157421d8e7700da01bc6424d7b980e118c0c38c1f983e1fda613c4110036057461387f716f228b45908d7b1c7d309e6038463030e307e379822695af2b5c3468a25169d1b3e6088c1704c203ec3f586cf03fa119c03484110036307c136826b01d606343fb8b7d14622c0c2ae851f08022b4c56a8a1d1442286c5a68c26983f305c0fe841100d2006c60f80bd02ce35dc5288a2f16f6365c3fb4c1f80d2006c07f8a411486284450c8a0f14b6001c0d086a5183e1fda6d2cad30801309e0038c27026235da367c069182a3044208801b180e369460586cf181a025405680a11826003c05d8e4d04da09ac746843b1d2d39362088e1c9c8732f415846cf80d2104411e801b08ca1b3c721800501d602f40cd81671aee295c52587c7142228d45318acd151e07442de82b09c8701a43678c150822006c0748e1d04da390a70ec01b01fe3a640cd46cf88ca104411e801b0d3e067c52b8a11141e298c5668b450b7a10043678007025a38e470e46cf800a02f43678e39997a059a6d2cc070036061c0748da5012a0284007867b181209b460380950142003c05d80ad182601a42088e390fee2de45168b211cf538e660380950142003c05d80ad182601a4208869f1c72067c52b8a11141e39ac0034da5980e01a4608841108c6006c0c380e9181a11fc60d887f181209b40758da51c871fdc5bc8b7b145a28bc5908a511c9a304c2fa85f10c99369634f819f14ae28445078007168a01a46d24e3f9cf6304a701ce81149d369661387f3183f2dec5178a5118591fae60b8c1101f60984208823d0036061c07480f501da30246d287eb0902119c23e81fd03f2306c606887b183e30623f5cc090822118c0c38c070336295c5088a0f159a001c66b8c0b0b7a04b43f5806d008630341588a8f146a2dd460584111d3e302c603841108c6061c3798223037a0ac45478a3516ea3a143b68e3d1c86306a66bc21d19ae0a6a6d2c0fb01ea302407682610822305c608823d0036061c07480691b4a3064701848108ce07f460fcc1f1d12307260fc77f0fee2ddc5bd8e67145228bc0d08b3314a22ebc60f81669c0701a4604841108c6061c603819b14ae28445078007007e1fac605887f0cf6306c007847f014230323f5c4110336295c5088acd0b7a04b40b38a4b14a228d45178a8f16f60adc74f87eb1d09369607d80f501da098460b8c11047a006c0748dbf1b49377e5dc84009b4b01a46048411030e301c0cd8a571422283c5668b45000e00fc6d28c0d015a0284609800f0cf6302c2de812d1bbe3a7c742876d1c71377e5ba8b79146a28b45478b21056e0ac43e387c100a21a3471c8e3e9b4b10440cd8a5714222d145668a63180e3024231818708fe119460d887f181604b40b38a4b149e28d45168a8f164239e434f8dde90ff3694149829b049234d434a81d70e5a08820cecc191af6304a07dce0301f630440ce8261182e36fc60c887f1cba305423e8c0d03f207f42338c050822006c0748e8b04da09ac0c687f716ea2de45be8a35145a28c459d8b2116060fa47508c0f029e05fc3378c131cc6030c05e88d30f921992751c92f05da144421b4ea191ae)) (q (ReplayFast.packedGroup 6 0x29cc1e583cf145a0dac28c8a4f15fe10242ad84390a8e13ac2728c0b080204d45698161143a03cc50d8efe9dd71a4436187ff1dc20a6c16c84e11a6a151c7754eff81da001a77ec5291ded3bee6298c109df3280c4fe8c110902306a77bc7130416345c2af4ec7816e12c46028069181a3acc76381a7036206cc60380b910de21e443182fb18362094241881514062424608838f1dcb0e541b784e11dd53b1e05b84b11d6624c436185f11d8d0f461e88c0e9d8f2ab449880b709623acc361802f001e016c02c8583180a1a5c3488069182602e4774829b0442203411484e11a6a1454284846308a212543dd8c1d1822306c77a8c0f07b20f3c1e388c5114e23a41ae8619104a3b744138c151d5b3ab477b8a3516762d945cd8ee515fe28b459085df0bb21bec3288ec69d5b08a434b8ead146a3bde57d8ee49d5b2cec5b286670b7216dc7564ef5826e14a447285591cda2bec4138a350b5e2cec76e8ef18bf21992759c69118761ca405c44b1822a3aca05bcaad12621a440928057001e00bc014802b0d861bcc3938c3b0e52306c6038ef105260a6c16182bd09c234d428785091822120405b809d029e12c4607852911ca156457d8aff146a28b45608bd1075e258c17e8ef3927e118205bc057001e00a405b8e6f02ad3bc65568057001e00ac34880291dc30a4c14d84fd04b92ab6348868f001604245568ee10cfa3acc1498d290d6a1f9c4064ee182122ab47748ee09ddf0ae415b81bf1ba936e66dc80069ddb244c4de4eeb9d92303a774c1a705253b86006800b1dc202c2556c10901c63b745564ee78be21b0a76ec6710c912ab608480db1d661a4476e8c3b15593b8643e80ae9dbb0034005893101621ca40d38edb9d221b0a759c67d07e20602556c245021224c4348868f0fce3acc3618aad10193ace006800b034e203433b867d01612ab6006800b0cee19f42d780b305e23b82498c6910d661b044988edd05260a6c69a84fd1db619dc33e8671182a2ab424a822110fe076c12e800b10f602ca556cc130a12304428a8c1d09c21b0435989110d2e01a460d8aad104e20fc7708e991d663b9457e8aff145228b45f58bd11cf225743468941169628745c4881d130222d44db4ee59d321582771c8d911be2072770c00b001a038405983eb071d3b6e49886c105361acc40a89fd1db5332e50e8cca9dbb1acc76e89fd102a19dc33e887b01713b7e65e82b6817302e400480b69dbb24c4360829b1db720dc5564ed983a63b5e3468a651dab2f7c5a34ead9d12199475688d91d09383e40e8e0f000d39b62ad8e6d1d813b2e3dd880c9d9304dc2948dda9cf31dcc4c189b8947b1f3c3ea868c942b187c73c493184be1a5c03480e9005204240908115001e3054602803f1262301c764835d07020e1c7658c1b1daa304c05c8713106e2194412888d06de22ac6078ed3139a24e4205813702c2292c5278a35145a28f45398b210bba177c2dc85b70b0e162440e8e8917062e145c48b8b1422285450e8a2114ae29945a58a1f03421a3400382030416034421f823703a53b4e5018c1109023b4a76ac0690cee0264606883710c6120c41288a706de243c6078a0318223b4e2948e8c9d9721ec43c80b89d9324c401481150d663b2c1428ec9086620fc1aa82fa9da31c4c2ef4ecf907e10cc4fe89f712713b2676480b90cee2054484838c9d9724c401481150d823b2c05c883710f22ab414a4ecd88660bea765c3551d930fac41b887b071a2ab62178515127128965128aac9d8f3ab475a8bbb0d193b1620081d31d872b3c5ef8a649d8327b44f7898113063afe4a189411d093af60b08a4b146a2cec33386650b723ae62db8e889d4f0dac1e34e8d9b6205a2498c0290212003c02b8059022a301407486c10d6601a404a8ea1126234d41428451092a0b447468c1a926310a42318c0d001e00fc4888931140627f46088c1b095a10e475349318d820a541148429181a003c01f86b31222203c3dd893107de0f640b48c11181e292c09b8a35151e3ae41238c0b1d77149c15b4eb988c6102421c84951d4e306a498c6c1052a10a44988409092a3ae2498c429080e135426c857d095a24c417d838c9d731a4441b893905f627341c68eb79156267275ac65f0b7220744c088b511413ace2db86fb12ca1774758cdff17a93abe3328de982c637a459d4ead93061dcc3a94eab88020da45688bc515713aa61ec8c189d4f05a45278a51145a28bc5578bd116020ce419d895d0abe158442685290a3e1054752c31708022a945ef8ace9d1b03a44a884290d721b0435986910d1e3a3440a89f7106e24e2750c221044e016474fc029001d3a66231847f0902303460382271d2f0254050800e9d1b302c33e8c050fce1f6c09a880f140627f46088c1b0a5605945258a51146a28bc5478b010572157c0de846309023a2e1108c069d1317ec2fe8e858d1a20745ddcbbb169539e62c1861d0d8624444de4e7792e620dc4434e7388c630247338c1d13a239ae27085609ccf13b42b04e639aae14ac6d8ca531b62157a72cc0e90729393645e82ea9c7f19f44094e3d909e1772705c2ff0a6a0eba6dfc7cf0bf61992630c4f70a061022531c92918c2298a6cbccd70a0e13ec2048c5115c9335e2c0857d0a7a3142665cb89103932162a0848f0afd317e5c3881c984f16dc3334c238932) (ReplayFast.packedGroup 6 0x205433e8c050f7619c460a80f510fa304c196869700d210e478e85190a8e303c09b88e502c23af47578a4b102e17ec51a8ac116760ebc33385bb0b6e0c5478fc68d1daa2a9278ec2cf06b20b3c05b88150cfa19c443e8f1f1e3a3c861f58ccd06aa0e5278fc2cf07d62b9460880b7102a19f4602867110fa01a42708f1d180e333443d8e6f1836303c2408ec89e3b0b3c34781d710f60d24432894d08c12b962458ae49e3715046304ccd805233340914f198b72177278bc8bd1e27161c31b4f0b89023a32666c00d01610b3e3488ccd059d39ce67f8ec09ac71a345a58ba7037e286c00342cf859e02e433e88150d221c9c40883f10d1e358c785802902d602d402d8e73110e20844878f130fcd3c563338dc70bb93c4e47885430afa0e1c1e34f11845e08ac64a4f0f8b0e3b4431b8f0d98da2c7a785c0b907e219f40c08057016a002c0168f071ce6221a75cc6651d72199a783c821121e0e3c1ca83c309ee0dea756c1190c99358e1678691017219f440a872707e2358c7398887104223c44874e7390a6243a6b1c2cf18221a4405c867d10221a3c6b187e69cd70fc44874d63816e30241678c07181a1a4405c867d102a1c9c60d84830d6620443dd83f10d2e053c0c08029020a02d402c805b121e23144298ead110e307441384ed0e2f39b428c8ea704b60b42167cc13181a02dc60487e90d2e01a40f68729102a203c33e86710f76301460a80f51216240c1678c1102d2293c5288a2d145e2abc5808f0b1ac61c5c6078e6b035a2d1411084291ce52d1616582cd079d1c5e0b48a4f145a2c845578a4b146a2cec560813711ca14a41d783010cce199475e85b70bf6161c783868d0bbe0cec5a2847f14222d7438b4e6b981a38641e483cf06de015c66980b3183600b4014847f1cd60e526b1cc0d00d20bf402d8859067202cc19484630056358a785c6910d1e1f9a167c6910d1e0b3c3f34f07949e28b45908a4d14522ccc2c3882d05c618cc2ec8a5b8bfe17ec2db8c549397272c60e42cf83661ca434883ef1dfa0b3c166853d0d9e126452d4efd8afa15fc2468c609df713842ae4ef589da3ba623f85609dcf16dc36685dc9dc3361c2af4eb38c9a3052756c9d1138e13fc451899c98f729445178aad960232c2507c3cf181d262e50780069263161c76847fd8016003405a45a5805e3a420d9c00b001a02ca05bc0b7096230140d989310b4a2ab4014800f00b60164348806913163ab413f82850d861ca47598c0707d63bec3fe8c0b04ba136426a83c70afa303c7838c108ffb0fac14280e9096230140348cd718223b8416c87fd1e023a342948c7b181d3b861f58cd7182203a403485191d193ab64c580b7096230140d989310b4a2ab4014800f00b203a40348ee105a21464756828b0a121b0c60887291d66301c77d8e8c9d5b2ab40d98029001e016405b82d10a3212c46028ead0b4a03a40348295034e301c05c83eb1df6335c7468c109dcb303c70cc5451c313b8605b84b1180a06cc7568c130b4a03a40348c0b026a3b840c381a7180e02e477d8161149e28b4539820b0e2631e2770c0b70962301409a898b036624c42d280e900d21b0c3948eb3180e3bec0b08a51145e2c0414a84e10a123b7663f8c1093173ab44c54edb8afa3042763c49509421022756c5a50d22333661d8677102916960d989310d2216941458ccd18763b9a666c0b7096230140d985a505160a142708a0318222ab4014800f00b203a4498806913161b0c39487ff180e0b4c77c8c0b0a5604d452ac55b1a3205824c5c1b3024200a474845a5955a06cc014800f024224c42d28729034e025c76d490d82c623a65198a548b4b2ab40d98029001e016c02c80b7126201a4603890d0d2230ec2588c051406304477c89fd183603a47318ed31d1a302c607851905a20f641e7827f11ce23a436185a51049243605b84b1180a301c4fe8c1b155a06cc014800f00b603a403480b91da6303c6e683eb0796239c474898b071906ce05b8aad0d2201a4763867718263ab450189fd100224346088c1b199a0a6c1c88297030e069c0d881b309b20974603800f08123be402c8efd05b234d62a38c0e999b3ab45018c111d8e24344008905101219dc05b84b1180a2ab403484e11a6a333460380b91df23b2460783191b9a0f2a666c691034e3b840eb8ccd05b13ab67638671182a19dc60980b70962301455689310d2e1a440348515183a3b746038729034e3ba4361880f1dc20a6c11482c10b0600bc3dd82c709c234d428482210b5e114c6088463092a209c60d8ef5181e0f641e783c7118a0d747564edd9d8e19dc05b84b103da02e41f58ee5182214242be8edd052e13546284f09963a175a28ac51513a13b9605b84b1180a3b1c33b81ed01723bec1f5806906aa3b941c74f078a4e36c46ab4efb87d6118c77d8edd8a121602763cec71dba3c167808f0386aa0fac4388865104a229c1c74f0187d6243a76ecaad1d8e3a5c60380a518263be476e40a5814a02640074edd816e12c46028a0318223b1c0348edd1dfe0fac772c87110ca3b944124eeb8796303a76ec691155a3b1c4808edd182a0fac05b893100d200b41a0800f007e01647754eff87d63bfa76ec3eb1dba18644568eff86aa0e3a775c9fd18361c4c2588c050b9a280c60889f7183a186c7488eeb030e06cc77e820b181e)))) (q (q (q (ReplayFast.packedGroup 6 0xdba326ca8f059e280c60889fd183602b4606847f016e30244fb8c1d09da01a46028f1d0ac230545808671145e29443268dd981d205a2326cc050d2201a43268649005e167c0d980b30c32016c76488a5115a303c1ec83ca951f0b3c5018c1113fa306c0568c0d08fe02dc60489f7183a13b40348125151e19c46ec8d711809376602b816b1d5a192401780df001d2a3e09282cf140630444fe8c1b015a303423f80b7181227dc60e84ed00d230547908dd91e3a301433e8a8e99d333a46054a8f9e52304c3c5812509da1a5c348868f00d23c9c60587e70fb614ac406855b0de61ca457d8aff180e28d45168d0f151e29cc15b82b9041608f40f74f298d221a3c61d809f101a34a43f341ef837e2bfc5168b2115fa28a4542827d04f23c440f74f2780d234a40a78ce9013e303c6038c130e262852792cb050bbe28cc5934f218052034c0b581229bb30fc41ec8c05181e03d40af85291bb13c7607a8eff8ac22c045178a5102d13b3e6c88168966323a40b4431d8eee08bc13c40ad859e02b46038ef9016e30244fb8c1d063a30543c58a03182213b44fe8c1b0d2e01a443e8c130e2628545988c0e9d2b26e44e9895e942b2394294855b15fe28b45908f19177622f445a8a151cd9397e67181051c9e372a5ddc55b15fa28a45f589bb137a244c73687d507992cc65988c0519c604141b68efe966302b443e80b7063a056c666835515830fac6e6838e92732cd45d88bf0879b26044c18e84815b02dc60482cf13ee307418e8c150f160fac5018c1109da27f460d80690e5202b474b80a70142304c05d8c0501ea1694607836d127224145608161024a04c409a83cb079a302c1a085191cbe0e3420581ad085e1b0c2c185af104e2cc43188b33166a28a45178afd163e2fc42ad84691a8e26e473c898519662a2413c4b318f1613b434b86550ca63b045988c0114322c965188b2495830db460a8c1301761ca460489f7183a1e2c1f58a03182213b44fe8c1b0d1e29345278a51145228b45178a8516662fac5908b0104f209f40c38bbb071e0e3456080d30806102c211842f079a34bc3618519053a160c2ad863108d217ec65989851372351e4ac85de996710046a3824297773b3c17885af0d852b061b6838f071a034c28b84cb079924e674b8069059e280c60880b7181227dc60e84ed014e301418e8c15015a03d42d28c0f06da0284394878b07d627f45608e91177605845268a29150a09f40c386c31d9e0e34438842f12712eee0538c050e52049409a83cb079a302c1a28e19035a203416682209583240416745a58a5204dc6c88160863b19c418e8c071d2e04342d2431d8ce20fac16789fd183601a418e83491b9616940748029021a04640078c0500ae3b4c607836f86de0f2a2d2cdcb0c9222b477f431d859e3be40f6867107d602dc60489f7183a280c60884ed0d220c743268649005e167c4528619184200340c080b0863b1a44034810d023230147648c0f1b2a239c2d486190c850b3e34882cf063a1ac42d286710c9a190c780810d114a1862556cae51e39169660a831d0e521bcc05b8c09059e21f460985a519c63014666869701ea0fac03483551b960e3c4468dcd181e04dc4728161149e28b45908f190bbe161c75e8a15903a2eec51e45a5863a1ca4167887d00160034058867d020a3c1218ec6910d1e203c18e87e68a8f0e341ca83751d2e333218ec0b718120b3c1f588150cfa301440787bb0ce2305443e8c1300d2151c78e8c11155a0c747908e970176169450a8c1d1582273420489951b95285e29489ec942b03d40b08a4d14522fac5428a4b146a2cec34b878b09da09f40c38a170b0628543618661122216ec2db8f24942f05845278a2d164229345148b330c6218dc45e8ebd0c9e17622d2c125026e303c1b6838d06820f1a18ecaad07d63c74608829d0f7630546048c0501ea304c34b868f00d213842d282cb00b207a474b80a10426083405d8e95181e0db41e383cd063a23144738d95129e32cc4138c1b1d7a04c47938409158210bc60e86c30f16160c5988a19163a2c7c51a8a2917ee2a1450b4b318d2e2cc459a8a35145e2fdc5448a179d82147c50b4f2789c212cc27f8c1d0f16285c5418a8515122a2c51a8a29145e28c459d8b1f166a2fcc50c8583142a1b0c32f85b712223c9673c8c94943318c432885d8942f1e2c34b827d04f23ad451a8b1d1e4a090c53e8a19142e2d24003868d0b1216dc37d85d69e4b2fa459885fb1cf218c448885830d853ad659d8b9b17ee3c947608525080206540038a17143e28645108a7d15722e2c75a4f2595a22b4c50c8a1d14fa2ae45c48eb584860d8c2fd8eb49d2b305407a8c130d2e04dc472852902c23af45288827145e16bc58086c3196210bc70ece95183916961f58f1d182230546048c0501ea01a42d28c0f026e14a40b08a511c3a28bc2048b0109fe32c460e45a587d61694204836b099e0b4402b8151001e3c8e0168029071d2ab61f58f1d18220b345564f1d98c2335a556cc151812301407a8069155a303c70c85a51e4212740d682208b4b10b421785a50d8538765608c1d181213b460a878b180a03d45268a51145228bc5428b0104fa156c0c384630442314c6034ac1926a3872556c5530a320e5c09b854902c2135c2658a51139a28bc5568c1c8a8f203c05b8c09059e) (ReplayFast.packedGroup 6 0x7be03480ad013e201c1f581ef155a304433e8c050f3e30243478ca7183a13b46038c530f363b246078677199a0a9470c8e6e854b0bb456041ef815a1e7c04f86770cfa1e6c6668c071812301460a80f518261a3c6538c1d0ed601a4605813502c229345278a51145228b45178a8514e62c040f78c1109da314c13c82a518f10b367538c0e854b1c4c15241ef815a1e7c604809f0cfa301440383eb00d21e6c60a80f5026a05845268a2917d6292c51a8bf70d1e329c60e876b0d2e1f6c0f785810afe21ec2708c610a3214fc60d8c0f11ca0b3c76041ef86a2314427b857d09a60e2a0b5c5811e3615fa053ca3314f1027e04f80a706b21ff40f783d9121e214c462835903de28540538c07059a30141ec809f18261a3c0568ca7183a1abc3cf876b00d22b34014816b016a204c01f805900b61eec2558c1b110e1c4c38b8821104e20ec60885630afa0e3426983c106f5158e074846318121a5c34884e108460e1c63084f70ac610e436783c71816303c29c8ec117ee28d46e444ab99a621b44538a11071a108c71f84ab0a2d38fe2478c60959b214c1ac8a1507b22b3460d8cd310da229c1c8838f084639c2566c35903de0b3460283d9013e254438b8887182220ec783818086b30d6450ac0ad159a21ec60d83d9059a30140538c07013e304c3cf8c090f3630543478ca7183a1a5c67181050ed601a43898e3f1e02280c77c8c11030213b40a48a149c7f338c0828f02942b28546074acd87b202b434786af0d2207bc56685810afe204c63085410fcd37265378a83041609e40c581891a1f08b41158dde9713070c6b14acd982207bc1ec80ad0d5e1e7c35c868f194e1c5c60d897d19a621b4430894f0806101c4878517114e0e441c6802905f51c5e34780ad194e307460680a7180e11f43cf8c0909da07bc1668c0507b2027c609879b182a1abc3b586970d2201a43898acd1712302c71f87bb030200a408280b5142a016402d8c0f1cd6365446288270e2d2e26295855b15fa2bfc5148a2d17d629cc5e882cf0796258c4a083cd137622d4487881d118a2e247368a1d0fa62bb65a5868c83df029c60382cd180a0f6404f8c13015a1e7c604879b182a1a3c6538c1d0ed61a5c0348a0313fa1fec77c8c11183613b43898acd030203a401480b500b228546078cb70ab62bf457f8a29145a2a145398b2104f208241148ee703de0b4a566cc0718261c4c60484ed182a01a409280571e4202d40168f27181614ac687855b15f62bf457f8a35145228b45768beb14e62f4416782090416258c0e0818b12822b341e688b5071e20741ae8b89143a2b4c200822d09912b362958d0f0ab62bf45148beb059e2a3e1e689ba814f0b3460283d9015a1e7c604868f194e307435d86af014e3364606810511ce0604605812501ba2a3c50189fd1822306c56684ed0a563ba411087db1b912a3e348868f151d372657d81bd146a3722566c3910846145c20384ac9423109417d42d385a6302a326c2d518150b363268069015a1e6c60a809f0f3e302407a816914a228bc580815b07b21a3c6538c1d0d761abc5088c0b015e304450182cd017233347824a1180d205a45288a2f160229345148a850ed621e460884ed1cce32c413c85a50a3208a460788791822204c16b89fd02a23a6460d48799406204a326c0ad013e056c1ec86bb0d5e1fec3268c110d221a3c16687e7155a02e2326c0ad0ff61e6c60a809f0f3e30243478ca7183a01a460980f502d229345148a850ed613b413c827d0f7629445178b0102b61a4434787e71cce32c42d28463082210ec28f8401159a2b4c5088a1d14ae2e243268c0718a602e2326c29d09da29345148beb149628d4357876b0d2e1a3c0f68a5f033e306c0008003059e3b8c75a43d9815a1e7c604879b182a1a3c6538c1d00d20fbc1f883d91822301460784ed01ea1692057c52b1961027e056879f18121e6c60a868f194e3074034809f180a03d40578009001a016c02b8099012e048c6068c0710f221bc4318c1b104a120c74883ef0c9a3042748c48306de303c0b48ed3149e243c51688a7155e36de1c78bbb85ba0cea43eca2904522a1413c40af815a1e6c60a879f1812027c60280f50d1e329c60e86bb0d5e2eec43c8c1b1b6e30441f7890f10a621f44378825059a229c79180ae859b1a4434788130fce3bf429e82cd0a82102424c82209b6f01a4276816914a228bc580856108fe12046c64bbb813e3014056879b182a1e7c604868f194e30745018c11177627f460d8a0318223be423f8d8d9b1a301a5ddc0690c9b13b478e409f815a024c04f80a9001e301c5dd8a031df219325ddc3f1020a239c34786910d5e2a3e3f388128c9b30443cf8c090d1e329c60e84ed0f36305434b8db707e204144738c0b0ed619343ed852b1cda205c45e8bba91cf051c0c0464d820a0fc44728c0f02920602056ca8f0c9a19f41f880ad03010f2e0e186ff04110b3e45e8eec816f160c2ef40ad8c9a0fc454782cf140630444fe8c1b015a303423f80b700d200a408c8105182a003c66c805900b6024c6038c131d221a5c5018c1113fa306c4fb8c1d181213b43c58713142a303c01f80e912021c4c6048691079e0f2c28c84d30ab6096c57e8aff145228b45428a7316422f4413e82790412177c4b281871dce3c444888c0b0d861ffc169436f91ce)) (q (ReplayFast.packedGroup 6 0xb5c60542db85b6302a16cc2d9181505f60be8c048307060c60245b38c3616ca0ddc25f037506e60f681b8836f097c0f681b68b6317342d8471d982e1c7460d41e383c6302a0f2c1e51815076660581d9180d142660885091811143e2878c089ab33564604450b983a142c608411b8236302208ac1151811046660a811918090fa660683e918090f4e60783d318190fbe60883ef18310fb660883ed18090f5660883d5181d047e08f8c148223044460243d7980a0f5c60746178c36185a3f3c29d0fcd05661cb829d02b10fe61cb832d02b623cc2a983f883030604602417f82fe30120c2c185180932be60d8c0b195e304208ecc15023a3022086c10d1829041e60a81071809044e60a8113180919be6098c050cde3052339cc15182e19cc602466d9832304c3368c148ce3305460c8671182d19d660c8c050cea3052393cc1b0e4e305a31cc63918291eb63d68c088c83190460a479d982e1e7460e47ab983a1eac60447a5981230743d28c16994f30746538c169007200c60b4795982a1e5460e478f982a1e3c60b47a9982a1ea460447a7982a1e9c60e479b982a1e6c60b47fb8ff6305a403c807182d18fe31f8c148f43305460b87a118391ec612f861b0fd21ec23d9c7e9133e097c3d94799983a1e646044797982a1e5c60447a3982a30243d18c168f5f267c3f4861b0f5d1ed64cf825f0fd2186c3da49c3938630723fcc7f9182d15f63f4829d0af91f863f487e085970b2c60547df98161f7c60b47dd98161f7460b4815902a305a406c80d182d202e4058c169027204c60b4c2f981e30bc60247b7933e097c30d87b69417267c3f4855311e6282a503c99f12a2154c4798a069413267c2a987e912a22822656cc0b183630746568c1687c7303c60883e318310f6e1ed8c1087c3304460283e1181d28066088c1b1402305a1facc1118320fd460643f7983230141fb8c1085a30b6416887610fc1045608a8c049e0715842ae846508e2146c2004efd8e2212043fb8ef992c63bb65bc8ee397a62f423d6cc1d0f5a3052359c75f0d661a5216ac2d5044a0b6406d81fc9dbb05a40b28083026e0f6e60683db181d3b56394871f0d293b4e043808318261cc63988c069d6b02140b44ea78e5e1ccc6098085180d3a7e09a81649bd337a433343cf878e0f3c4538e909d33126c24784089d23214c4754e7b928625042e1868d1daa2c4a1a7c391069e0e4a18cc1d7063212442304e73893a06941134e71922a244c75f4e6f93ee329c4084e6b922a06343858e18950b09dc1008a8517da29c270cc20b1a2625926e4c4e10729351e1c785730725333618183011c1d32d647b8a29176a382c519ca33159531e63208113020e003c04985c70bed31760c6827c8fc721dc3f14c538a5630d609a8c238fb60ae25f5c15f04fa020c5c5c187043f087c6034b4b91fa2c7e0b28ad79766294e5bf8a52959b09e413b80f101d6062c6ef4ac1946a25744ad847b0e162872514c8f7175628a45f58a5f937626f451ec985130628d648a8917143928c60698e9e945f1e6c62e48839042208c4414a2d8cd62044409878f187528860f4806305a1287e0c281131a52060a50ecad70801286e38887f483d30b4416b86eb03d1286609985391b9d28563bf87f2921f0dac29d83c890f70c642018e7f0792015c435c0dd001d1f96034808506b6304c17887e390d6209238bc0830cef1c446bb457d8fc61a4c3f2456388fe157a255c47f1d190f6672d81688443123461141ef8a32149c05cc2d1181502b61c884d90521027e05686af0d76027c33b867d03de06cc05c83d9095600b40078059044220ec50844ab815a1e6c3cf809f0cfa19dc0f781b30ac602e44038c090d1e329c60e84ab09c213b41c58c110b02123424c857d0d9f134c20445638052048a255c09f0cee19f40f780b903663034056879b182a1e7c6048c05100e1aec357868f194e01a42b18ea109560e3c1ca8c11099a3c7428b847f0806306c52f8d2e8ac7118c78e8c11091a126463084090afa151e269838c89571abc35d82210d221a3c2bf816b08b232d20f7c355015a027c43d8c1b03de0fac3cf867d0cee1e6c2a38dca86b30bb421b41ef89c207bc056879f1812027c33e8c05100e0fac3cd8c1501ea01a41ac8c0f0956140c36744ab8d1e329c602879f181213843cd8c1501ea04dc0b08a51145e2c042558563155a1b3e2d28c108957118c2518c3486b313840f780ad0f3e302404f867d180a201c1f5879b182a03d43fc868f194e1aec357876b0d2e01a41ac8c0b026a05845288a2f160212ac2b1846309463b722b1c6bb0d5e1a443478221196a1164203857f0a2d12ae201849d1a5d0d6674b836d09c202ec0f68c090cfa30141f586771826305460e8069155a054460882a50a2e102c1ac8349078d0d661ac829d01ea14642ad846909562a0c5428a89151628d45148a2f14622fdc5268b1f166a2fcc0b082cf026228642c480071436287c50e8a2116962e2c51e8ee31d8112ae07a827d04f212ac0b08a4d149e28a45168beb1642158c6a389590b1239ea255c131197216242558a29163e351c2b18bf1145e2cd450c45639cf226e44c28cb289572ccc5f582cf143218c458e86530caa39ca1acc0f515fa2bfc5808a29145a28bc5428b331642294413e8161026228642c48cb8854b0544128854505ad) (ReplayFast.packedGroup 6 0xbb460642ef85de3032179c2f31819125e60684971821122e608848b181931466068c511821310660d8c41181933166038cc51809129660d8c0d094a3042438cc1910e2303263ecc7d1831320e6098c831831219660688651831191e3238c148c97192c60a41db83b6301a2e3c5c7182507760ee8c068127304c0498c04812f304c04b8c06812b301c04a8c0c811f301c0478c048497092c604425184a2302a129c25318150916604824518150b161628c0a8293303c0a48c04829b303c0a68c04828f30140a38c0a82a3303c0a88c0a82a7303c0a98c0a829730140a58c0a829f302c607814f18091e7e60b879f181124b660d892d18391cae609872b180d1cb660d872d180d1ca66038729182d05ce0b98c0486af0d5c606416f82de30121eecc0f181a0f7460243f1980a0fc460c43e798220f9c6064cef9d52303a485c90b18310f7e6078c1907be30321f2cc0f18320f9460243f3982230141f98c0c87d730641f58c0c8aeb15d460845738ae630423c9cc170f26302261fcc3f182909361268c08992f325c60446498c923052321c643182919163228c149863305c60d8c1318623072407c80f182d32ae60b8cab183520464088c168437086c603473198261cc460b42118422301a2f6c5ed182517ce2f98c128bc7178c6094721980e1c846094723980e1c8c60d471f982e1c7c603471b982e1c6c6094c3b982630ec60b45ef8bde304a399cc1b182e1ccc6034725982e1c94609472f9826305c3978c1a8e731fa40f685cd0e711cde3f485cd12a21cda4b6c96d183525a64b48c1a824330240908c14822f302460a8117180905b60b68c0485170a2c6044285850a3022084c109181104160828c04851b0a346044287850e30220bbc177180909fe13f8c08821f30240878c04820730240818c04821730540858c088f2330743c88c168bcb179460945e98bd2304a2fac5f51825179e2f38c128cd7305460b866b182519e660b8c130cf23012648cc1719de306233ecc19182e19f46024c2b983236bc60247ff8ffe305a4b5c96b183525de4bb8c1a8acf159c60848019002305a404c809182d241e4838c18920b241460c49bf937e30724e0c9c1183920164028c168ae315c4608497992f2306a480c901183127ce60d8c1d13e6305a4ffcc1b183227fc60849fd9832306c4fe8c1693e3306460d89f1183927d660d8c1d13ea30424b7c96f183527e660c8c1d13f230424fbcc19182e27dc60e49fb982230744fd8c169407304460b8a03183124264848c18929b2544615493792a22532440c99f12a224da39dc9510b9a07b439d425f8b9a254447988808247097c30d815b024523be6078c91180923ae47988ea910b1734479832d110917262e685c8872f0e5c47988ee927b267c49e45af8c3617342d7493b92a224ea1e4c3c9181d0a6e14d8c0890e7306c4398c129333267c4cc48f1872e23c2476c39711e623b212dc25f04b5145e4cf825f0aa6145a12cc25f053a096212bc29d04be095a14cc29918110a5614a8c0885230a4460442938526302214bc29718110f0e1e18c0e87830f0460743b38766303a1dac3b5181d0db61b68c0e86ef0ddc607437986f2303a1bdc39706f5273e4e78c1c9393272460e49c7938e30721e2c3c5181d0d1e1a38c0c87770eec60743bd877a303a1dcc3b9181d0d261a48c0c867f0cfc6064341868230321a2c34518190c6e607831b18190ca61968328867b0cf460643b7876e303a192c325181d0cae1cb832a86470c8c607431f863e3032190c321181d0c9e1cb832d064d15461cb829d0aa107ae14e81ea895f254419681ed095d12b64a8832d0aa612b227fc4ff183913de27b8c1086d70dac60744fb983a13ec6084997932e3072127c24f1811095612a8c0a858f0b1c60545698ad230422b2c5651821152e2a9829d0a950efe1df8c0e8a77303c29d8c108a7f304429f8c0e8a9b0e5c14e85530a990b261648c0a85870b0c605456d8ada30422b5c56b1821153e1cb829d0aa6153a2a4c3970aa6152269acd35181515166058545181d150e6088c0b0a86303a2a0cc110a82302a29ecc110a7a302a2d0cc150b42304a2d4c5a91829167e60a859f182516ae2d58c148b5b173430d85ac8c7b18f460a45a78b4e304a2d1cc150b46304a2f0c5e1182517ae2f58c12940b267c4a887e911e62812506c95111e61fa42a98a0c92fb25f460d4227844e301a111c223180d08961128c068aef15dc608457f8afe30424e8c9d1183927364e68c1c9937306c64d8c1c8b031604608457b8af630422bcc579182102d60f685cd065a02d2341c8f30b9a186c0ad86828cff1fa430d88f30b9a19fa444c5cd12a223cc19688888d0b1fa40ad88f30b9a1a12445c32d12a21734479888a8d031fa40ad861b0b9a1a0204ccc1301323032055cc13180a02ac606417582ea30120b8c17118090d461a88c0c8147304c0518c06843308646034215842a301a054cc13180a02a46034ce799ce301204dcc050136301a050cc0d0142301a1a6c34d181936366c68c12813b303404e8c04812330140488c0c82f305e460240b182b607b42e680b085f70cb417d488792a2173419688868c2b185460a4ca99952303a309c613182918463088c148167056c2e6832d0165079e0f6829d03cd05560ad829d02a9055e1cb815b02ad05ee0bd8c0485af))) (q (q (ReplayFast.packedGroup 6 0x1014148829b0eb6036c3d5825d1a520bcc01e88710b59347e68f87f494f328cc1d74a738cfa100c0348cd9198a05d40b88dc31e0a328463e848114f214642af8aff16062f4c5bf8a7316fa082c3fb81870ed60a6a53cc48114f22c1c5c08a1b0f761f2c12282d694f32c1453c855f0416061c148852b04893c160ba8f0509c2375a782c67d0cea1e046628dc318fa12046c24f01822223ba772c36d020a0e2a76ec5b50ba93b566fe87e29da73194766c86f1b293b2e6fe8c149d8f1dac3c089f713a12e1e40e8ba3178a2e1a761c94113dd38a649480071c522eda649c5b70cbd225e5bb8b7b17da2ec45998baf112d306e31b85851835225e45988f5112e18d259acbb116692f465e88bd317f92b4e5698c929d5b201c0c14ea994420b64753c76104b53a8e6e6838c9d4335d40b04e9d880610141e48eeb0a96053a74cc94113cd3a46074817a9cef27244e88759133939ce05d800e9cdf147c292852b1d892b3e5ef8acf0801351e0e88ec308013126624827c98f323bc0bd4c1b8c6e18d42c38e88981734fc6158c7d0cfa1c343e48911086a24d46098cc518161cdc1134c0b982633146054c138902286c77689649817089c3728c9c980f13844e4488b886a1b040dc48899116207c44447e99db6160429d8c5085a31fa41688c0a85ab304c60382d51815304676e8c10982f301c76a8c16981f3b4c60b48f398363a9c60b43cf91e60f3c6074c1d98363a646084c0d91e63a421a7c34f18190c666038c0d181e0c646054c099812301c7398c0c9833306460b8e6f1839318e6a38c10982b30646318c12980b301460a8c7918251f8e60987e318190cb61968ecc94230cb45084e3f982238fc60d45cd865a173473b409f9832027c60b4d95983236546074e9b980e3b1c60d4c859836302c6428c1090f330646088879182d029660980a51819365e6088c0d183a365c6054e979d96305a60fcc091822307c60544b1982e302460284b11831372e60c8dcb181907b67508c06815b02b460441e983da07a46054a2183da28846054e939dca302a1acc35918193a3e74e8c0a921f303c4878c1090f7303443d8c0e98c331846084e5f980a303472f8c188a2b307428a8c088fcb1f946064aad9822302c5568c0c9c8330547568c0499af30647808c0c86df30641b78c0e968b302c5a28c0e854b303c1528c0a91cf302c4738c0482d730440b58c0a95cb30446058ae5181928be6088c0b19ae30320fecc1303fa301a3f5cc11183a1fac6054a1f9816305450f8c048443301c1108c1092a3301c74b8c0c910730545178c168ffb23cc4a8832d110506ce19685cd03da1ff20adc32d0b9a056c0d94a2d982a305c5168c129a1b301c6058c051c8230224cfcc1b133e343460b4a7b9836305c608899f14f539fe60d8c071d26307272ecc0f1cfe3032728cc0d18363a8c60e4e4f9cba306a669cc1919a6306a671cc191d1e303266ccc0519c6303243fcc0519b2301a352cc09180e302c43f8c1a8cf7302c33d8c088aa7301460686a5181503ee3f4855301f538066068e4f180933a66038ce9180937ee6038c0f181a301474d8c0a9be730346078c051bf6302a67acc05181e33d4605463b983618ec6054dd39836380460e4d2f981a303c7288c0a8b7b30542de8c1c843b306410e8c049a5330146948c0a853b301c14e8d2e9a9330646a48c1a987b304c61e8c1899bb302c6038cdd1821373660c8c0f1b9a30326e2cc091ba630426cdcd9b180d341660d899f1a0934066038c111a02305a6e1cdc5183133ee4cf8c1b19f6305a6aec99f1ab9350e4cf8df3183533e66038cf9182d32de6078cb71809186e3f4861b133e350a66acc0719aa3012652cc1b194a3072625cc4b1831264e4c98c1c932b265460e428185023022147c28f18110a0e1418c08835f06bc60441b1836230224a4c9491835091e60482471815092660482491815259e4b38c1a926724cc60e492b983624ac60e42bd857a302a160c2c118150afe15f8c0a878f0f1c607494b9296306a0f0c1e11815144e6048513183924be60d892f183924d649a8c1c8a0b30442828c089337267c4cd425d853a09720d5c1ab180d068e60381a31811069e60381a71811069660481a5180d06b60d68c06835306a460341df83be301a0eacc0703aa302a106c20d180d075e60381d7181512466068491180d17162e28c1292eb25d460d448d9822123460344a3980e30442518c0c8927306c2498c0c892b306c24a8c06893f306c24f8c0c8933301c24c8c10893b301c24e8c0c8943306c2508c068953306c60684a9180d084e1098c068937306c24d8c10891f306c2478c10841f083c6034217842e301a253cc1b180e129c6084c8199023052433cc1310ce306a43bcc1310ee3032434cc1b10d230324bdc97b183525ce4b98c1a90db30644368c1a90df30644378c1298cf319c60c48619832218460d48639832218c609490392063062288c5111839140e2818c108a0f30742838c10994330246508c1c8a1b3074604850d182127164e28c1c85130a24604456f8ade304227ec4fd1811140660e8501181113e660484f9182117c62f88c128e6b304c60d8735180d36be6e18c1885e30bc4606435386a630321aac35518190d0e1a18c0c86970d2c60645f78bee304a43acc0d10ea306a6d6cdad18350d6e1ad8c0c85db) (ReplayFast.packedGroup 6 0xdea528c76b1f0e1a943bf8fa50f063f9c7f485830ef61dbc09b8fe310460dcc1ba88ad0c9219b47f6846314a2221c2408b7d12a20e547c882ed0b62003c20486b103b63df2528cc7d010e11c4232816714a2293c5d88bd316022c846a486f50d1a2d345b98ad51e0613942004fed8ed63e943bf86a51f0e1e0c7f48fe3115a192433681371fda31f404381671d92293c2708bd3072a2abc5dd4fed8e1a3c1a7f5c6bf05353f8e7f38c1519a6372c7f1808708fe13847644fe99d66192c33688ad19a6372c386847f1e0d3f9e41088390c9603941bd84d9099a0a5a7f2c0871d913f8e1ca8fcd00760dec2d884d90d7e0a627f0c6491d6622b4072837b0c321364266869105320e5401b8fdb908216c2563cbb1158d36de33285f90c911a963528fdb1f0e320c5bec4e1167704dc29488e50f92157457d8b0116062fe45d88b7f167629445be866702ce17443fa46a59fb613847c3876b1b6e1dfc3c18fa50a1e0e3c7ee803b006e3acc3368137010e3b240b3846308fe11f452886a51762149c580855c9b6f3f6c6ac877d0ee213847c385290aba2c045d88a511b6e36bc0438fdf826e059a6dbc4e10a52157457f8bd3155e2bec5fc8bf7167611fc6db813711ca1f24764866713de01b473d4db788fe12ac04380e91b6d3f6e7c3876b071a0e4401980e91f4a3f6c7c78fd513a13f7641d82fa9fb70e4463e8f871fb303a47e54fd783ae088a7eacfcb13e13f4e24080851d193f4637b8fcf8f8a1fd27e5c529026e23943e4816514a22ec45ff8b0116f627bc2af89570fe93e364ca8dca9f0f1dac7c689f90a1627447e5838d072200cc7c78f869f971dac7c6850b13f227344e88f871f72002c06b8f8f07293e363b5877f0f063e942848391072a3e1c7e58fcd06f62084456864b00763e327e6c00b01ca0384324864b053219b442086bf0b613f2e2848fc589b20a5a7d2c77f0f0604827c3c76b1f8a3e1c4fc850b1f4a27327c3cfc50ed61dfc3c1850902423e1c1ca4fc59f8a1dfc3c18fc98a123f1e09083909f8b27e42858fc3871a0d4c2c04fc18c3a175a7dfc53b0a7e10227dec94d05313eee06e83909f7322ac26d837a9f6f1d9c12e4fb59bfa0e427d9cfad001d3ec6084811b001d3e0e6288f8308113ebe1b5838518a20d6a7d6c1091f253eae08d8dbc9f53250c50e4ea785b23a9c05c4a3180ae28c27d3cc4b11560f227d2c8ab1b953e8e35e85b09f4305847cfc0e907213e7662885809f37314429f85789f33089464e86b503753e5e348893a9f2b04347c9c36d07213e4608f8dbc9f1f20fc1964f8d85f610c414d4ed79dae07427c5cdcd07213e264f389a312bd3e1e1a98dcb115a192448385809f0b06f42d64f838a7e37944298e5d00ba21542304f8180b211827bfc1350cc93df60d382229ef722ec47d44ab810e12aa7bcc0150d3e32e27bbc85b06513dd60418f7382d23dc656b88fc9edf326c7b6c7591391361623e8d849ed722f441789bc9ed324444b24f6792be27564ea89b89ecb0dec1c64f63930626ea7b0c70f1b5d3d7e45d81189ebb022419d88fd155e2f4c5d64f5b8e221c3c6d64f5996f62ebe5d88baf11f93d5e2408dac9eab27c46324f538d7e06da376c6ed0b953d464e782991e9f1d9c4ce4f4d8fba305a7a5c6eb194d3d260ec82d49e8f25fc4e74f459b0e158a7a1ca5104162ec453a4f419cde082279fc229056d3cf60d2829a823b04740074f3b8b06190a79cc1d50b593c2e0348f0b1b193cde38687111b193cd614d80d505293a8e122829492c324444b041af9d4623942948511035e04dc176838d1cb20d746d4cda91e593cce3d08f3199023192797cb0117622944796c13702c93a8e28882ed1d453c6e65389d097730bb47904b058f561e6434a4a7382d21004098812b00f62ee20d7ce5f035d0d263dd87db1a520b620d7c349035e31f46058f1b1906372c53989f712021c34582876b1d3a34947964e9d8a3214a4295814f141d2c1678d8c0b139e22ac74e85291e4e2e045838b051e5b157c2318f2b85da0d6a793c7c90e1a1fd2539c9c9114631921a4c1af080629cc43283491e4e34fa539c349035e100c53988651e4f0cac02f818294e729cc4fb89f11906372c1a1870d1e4d3ca6081810f001d3c9e5658b81160e2c142ae84e11e4337f41c64acb8f921fd2539c1af0a56053c0c141af920e19f40d78c2b14e631f438686750f021fdc5ba8bf917ee2b2c6e5890318163c6c4e4897f11561f2474e8a1791ca285a78dc42908660d6a605c42308560d6a565cacb0a223c840078acb18fa3c6c240846308060bcc0d4843710ca0cac6054f21820a375a565ca7318fa3c6c240846305fa19f40d78c2b0e1a19d43c087f717022c1c565831b00c63c84472852907520d74791c2ed07193c862168c9c9e3719f40d78c2b18fa1c3433a87810fee2e045838b050ac213846eb8111020a003c18d8f078f9214a468f4f05893a16b20d7c1af0206043c0078403194230ac33e8a7318fa1c346e5890712063c14783849d034a089c2d6835b0dca10cc39b87ab13a13c1e2018ca10e1a1f2424087f518262e044888b0713922c14455855f0a523a72782c40319420d0c03183470b5a1f24609891113a20a3421b45ad834a32720d7cc2b14e619d4201817b0b5a109c21881af06b623bc432805f065516b60bd84031942)) (q (ReplayFast.packedGroup 6 0x2d965cf88a096b72e6c4504851973221425accb9710a12d5e5ca8850906b2e3c41a4b55972620d25a9cb91106920765c6881c96a32e1440e4b4f970620723a9cb6b0ea52d265b38752968f2da43a94af196da1d4a577cb650ea51b765ad86dc95c72d6436e46ad96a61ab2570cb550d592b7e5a886ac95bb2d5c356468d969e1a3256dcb490d192b665a3868c89932bbc2644ad195e21322227cae3089d28fe570844e946f2b7c227442195ba1082515cad90841289e56d842088032b4420040d1947e034202aca3700a9009e5138026942728ac01340079426001a7cec3eb0a2210140d789f91f394326674810510fe4122645c5391915423645e908c9def120477b4fcd81ae3f324cfc693133d29ee3498a7a9a5f0f4c697509f826a427a7f4c4051fd121ee1e9887a9a1b0a046864d0588063412647cc8f029d419e833909aa09b4134824502987a640a27a8c9f51ea132962768ca4980f13b46034bb987a62ee2602c63f18093dbe4958f6e9f37101c7cd50c799de3eb2763c78b1d8d32de2948cb69d7704cc75d50c58f923a5a66ac48119a932262968c889947105465150c388fe259280ac3db20291fa61ed87e8a0970fa4825503f87d240fa80dc3d5203540761ea901ca0330f5480c500f87c2403a7bcca01201d07ee0fd8f78995b27cc65643199a6a0c62556c3e7155943063368c64921f0f54487436f99de0dba85fc6751c8134fe1ef8d3e9dcb0f5c7724e51893e394285ec1030cf530be1eb8c2e9ea700e47a950bb8a8625c285ccce9020e21fa85bc2930c8a092461050b1891a150485850b59db6160429e8220823b054c007410b82160472859c1a70d2942c60eb8460a15f1ea43cb8694a15b068c14950ab946a2592854c29b052e068c122800ea14f268c4f550a58d2a06c414d50a38eaa1a52850c2ff0671427e3e58d769ac70f2c6b18208a13b070c3e382b8a1373b6c2bf84fb044142662ee8963041216d449f81bd0de1425e2288297053613542138408a12b128c2c05015a02a1fa42458dc4956f2f7c55b50938a0e13ec20446ed8bee1bb410f50918bee087c0d385b2a11f09e415b8ded150542362c382cf127218da5fbcbf917ed422e0c4827c9e1b18dc78685dea1131f2c50d508785221eac0dc50858412082c0e081bf031606246ef4b718c6a2dc431b50838b0a177a840c1c114bd410e2c090431db541fe4a28962a0fb160464e842d03752fde5fb89eea0f741e4089810711de21fc0c15079830a06040a4887ea0ef24fc83ac5b50de141ce40888150dbe1cec838c6910fcd41be386906d9fee05a2835ca35136d41a680a82210a7613e476d50678a7e14ec11084090a0e1602832c1350f964182533cbc514cd418e38687f6a0c31c346bb505f8d221cda82ec77f20b71fcc82ccd7502c9395640e85c31caa2e1282bc30305fe337a80ac581202a15fa82ac77f0fed2c365d38b0ca0a7020c0b45051936a413e4aa89ea9fff1f747ff5049830641240c2504d8126339c694800f020a0602825c553207e41260888d28a08f04440074b4d969a1a32822c9171379410e22884af080a1542820c3cb041606fc64c503f830606040828cd8a07b11bc81dc1c1041140e60b5822109ee14f476d50378a120fbc2a18577044240d61b58390a067068c148501ba032088427b901aa06324542cd502f87de14242c08edb044214ec26981331f3e0592816c5091db540ae1238c508fcb020c3f2502998a230a448750278c6a18dc2fe85ff0b0e1624707502582d638fc657502390660cea810c509195d407e2848580a03b406460e8e3f203714ec76d50198b0215fc29f8c60a02f311c52650158a7e3712809c6ef12f940463ec82b8a01f3ff4806c53b0a7e30746e28580a01700e42d8500986060ce2803c05702b1401680087270f26400e3ee8810a0032054409879f0f263ffe3ef86949ffb15fc76d848f1b893fee354802303413fe60668d9295ab2b542004ff79aea1fda7fac2490c993fb63e68fec9fe704dc3e481631aea1fb27f8c1a51d153fbe09b8d769fdb04cc6bb4fe98d2a1e5c1278b33852e0a5401881b896472ddc5bd8bed17622ccc59185dd0b7216dc60d4fe788d60ce26d5cbdb1b55327e0348c9e93172f6c4c547698bf21da26bfc68d1afe2ca27f1ce8b1fb306ec7eac22500563a2a781c7331029351629e8f0295eb10046a28af49f0f14342c04f518b0232143f5850708113c0e2a084088e731abc39c86930f612abe3e6853902660ada528c297052a00c444546a586762bfc255cbd3155d0cb652886a51f0e1dac25587811ab20cb46d7886f182a22ac4e7894d1fb20a6a196ca5109561e046ac86a51f0e1dac19680e901ae3ee47ea89cc865b35641ca883b1e063f8c6e582fb065a10142188f509fc720ec6ac88ab139a273c4f88f7d929a0a6a781cd59072a20ec00580371f563ee414c89cd09b227c41bd863d9046221a255c6a51f0e1dac255866d1b5e30544568fd90c9112ae52886a51f0e1dac31e8f7d1e06241c4f88eb30c8614a407488ad0956372a7bec4cd070e3df43254f03939a3ee406b8fe88c7b29443528f870ed620e478189070c7a2df44e883950d7a00ec2d84f039e0613341c386491efb22b4072837a9e0720e4781811f01ae16c47dc86bd139d3c0e3248395115a039401d8dcb1f723e3c4e74b21899a) (q (ReplayFast.packedGroup 6 0x273432186bd085e24ea891cc83090630f2887ca6d17cd3cce12085c3162e29fa436c675224619d489f886d1e6642fe4fe91629e6721b489f86751e66280c632907b189636548398839221d3cce08c852b10da44fc33a90bf0fb641e424087131e6613b42ad8afd15f62bfc6238ded1a2a3b8c8ae916722e604940a0813b02fe2a5c5b480691486082c07e818d063a2bb28b9c2b7057208bc11681c12155456e09d913584560ada85fc6750f46444c83d8185030206cc6868eb290db04644364e018f42456a436d0bf0cea38044368180a17f046489f8e01217e19d44fe88e5028a1f6c29c91351e0606143d08883198a02bc3628afb1bda354467f82b9075e382c4f7804f060645c60e8894714da2f2a89ad13f1c0242fc33a8f3318fa11f489a50bf8cea27f43d18f309c03046433a90bf227e280c632885311e220844438e01030945be08c8184a17f046489f8675217e3ccc8b88185030221fc04f80df01ba45bc3235171890244d60a287db0a7213b42ad8afb1bda38cc89a50bf8cea1e8c0c290bf1fc2027c8b7cb97071d45b63bb8f62a2b320e441b9158a2d71e2413e4f3393ee3cca8b4c9651ce2258a8b3c18900fe082a8b2c9150f1226f28b1d14d18c94586494859d161e2ef28afc22b193145760e185b712861b728adc9c721d6190a8acc9c70c8627443b1915789a2267289fc119227d34ae69587f4a29714ac3e6914aa2ab27b48a389811995454e23d91518316082a8a3c9ef13da3b044a28985031a451c6d2514f9eaa45366258cd2816f02dc759514b8f061fcc5c08d67196145261c88dfd19a544fe33a913f0301451e23d820aa2832eec1ca513f8cea049489f886d0e1a45040a488ef030a343401790bea28b14247dd51418f9a44f43fa513f824a1f3433a852b227e2e0489e8d67029223bc77d9140a28737941ad51418cea0e441ca8dfd0076191c88390bea27f19d43f987f50ed61c3c32480df226144f65c08b7b16ea2a6459f913599fe44d289dc47d0abd44e641c85b090db27fc7988c6510da334c6ca88a50c8e1adc2d891378012002c0ac513591ca14e4333866513da0adc2dc85bb0bf203343a7889b0c8e192430790f50d6e2ca40088b6b104e16c22edc0510bb544ce23e8d1ea26321fc0c2512f952e1dec3b78aeca25b0e441c7912b88560bea894c5ab0d29449e177838e805f00bc01686472237446c1c7512583a629b45885123982a0614890c09319ce17c4007911f8c2a191a88ec4e109da0e441ca87a9115a2e5c323511b915a441a88cc5270ac52c861c78b210729445e6b3856091c7238c1d75115912a26ea889c1850302052466c5111843e12640dd510f8232191c3ab8c21030144363498736a2171c7c4095109961a3692883c7570c3144160438f72a2071a3c34886b122031f9c40650ff826a03a40908e9f149637b46a88e33056e0eb47bf80cd045e08b444f83690c1e43f65968abca1f7142c4e850f98a760b3287bcc5921ea30e44c18e98a1eb288c597860ea1e72afc511822b01a20adc25e83648fd340643f4848b18c143c60428ed0a1df2054408875d0e4d3e0602d8f809a1b015c686485b878e25c442d88eaa1db02147b950eb925a24ac2d850e998a215da873c8d1119630e2872c77d0ee21a32871cbd113cd3ea64b2895b08de3ea2870c83b06b5437e7ac8a1aa1bb044c083800ea1b72ac419d50d9969a2f244a350d793ea14347fe89cd0b02135c60e50d5856e0ae4115822d21a707046ef50d180d20612867c3af067243362558ac4a1973d643f950c78d4e16727edc7a717353e6e28483949c3f371414d8297034a377612584089a1b00bc0074c5f99ce003a609c70f1be12fe635b85b097db120c3898e6b1c3d2f7e0998bdd91fa2b5c0b34bdb946a2b045a68bd915aa11ec277818b08412f4e45b891311ee2d4c5d64bc581e206240af901704f92f0e270839095a314c411684e7130a2b425d8c87510d220925d3c6ff174b250c4b14b9f969a2bb461c82e3152d2e762d18eb29737167c7594b99821a047c0074b9780763f6a395c72b0e421a525cac59f0e5617da5c9c57f1c7e3b6a5c8c169171f294c5d988fe971b140c6eb4b8592e20dac72e8c51064b140c2bb40ad8a120e541108a11034602b2191c3250646003c17a8408933f100c4cf4a7b880629ea5c1c71118252dfe1428d0c96e70f6c7cd4af99ab2431a575caf915d5292657c8a4894772be451d4a6195f22982550caf915412afe57c8abe94db2be45364b4d96e62d32596cb7316592c665b98b18961f2dcc5874a4796e6291a535cb7314d52db65d38ba496572e9c5954b17974e2c5a54ecba715392aee5d38aba95532e9c5544b6b978a317a56dcbc515b510065e2840096d32f146ee4b67978a2f0a58acbc516292a9e5e28aa696a32f7c5a84ad997be2b62003cbdf000d2d3e5ef8bdc96172f7c5854a5997be2962583cbdb169d2a8e5ed8aa288432c1c2104a8d960e2a323a9cb7f0ea52b865bf8ae080ab2dfc02a4b3796fe2cda5a0cb7f16812a2e5bf8a8a96cb2ec45b24b5997a62d625a9cbd316a51b765e986dc946f2f4c51b4a1397a6284a450cbed114120d65f6883496932fb45a446ad97da1ab2264cbed099128ae5f68a2a81a32fb4068402797da009a5adcbf916b52d5e5fc8b5695df2fe45774ae397f22b8a450cb9d1141) (ReplayFast.packedGroup 6 0x4ac6ff8ee31aca288c5b48b11148603fc671848318ee2fb26b2c0e9002203c42848fad23de359400750378e1a483c2a180e9207224143e487f51aee2e045bd8125026204ac55a8dff170a283c81b82fd0bbe03c419c833518b211e44198a9f05d5483e196920d826e35e23d9c70d02d235cc3e487b2a41711a4904c5230abd481e2b0855d08ea11a428e8da4a40b068c64e4e038f8644bc8ea8a230262177470181668dcb089c64e86e503d5480e3869124a4030c5c2ce91ff961e2aaa8e5d1cb16f547f62bb8291048e08825bec91716f944be2db85bb225d3cf62b38f3d1a8947ee15c8f85081146f6043847f1dfd44963e5813520b21fd27f6cb8111d23ad26b2c5432386241480a42858a8607541424b7d88f225923d9cb7b0fe91ade386802f1fda2df435b80871aca1ecc8de863d23de44946328f311b2a20e441d91f98c8e0e3c1b69106a24b120c38689f90f921fd45c08b7b16f2029c6ff8ee322ce08242ee8ba718ee258c5f68051128a44928f7c54309061c342848f9b072215dc16e836b084a1f2420487f508722e045bd8b79156a029c6ff8ee3066e08242ee8f19174e014c43647b396fa00bc35b80871aca3fb438691e923de18f481b87c90fea2dec6ff85df0b06191c75987570f66441c35786bb02b63e546cd8c60a3eb20ec1ca51efa37a00ba6b2cb7d005e1adc0438fed0e1a03a4090810d023e2e6401f91ef23e6120c8fa8c651b2a1f2441387f517022dec05388e91bfe082c8b381610bbe1aa40958d64a3ef150c0b58edb18c20e1c22983c6a3eb120c043870d13f21f243fa8b8116f62de405388e91bfe3b8c8b3816118ee2fb40958d40a3e7054c2a181d501720b64168876104b61a3c36f82cd00b644428f8c25b017147be043832d20dd18f6410863ca3db0754007428582a602e4123828523d708842bb51bd810e46f28f4c9f923cf426c85a8541212547960908577171a35128f1c5f90c8d1ade7f68b7d005e1c3435b91e3234e0cb43fb8b7b1bfe2cfc4728085026e1f2433285f90c8e160c76851e3805e02140748b9923c2150c69f890123854786017832d1fe5477e4748f27826e058235bcb7d1fda1c3401784a31b2e1adc0348f27234e2e341968d450fee15dc5bb84e10a12318462381d7193a08940c386b504ee1cdc11486df0c993c9e25180e90242047c5cc8f271f4a07545bb8c9d044a311c0c386b504ea06ec39b822905da1b7c1ad805f05a51ade7f68b7d1b2e128c81c870d005e477c8d38b8d065a1fdc5bb8c471a8a15dc270850918c213dc0eb91e10d6e254464e82250d6a06ec00481568d6f037406f86b718c5478605c82d904521d8413b825b030e03840718e8b18c6191c32486af172d477e25180e9024204345cc8f271f4a25440ea8b77170232741128c4711d2061c35a816104ea1cdc09282290dbe0b4a8eec91723b726144c08cdea3b3118c2b88c510416091c0c38290a3af208440f88f0a3ab1dec3b7868c8d6f191c32486b7172d474e35a8736a3a32e048e7c8e91e59365e4fc8d96a36b20bc8634b7d805e2df461991b4a39737fc2ee4c3388fe021c38680e9024205a48378a4f1ae612ac7408ee316022dec19d85dd12ca15843fa841510621b4461951b596fa00bc043870d236a11fc043870d239a1584270839505ba0cec5598b2523954736043870d15fe2c0c74091cb9a3a17748e2c6590fe92c365868aec96fb00bc7f6870d16fa03a40908b99007e472419687f720de2e0403d8d6711d247140b284e909c604a462c852915aa11a42af51c98636054c8e3c36f1b9547166b388e9236605940948c58a3870c6c0a98a0ea3831f143df8a1ca37f091c2044fef8f923fba66bc2d909aa0b4a5becb7d19ad2fe6231856096fb00bc4388dcb1b2a2df45fc4cd79fda335c8df8ce3141206bc74951bf90e2372c5fc84e1005e1c3419687f71702359c7304bf99f220e44456864717f219228dec13723694476270911d072222b432451bb929a273a8dcc12b02c946de71a8660a36b059c6bc8a4f0ed602de74080b6a36715742b0843b0a3611d456a51b1800e2a928d7cc7712ca46b661c8b0f218d46ae1b584dea353069420451a7a35234fa8d0c5b71d0944f630a800e9fdb1c3401791a10e1a00bc7f68c57170223a489e8d3f234e46a66e58dfd19c6159c1a7513d8e1a00bc62b8b8111d21f34099816501d244f27f6c70d18ae2e046b3852b1bea157c2b1840d08d213847c8802f18ae2dec6ff8b8111d2372c70d8fed1f2a37f40078391063603a41b7812502c93fb662b8b8111d22a640998fed155e059403d80bf0972377a8d3c0e91d3d469658191a39a3a315a8d0c087213d37d66fa8c56a33f287c0498ce721ba34a40c0519d8ed63aca8cdd19711061c748ccc7df1025465e40a88110fba1c9a8cacc6511cf214c443882111e121b60e983170ceb2aa4534402f8cea21b450f811911ce06046948d0d005e3aca8c9cd1d159546460c68cb304ed463e4ff9024a31b100c28b518b88fa3c1a8c4cc4b1b9542e685c8a1ea30f06343be827ca30b441c323518396be1c627b1c76f1ec546064c289ea96cf09044a38b6714f945fe3d0913ea2fb237c761517b889207428bccb9f067545de4c289eca2eb06148b9c18122c7339c47750c19d9a4302436c11910d945764528642a2234444112513f938e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c48f9839118c6140c17d51f39f9200bc922863f218204345cc91f324ea447e4b8805f0791266e4cd81fd021a447a4cdd271173249bc6fe8643115e1d64395899b0bee0194487527f88fa445a93ecc59247949ee23e80831dfd49e619c82fd141d49de2828499034a10da93ac5190ad60ae4939c1bd044949c6323926f8bf21844330872b0b6a17da936c98313cd49ae5418ded05653a6631f8daf182a22340178c83065a1f2409b88e50fe639a45c08b7b16ea01e403688e9167e33fc0b286670cca030c51190f516361a2c3a68e990b8549a616982d909aa096a933c46312c549960538adca4c714e44f752619996497c0e58da4a4bf332c1e68da5128a27aa928cd5124a1497611f8c00a4b7332c61c8aed046e316292cc07902bd495e6d58a57033d49564dc89d712b5494e3818aeca4a333fc1d689ed06ba25fc4574c3d982a22346d789631ce230f291dcadb032e2da291ac3af158e2a528a6c28b051e19227aac7f30fea1bdc8ea4a198e2241b2420c51b0ab91ade25285788c7f1adc0178a19246a21044f887c9229a3d5463e808719a637f431f84e11ab2144470181671cd235dc6b9877d0ee248ea701c125026a3a4c4b8463f87220e3408f863f1f1e2742420d235005e286435b87c9229a31f4043884109c2380a8a6ca190d6e4532924ce931cb9491e2658ce2908328647ca87c9246a00bc35b92471f160e441ca8dfd06d6210441283232492059c7348d771ae61dec3b786f516021a345a6923909d6139456a924f88ca4936292855ea4931f240928135026204ac9248a0f084a10c428c924d24661c3c899524d89da4932919d233053521063e4924707220dac6fe83951f2a0be417b8841001e102419092491cd21dac3c1864b0c321d9414b5249824a04d47498a0e9c07380c92481671cd235dc6b9877b0ede48ee37a8b012475492627087c9024a04d4098812b249a4922701c70f08fa380c77f52499a0e1254924524d8f061fcc5c08d6711d248f40b4924b81e23162924c50f1a0e3a4c0eb82d101720a0431d524781d23e941ec5245824a04d485d52358d6e28644ff901c96770e442bc836b1839286635b802f143248d40438fcc94331adc0178a19010e31f250cc8e50f9200bc09b8b3b0a160cb40b38d7316f61fbc38791e90a7243fc50c8df986ba0e4259dc02f065a04dc3e488e51bf214a459d87f309c213b45c081211466490e1c8835d075949064c1916d105226e26fcc6b713fe1f240178137065a1fcc7348b8116f62dd4042807b153223a459f8cff207237e4817523f821642a291ec5610aba11c4232851f15a936866d08b00a4771a3491cc55d0ac2149428f84711cad48de53281d0a2a311dc8a852358d6e31f2919c63b215d48c6749815112e138c6718855ca45f0b5c05c922d83b21f827f7c51f1fdd488e0d28290a38b254400781a3044d3fbe2398ad49f9b04dc0b38d731602292c67f8e330a521f244728a171fde157c734866713de1d0c37a87010b72110486c4d7f8a720eba3d9cd7f0c1d1ade017870d0f661adc043847f1866471235bcfcd0f661adc3869223245a13846fa522d805e3e2c0749124a44b0db44a85223a4464894914522b9d26338a266c38f099a0eec6058516a453338c749922785da37341c7522597320e1c18d815312063baa911d1c9206d48861668408a38b47145598b030676158490fc2dd1b9147165928a531a3a17748e28166a437001c62c8a6515aa07444c2894313d5483e00f8e2a9c07158457f8b01160634546b98d1d0416059c3fa87f7003604ac70150379f223e540074fcd8f6600bc386832d026e483c831808700de01ec5c08d6711d2059481b91bb1f9a03ac62c8a9715a646ca7e6c0e91f9946ee23485210abd3f366ac87ad07220e547e6829b1f720bc48dd5037805e04dc3d9832d20c62e0447481651ace1c34907807b00de40dc27680eb18b246ca81bc02f026e0cb48318b8111d20594386920f00de01ec71580c316f62cfc3e488e50cc91ece01787b3010e486c81b80e91f06318429f8ce29f072e347c88f9507220e540078dfd06d60bc47c18824a06f00bc3869125005e1ecc04290370d6d486e01787b3010a021c03d86b7065a487c8318b8116f62dd45198a99167e33fc90d9036a43f128c4fc921d8a16160290dc7cb243637e66fc822b155d486e251802f0a1204846b285771282484290cc0c31c55419647481668f6700bc83287b2a42f14247c54e2b9c5603fa908c51923c323944f74df9826a1f2c4728aaf0a7208bc7bf866713da16ec4c090f49acb128c09a8509072215dc1ae851911ca0ae44f783b1009e250c22683150ceb19d40e847b38d6e1ecc28591e923c203a41c8839505ba37e46b2848324222acc19d5215a3620c5a908c7b323d21adc28591e101d20e441ca8df91aca120c4fc8543205a1c3453b8d1d041609b48314df985ba47a401781372422120c6fc52138956293a908c50b13f23e741788d450af2314426d89cd13921e9c49d51e18f6647a428589f90d6e1c3401791e10a8640b42bc84631aca47be0b48a4f1a2a12ac74091530416459c19d85df031a20cc2ce82eb15422c428f0c70d23c147663e487eea06f241c81c4d658a86338c5cc89032385290e284902d23b215da3d9c6b70e1a00bc3d980e9241e150c81b87c90fea35dc5bd8b790262) (ReplayFast.packedGroup 6 0x2b6c0e880770f122f12438c8c105351a7e1df83470bda27dc5018f8b19c6491c8c6854a8c2336ac182898a877f00bc2f68a03068e14ac4fb89fd0ce203a4090811f173213b401f83bf0d3e04d48de831b1b9621c41b7805700ba1844240808514a9184644681350fb613b42958b4500f645ac30891c70ab62bf457d8aff188e37b47198cff1dc60c7415b917d045643d48798661103a174463b51c789da118c23a84690446061c8e38a831a1e09ca8e3c46908ea04d43ed852b1bda33fc62982b70456486a308cc170e5218442d88642a2d71e6c402821f044a109c0dd4b45826a1f6c29581611496293c6b98ded1d022c0462982b70ab63b9c116847508d2351a358c09f0d291a7e2f68a0313ee048427680e9005e0d1c29581331b210efe5cc803f0bda280c4fb812109da03a401783470a561f6c09a819d1906156c57e8afb15fe2c046238ded1dc635cc18e8c53056e057c61e822b00f21b34511868d0d3e45aa1a3c5ed13fa280c338802f068e12041df8b450d6204847598583225a021438985df164e029c1058187053613848e346b1968a0efc1a385ed13ee27f45018671005e13b43588eb30b0644b48e3c085253144b62d185a1182a320c6fe912ca25744ac1c851398256377a358c02f068e17b450189f709da1ac404280e913fa120477f4fc78636471a358c347005e1ac45a28b9902a617b450189fd068e120460a8c8306de3ba417e8ecb95fe12ac19c4b45877e17b450189fd068e120401789f70ce214a42af8afb1aa22d140908eb3026e23941d6835d1f8e0e3c1c8803b0a1e3b2c7f0c59f250a06e461d8f2584920a4a5a2c5ed140600bc4fe8347090227dc2768b451d9702147644b45877e17b43388b451d66280c01789fd068e1204294855f15f635442d085a3026e23941d6835d071e0e4421587fe968b17b4501802f13fa0d1c24085290abe2c046b980e9026e321c0af46b18106320a2d4c00706be2b3a1dfc5ed13ee280c3d188830f1e1fec2d486b1077e0d1c2f689fd168a1c4c01780850f46280c4fb84ed090206f41048d1515fe15825a2c5ed0f46220c3c787fb0b521ac44fb8a03168a3b2c9504b458b5217b444181e303ca240460a8863190637f4194836f05920f22358cb9903c61ac22d4c5ed140627dc3d184ed0ff620143cd8883068e00bc33885290aba2bf457d8b01188e35446b985a9026e23941d6835d071e0e44950842b03c6079428b84cf099607a40ab800b01be191c5cb85a10fff0bec64145f19302224c4dd45a98ed603a45cc864104f2078c09b822905a6057c02b8061010a17da1a3c5ed13ee280c33885f11fc20d1c090929f250a203404f81a7043e0b0414943478bda17c450189f71fc219c401787ff1d663a5c7929285101a027c35f85a9043e366c1138d9503aa2d141a3885906513c962c18a0313ee13b44fe86f32452303c7928ee88fff17b42f88a0313ee3f84338810d1732075489c87ff0fba4a1404f821f035a1afc74986430c3237f4625911ea2732e640ea85f102a6047c2f68a0313ee3f84338880d0d620b4c39887290eca44e43214fe18f46220c3c787fb03b21ac41dfd2a106da0dac12d82d3077e1932358c10d1732054c16c82d30a8a096a2f8c5ed0ce217c43d181211d663a5c7f0838f07222e5c683809f0d62069c6cd4e978e62167c94245f18bda280c294802f13ee19c46588afb160235447198d730be204dc47283ad06ba4a8c0b280e91d6619241c785f9172e19943588e96a54717b43388731250a203404f859f0f762e5432185b50bf219a22f8c5ed140614a401789f719622c046b98afb1aa2220c3fd81d9026e23941d6835d0be24a861c783910856145c26784cb0c994a7e3d18c17253e09240a88153001e042c85640d981b2186294fc7a30ffe305c12482d3042207540858292a007400c60b4ae595ca371451749df92c625944ef89151226497a94ec1350a5636466c88164a5373a7c68c80aea53312043898f250ac1361e09b8d871cc14a3e3388dcb10e24a3a94bc7a10ce2334c45188a51c0200d432151598bda19c463288530f42221c31e9158a52b26044dd5293940619c443c88150fbe220a948c80d250a1f7c0d39291172a087c42b81d50b954a4604b81fd021619ea947c8a3114a45fa946c6f318761cf461e528b92861c52944c06902bd4a1e4c1874513754a167ff880ca50726044f651b1a3620c52940c731102949e60348c0f010620543d188830f3628b437586e72222168c2fb526f945a1f7c3ee8883187620527e3c4e109da3f1a8f9d1d50c7e3d543de868c9d3304c451148c1899e097231fc7030fed17c607481648bdb18fc3368e99218217b44fc819d120221bc60a8c8313e200bc6fe85f107220e3c4e185111d66168c17d45f18f9203a40908b99118200fc88f80790a32158c58085f11605266e0d284ac918305a47468a4f0a3214ac255815324f10de6006837901a63bac4b88457065117c66b98d1d02ca1fcc3fa812b0efa1dc437b8c548bdb18fc6d7863f1d3243040178a090f92320c60a8901111a37f49228fc90f061fcc5bb8b8116f233c405388e91dc617b43888083090631dc61e896302c2082c4c1894104d62dac4dd8ba3118117b601787c90c7e19b474c90c1141230546fe8fc90f061fcc5bd8b3f17022a64480924510de320c4cd85a30bda)) (q (ReplayFast.packedGroup 6 0x230496991291d2e020c0af80eb01e22a5c8a3870b0dfe2bb43bb92e6a28f29a463b8209228e1b540e94fe5805e33bc33691550f421e8c460802f1fca0faa975c15f25d302146414fe5805e3f94677510b8fbe442a7f2d15508fe19b43d187a109da3f9433688830fbe338c51652e7826e13b47748b011ae62bfc2558afb1aa22bf4678847f0a52239496983af075a297c2f8815f067603ac078882d19994b960e98a6b153d4b8e3bb92a98fa64aa2970d12903a14b7e6ac89cca5bb04d473452db8d56107c71b52d9804632e296bc189152d4b563de87710fdd4b4e29082ff075d4b460eb9092a59b1f0c3de92cca57f3a6c74544d189a24afa967ce37046232e205bc0b715fd4b363808b4ca59707543264fcd83b23f32964cd29015205f2963c0eb144643943f987f70f7a1c0c3464d7d890235f450d52c5848a07f410f52c38e22020c6bc524fa49e3692717c46508e238bc668466d805e19b467752a5848e3a6a894c14306020eba4c7c18b19322a5c4c78da4a16f34a40d18293216e09248944fcd82de4aac694466d805e0fc4017866d22aa3f343368daea27b062c0c48e5715aa1a343048c588cdb00bc336913d0cda04dc3e4802f07ea021c830466d8f921904017866d22aa14a495285f90c921dac3f983eb1702359c2b14fcd9f9a021c1f552c1834a141414d513da27a0faa95fc247052d3a3e7478408a57b16d433352bba2ae1014217899d1399455e4e3915713a14ae603792b7825e059a89ec5292279317e0498c5ea56b0bec1c952b383a63b645328191000d4ac65968c38a55f3a6c7ea52ad834634a2955c1a3043d4aa64c1822f169147366838290a27b2f148e685628b8b17142e3913d10494a9e69481d505a54a9647287c90a5204dc3328b431ace158c1f552a39dc645a2949c94119954a3e4c2898314394a361e689eaa2ef14bc8bb4f498e423d22944c92d0d293cee45486189c0324b44e84c338b6e1bf42ee452d845a14b415b4641805e0fc4619867119c603a43208c7d1b5e021c8aa81691ae62c04700919b015e0482359c52b1fa51906619867119c619043d0913f102a204436f8f3b251e13844e686b313a13cee0178c330ce2338c07483f507c6021c47281371e751906320929322a919068aa819d0c82399c09046419866338c516867101d22bfc5808ee31ae64a3440a88830c821f7c3738135251217da950c941128a0c5a94cc92d1ffd38063d090ef102a20443218727006a1d7c700529780f6316289fc7a11022205461d875f0eba271c89f883d0c854a4e94784ed02413cee0b18811102a293c3dd86f31d023abc2ef85f91e754a3e074802f237a0f7c938c1370a523642761cec113da27bc7618789130a251440e827d0332395a923c12f245304a454b4c33805e30cc1f851f9860643620f1c1e300cd47de4e88ee31ed147be677802e986700bc6198ceea38f1cb434a516b83aa3272619c02f07d645ac8aa808718663f328c6d0eb13a145fe4bf89cca2d745540748fcb1b5d456615c81bf21a945561f7802ea25b020c84f50a188da428288ec5190af5442649789d0a207351420481d705a143fe3a78ed6a1e7087c6cd81eaa1833b8c4b150a7930223644f64f45812e054c0ea8f4505a21cac7498249034a0a527a2c21f05a206947494f318df62e92718c9150e0e2592671c909005d31ee2db89430cce27bc5f6cb411801009e03d802697d73b045a2c8e1187125ee0ea821e8fff0b4436f82d88d3f01ec54b45ed8f8a2bb21dfd0a712b50d1e48a86ac805f17b4338834718ca0efc6258d95107220ec01791f91e6100be2f68671068e31941df8d3f2182312c6699159005e03a4090869f09da46f234fcb99024203a42f68671068e31941df8d3f2182312c66991591b2a209c0178087118a1a7c09a87db02c2292c5278ded1c6633fc68a8e810cce16e480d8713090637448b3915522a62fb429891088d3f054c8fb43bf8bda19c41a38c6510a60efc798879b11e2475c45388a5071e0e44323803b085616c43ff43bf8bda19c41a38c65005e03a409083bf0d3e36bc63e9297010e169627685a48d3f00bc1a385ed0ce20efc09080e9026e319434f928f02ca14a463d469f805e0d1c2f68671077e048463288530d3e23c48eb88a3114a23048bf469f877e11fc01783470bda19c45cc812101d204dc6328853118a239c47891d70a52228c452855f22fe2bf457d8aff160213b46238e331dc635cc946815f00d2321c0ea92a30ed62faa1dfc5ed0ce20d1c63288c5005e0efc29c87db21fd0efe09080e90bda19c41a3802f207249bc9498c87155a05ac379846323de25ea1a3c5ed0ce200bc50189fd068e14ac1df81350d3e1e8c7598b45225a2f146e58dfd071e440c5cb4bc5810e3d125a2c3bf0bda19c434f87a30c9217e40178347026a1f6c501852b13ee27f44728b451906372c88e8e310cc92d162b18afb1c663dfa34fc02f068e04d42f687db140614ac4fb89fd09da1a7c240855b15f637b462982b703860704116822f146a12042ad8aff1dc625940fb8dda8d3f00bc2f68a0313fa27dc1a388c109da04d43ed83bf0a5619c434f847f0ac62bec7198ddb00d2021c89692711829230627681350fb614ac4728cb115f637b46a88cff18a60adc1d683af142e27bc0278449045a08bc115898112860da455c8a6716d2) (ReplayFast.packedGroup 6 0x5440075311951a2ed2987c0d50062003a94cd299101d3b16224804f1d893a961048e3d0892013c752530d93ea15ea985c4a70af54c264b9899513914c1e5298bb311f14c1637486ef05b148c62038405001a05441bb92311eee0f1a8feceb50fc547ae35c893a836b24d40da8436a1d301ac03b8c58a1770f1c7bb90ba9d1f345452742f9a3fa0f5417c90bb118a150c74783c711fa2ed455a82fd0a1615dc23183331f430b741c64ea989560b7419842f9a3fa0f54285854306d647ac17c8edb0a160f548d389fb1d5221645074ea9918a1f2486f42f98a86142c1ea836b23d637f41b68e8f23fa20947d08a0f05fa0be41ca80e921d20ca403193051d520452982d1a723d6359624180831aca0ce2874c3d50a16150c2298576a053020c50c42f986da0dac17b82f908120c840074fa19bfa23aa747d1fd07aa142c2a18e8f06d643a2747cfa107aa142c2a183c721763794614831b001e3ebc41288a317723a3a7d7c2f107193e861ea850b05de0e342a182ef260a00a47d78de5205200c4285836b1bfa0ef4204882512663e827d7c3d51f5e0f1a982c3d50a160e528fec50b02a6054400791fd260940a661483d506b6214c814530585de0f541ca838d00520eec7d751fd829e04941ea850b0a8647f44699304a3fb053c0a88153001e04941ea8543080e1014008850b0aee3b6c4fa89fb095e38343e48bb5176623a468e91fd02ce05943fa806d0dee4b1a8fecfb1034647f2982c8fd176a23a48f593038106059a97dc9fb1db5469e60e89f50af13e869248c5106b135965598a5302d1270e2958562850f1c2c0d040ad938602b4386802f0ed60f8c4fc861b0f6a0a1c042906317022dec05388e9167e37fc3e48fcb0a12359409a8fa102c203a48d34d658f92021438685430aee118c10481bd05a2307c0928fa118a10a1e056802f13f2186c30b87b513860f8c386876b0f921fb45c08b7b11d22cfc6ff85091f5a3f2c14381351aca3e8604389bf0bba3c640b085890b0e16142dd8eb901da316446c8c38850f150c7d08287115d3f2e3aa87e09acb128c8d3828d03d9270e056876b1aca2824294906313862e045198d670ac60fac09b88e51f9637e61d680e91bf1351e3e68133155e0ae425c8d46a4534ae407a84e302d2059403d92291b493596056802f0ed63594042906317022dec4748b3f1bfe1f2409b88e50cca05843108ed09bd737ac2ef4d65805e27e43da850907de02b430d86170e1a1dac3e4813711ca1fb45c08b7b16ea28cc54c8b3f1bfe33fc33286670bf617fc2db85b90b7632544df84a30aee3e8493a8d65012a3ec27d0c28725f526fe04385de915f142432692cb041e33ea357c7bf0f8a2d3230bc6af0e6d02b67d08a09137e270c056802f26061e6457c8617120230546fe88aea6072404677802f1906218c60a8dfd07220e341bc93018066048a97fc1d925554bf603c806d15fa2c045818c471ae6347413c81650fe61fdc06287bf0f8a1c0c62a4fa1815a00bc3b583e313f21ed497e87110fee2e0447485091202320c60a80831bfa49147d052fd805e27e43da80ad07c614247d681fd1202320c60a886f1bfa0e441c68fb102360a345088c9d00c6017477552c382a20472056c76b015a14a43e487f3245f2e046b385631905220638884811b6902b6017876b13f21ed42b5890910de4b0c056456b91ca04dc3e485390fe62e045bd8b7515322cfc67f8c35056e3dfc333917713de1b6402885fb0bfe250479940ad8f6a220414392fb0ad6128c056922f1f62046c51881d500c24242440c8e5026e1f243b586f30d5e1cac3f688810eaa2e045bd8b7514662cfc67f866722ee4bf410b856b1fe94bf628488e50aee14646a289ef081606941ac8941128a250c56a91291632170a917c2d70eaa48ba66ecdc5051e3372961c02f0ed61c443fb8b8116f22ad47718c83182a120c0418c77111a4b0c50c8339025203cc66652fb8a1215dc6a281a5052204240f652f995622f5297bc06d18b128fe17f89450a6a0ccc5588a3ea5eb1fb47768c76a5e724545a652f1842233ee7d88290946f37142bb464188da0bfc4a28a36850f0a1c1448283048e47f411082bf1d1500be017864107e119c623e833a8cdb0b741c946698e5e167c7ff880a8c8333ec336866913fa19c432092efa1de192267dc02f19de19b43d18cfb0cd21e844fe8671005e466c29c92ef010a355c6b98b0119620fba67dc66d0f1e220c3d187a10cd227f433892ef25e21c7440986e90dd633ea978c4630952129c04384ed1d9133ee7458cfb086a25f2977c6691b5d4bb641889bca11703c484552e78f76204295dd1550e4a20528f7c7db0cc919a6017866907e145567ff8a2c9fcb1f3c3464669805e0fac3349155005e33bc09b8529178919a63348c829fc30c541208a81155519a633491ee99c7400440888c18e4a3ffa334c66d0ce245546718fe50c823acc324859f0b4217e429488c10ac63f843348afb0fb6271c8abccff12fe285a460c5a10b3e23044e388a90ec6455c95d893a938f271c4e685111275451e02e800e8cd304dc29488e51fc244643ed8afb1bda35447198cff1d7644a41d6866913de285c8bb917d01961b5c4c18f329fc3168c2cf8e971fc24a142878297049230ea460c4ed1dd22c046b98aff1dc6345457d8cff1aa211fc09b852911ca))) (q (q (ReplayFast.packedGroup 6 0x12fc704855d07ae2bec6a888d70751313e621823508e21194197808700ea02040448069189e0f5c90284e315aa4d7646b8f5925994816231920504ee061c11386f31c2d4ca66998b7aa40b2a24699cd391ca5313e2318d33240a052c0ea817b044a03a43798c4f04f148169028c5915aa3824823c105208d382667a817b0a3604942ae88d71c11481605d800f022233d40bd812511ae23f45d58bb5188e28cc13c80c1075534ce23184e30aaa2b5462c80bb240a0754007811119ea05ec09292cd11ae34ca902cc9d044a061c37987f716ee2e046238a3304ea03a405e80c1074e33d24b6c9cd12da273a73ac1d5057a003c088817a988708d4238847f08ca021c03a8081011201a4231802f240a310c994822926c639d45bb8b81188e31b46b3855d09c62b540cd8c5901de17fc9ae8274a6c708a423193631ceb1fdc3798225044e075415e930f1ce94d8e2aa802f16ee2e046238d6704f203bc93e532980d202240408075010e119423f8471046a310c2319205005e4ca428c855507e24d3428d8ad5033631642ff92cd01de4d845bb52cd8fe64b343fb5361988e31b413e935d8c6216140cf534d829e33d405c8105022247b2994c0690112020403a8087065e119423f8471046a310c231920500d2118c1f89329029e33d40828111001e4a9c0ea87bb044a4d7c05c86f30eaa3a4c3f78b811ace32c44f88e4ea65301a4231932926ba27c49af81d9269a1a5439686bb044d4d7e64e82250d6a1c8c34a534d9c9e07640eb8695081224b427f89d0a65301a4231934d26524d76276935b8aba2c0c9accd1d26af1f243f953298e7a27c4727932926a31bcc37a8701044a2d340eb8e3b15a94d3639e802f0f6a23943e493290fe61bd438085d116f62bb459f8a970bfe197a994c02f0fee2ddc5c08c6d1466359c2ae84e315aa369462c8b6d01de17fc09e86350c620ebc4478587117d310e2318e1126961a5412493290eaa310c1f8817b1a52068c64e93438522075c683532984920fc408a8293255a05ea902c02f0f021dfc708934b0d2a09243b582a6a347310c14982970346328469481d705a5310e794810f254d08d611a876b08c601a4044808100ea1194238808708fe310c708934b0d2a1cf49a491a3240a00bc3bc8115005e38449a586950e7a4d243e587f517022dec54c8d67167e4ca4293851d07ca2b540bd8c59169a04942ff85b70cc14ca62ae84e1052e08a49a182b6a347468c5d952058ed64d2c34a88fd022a4ca49028293052e068c2709351234b46942ae5205822a23f411487650c96160c3e587f517022dec54c8dff0baa196c15b82b326a206f49025329822a1dac3bf8d5905364ca40d18f8f072a23541eb423588c601a4044808100ea119423f8471010e310c708934b0d2a1cf411a934d26ab2dec9a9cd391c194d4629388ef269f0f5c0bd53498dea4d229a6d33f26921fda9a5c1a70e5a089a9a4c6f30e020894113868d034a068c5118e57017612cc9a3c00f03b61022703c4c30196377a153c1150547356414b4235805e310c03484631c0e0a8c3e087c7054e4d1c56a84b9046a157454b8b0315da347438087f6a68f31645a680bf019a1c042c287f718de18c2151c02f0fe62ddc5c08b7b18da359c59f93490aba14741518ad518b202fc9a35349805e12e456a8c59017e03149a3c0cd0c62173c33053458a561f343f98b7717022dd46368a991ace33fc2ae84b915aa395c5358c5917ce02fc0628237019a0ae431a81d10db627bc4f5888f13522642703ce07044a1bcc3fb8b8115321f341309343824a4d041f2811502f54d062938145056d39d60be890b02f538463918225044e35a60ee81df2675310e6b4802f0f02384401787811a1e118c64f8c429c2338443c08e74a67f1f1c37a87ee9ceb343c73a4d699a1e35a49a08e111ceb39d428e855515aa09dc6238b77267d39d6687933d09c62b5462c8e7517024cfe3fb87f30d8e1f045a64e75951a2a6413a80bd056e0ac43e087c71dad384668786870d121c0499f81d11cea1fdc56a8b77170231646238a9904ea384413b53419ad24d045c08b7b1532359c69c8dff11fa14ac687855d09c62b54535819b033e1a1c38086a903a2175432b82b4a6831fdc3f986c70e021f0471b4d698efa1dc49a0826f1c6e067c3e386f514ae1fd46d58b810a3a35a29a0c7710efa1e0c3c08d0f268214742aa8ad51b4a31645a68b6d0f8e1bd43fa8b7717022dec6238a991a7237fc13988fd11fe02f444788c3056620ac36c85d4a6831dc43be87830f02343c9a084e315aa36945a68b6d0f8e1bd43fa8b8116f62a6469c8dff056a23f447f86d9111e230c41585d4a6831dc43be855d15fa2bec5818c471bda347413993411dae1f1c37a87f4a6830ad415887c7017a315299fca6514da2b3c87284e30a3a4cf613b8d11988e344273ac4e30a3a157457e8b03188e347413b8e750fed4cee0d281a30e7f102400784b30176377a350c73f0d421a3299cc7cd18ae1bdc3f9876d0d194cde75181eca66b1a0c6c65333824e2a5a998cf4d05a54cbe2958ecea65b23f4995d11717694ca614b829b139e1d9c8594b1f963e23fa993c38f1bfa2ec2992c54307c215fa991c7c91aed4c860348c9ca63f24b44be531d98e6058a98dc1d9042e4c66653880ea62f25344e853158346083c96180b8a627) (ReplayFast.packedGroup 6 0x102c9b9817b01d204643c087b916ee2e045bd8c47153234e447f88bb13ea11b46878275193e0ad29b9c8ef029a4dca9b6c3e10a1204542bb817b19ea14fc477814d26d93c067808182a6eb1e04865537383521b92968c57b25a20b629b8cc5921cd4dbe5d488fc9f33100c22c8f989e733ce4794536d83461b929b5c5f901cd3926209840d1379340e2318087046a340c72450a38822343a724ce490112021c11a832f00d2118c1f690a2a6d32eac5d98c4718da347413a8637267e3c429aecd45267b2354897cf5918ad440667988fea1a344bc3f650a3993a16042bf8d7f085a1464265817b0812049429f907d91aa3ab61d78ceb99d623f2724c28d0112021c11a832f00d2118c01783f70b0215fc28c84cb1c9232741128d7f0d6a10b4379817b1a8a102409287cd0a7e239489b83af20fa2b247c38d1d1ce71dfc3f64e4988c6340a6bfcc9d044a1ad4216803103760a2a146c235065e118c14680690112021c64e82251afe1ad41f6901902d6407c83e8031226e05ea6bfca0310120224043806907da43440c190c91c1a234c0888125176a23bc5198d7e851b021c11a806908c60a34724880907da43440c18111020a451a724c0871a0535a61f090669a070fb42c085031bdd0a360448087046a01a42318227051a06a46818d689c47205472488129bdf16042bf84cb08b21022681c089010e08d40348463044e0a3401881a9034606f403a80811406280423684791a060fb4687817b024a1f6c7068e231769340e0eb8d4507da1cfe6308576851b0224043823500d2118c113807501020a340ec81d51a52003c39f81ad085a3ffc34a825305ae340c2b6810502f51cfe0ea800f03ae07642318d450812094416b8fff0d821cfc5008ae99c0a25f239fc46d08f21cfa146c087046a118c574828d081611e46f74e498dd6428a6f7ca011ad337bc22c84090996340a574c087046a118c21c846d1402318468143bf8dd61f9a146c089010e08d40348463044e0a342028403034a06b4218842d086a0efc34a81dd001e0fb42bb85511dc90efe0de808700ea01a434981eb00ba0efc5748d0387da1602574c3ed1d590efe1df8487140628041f6818302f619cc07487db1c1a1e2c45d8bab175231b47048b70890f16042bd855107c10efe4fd880f0ebe272a146c089010e08d40348463044e06f403a80811a06069c6b486950f264a9c146850d13f60a5c40a81771f0d0a360448069010201d40438235037a340c2318227034e35a434a92a70f261cf41468e4903b63ca40078e73052e02ec45d84e118b2288c47f8ae915aa2eac5d48bad090e26142988cf119fe3b8c4db89bb12b2255448a83bf0fb21a32724cdc5022a0a5a146c0870cfa0fdc50190d1051a2052681c463044e06ec34786910d2e1aec6818e490cfa280c40a4e49a20219cc3ed87e711a61e2c45d880f11fa28045d58ba919e233fc704928f136a25544f34e098df616dc4a18ae29bdf0fb42bf4d0393f6392211ac08700ea0204044806908c6119423f8471046a1ccc1128227037a061c6818e090d1e1a440d586bb035a1cfc6f789f31c931f9c4074def9a1e13b429580af1bde4cf457e81250f16311c339827301d205f239fc1d703aa1cfa12bc00f04ae0752704c08900d21ccc1138187010e089403a808126a239242018435035238249ae536783b21a529b2c97d0dde1a543ad8761101d4d7639989f312fa2154377894e9c134d7408c8e08a6bb13b49a8878b117623fc5d58c4719e24d244dd81d5001e02ec62c898515a94d46399802f0cfa27f47e78f4b10261d543db4e49811201a43998227037600c40c38087044a01d40408e0926a239243c588bb09da4d2498888fe9c93343c0de873313e64d7462c8ad50966138c28e840903be329c407855d0f7639229aec1bd01de17fc09d935d0f760acc54a8b3f11a619929aec9f3037a203c3b58275150637b429582b0a6a31ccc7ff81d903ae10242598ad518b203bc2ff9351263327cc98c53518f1622ec47f8635166f2cdc5d953499a1e09da7a5c73313e63c0c7a588129c1306f4399867302fa0494704933b268e343c6f75347a50a0764441533b8a5614a40a74e0993e61e847814def856237bc6584d038112021c231823500d211fc3998225044e06940d1808100ea11942388e1126961a5495387931f9e382408a8d02a54f093412793469f9f19f44fe88149a071ccc7398793052e1cf46814e738f2619cc406875d0c91340e68188bb054d340e27088ff17562ea46788cff054e341c0ed800f0176316454b8ad50a3a26144dd878515da1f646814c4392fa20dc49e423588c601a4044808100ea1194238823508fe38449a586950e7a4d243a58c429c13075c0ea933a8e974d545654235988608d42388465065e021c03a808100d21d2c3c08119240a235c47e8bb5176628cc68e8c4f21ca288c72b835f027a0eaa627c6f51f9d1d2e11a847108ca01d4040808900d2118c6278e09188e2ddc3f987f70e961bcc37a870126a208941138aed035207547398a969c13020403a846508e2313c1148c43046a0cbc043808900d2118c70484e315aa316405d935d0222003c95387bb26c7234c865535d810e01a49ae920587ae33d2704c2291c1209f40c382270de61fdc5c08d670aba146425f8ad526ba0f5c9a64e099c0e03a405f8c5915aa)) (q (ReplayFast.packedGroup 6 0x3b044c289450b0a395c0cc83468473244c48a89d3128633fc46c8e8913be39c411c8aeea3bb245c4b2489599fe27ac4f7889512be31dc48a925f24c23822696c3f71a5a142408a83950722241c4354b65930222d45b251dba70220744c08b658bfa23645b2486b830a060402b802d10d542460c1818101263ca277cc7111df1410e16789bb23ba26f2696c3f7205a142428c873907ee160422890d51a5a102429d88e507ee1604231802f0e7242443e5904309461c448b8504387ee1604231802f0e7242443e5904322e23be638680a91856061477c8182a2e31fb497a8b7516f233fc7718ec1122a2592696c73907ee160486a84630a3200bc84887cb11c2102c24c84970e221fc45c08b7b16ea2de40538dff19fe3b8c63b8d2d118a39f44f6913d928a476a696cc7718ca30ac0448e310bbe082c7608ffb11b234b286ac45107ee435420284970852154473b88211046312c63288871855435620484d71392273435c8837127542463b5877f12c227347c389d11db6135c2148451044212bc6284e7388f611bc0fc934892c31dfc3c0850c91c31ce44a0896110861ce41fb8e730de61c340548c2b0306061477c8e2519fe2384477814d006200d43764e25805e1e047124ef98e1a30ac05486f3005e3ca4087806100ba21bc8484e738e7200bc77c8b75179a41d473983f713f2499c7c350758f021fc277cc96119fe3be44fc8d6911c323849314ef9805e1dfc3f6873916f23b8c67f8e3311be27bc4f385370a62260c4ad8a350b7e2b8c154866692c31ce4017871112c227e43bf8ef892c31ce44b0802f0efe1c4477cc7cd0fe22dd45bc8ee319fe25043e6871111be39f44f385370a62260c56085bf26fd258639c871107ee142c3e588df1282286c5ba8b7919fe3b8c4f789e70a3225fc2bc89c908c625826a4c7111df2286a4b3c97f13911ce683a89ff07ee142c8b8802f07ee44f44ff8daf12ce1f2c83a93830fde2e0454c80a716f63524633937d0a321ce423184a5183a08248b391510966070486a8da48e73352428c83f713fe36bc3e5802f227a259c83a93830fde2dec9be8c671bfe2e0454c8739028a427415b8f110bbd1ce6285853f0a7610244978e4f1ba639dc39c8759104625f43d8868f129d4e0e38784a7243945c62538580a0eb259c01783f7227a1f2c4ff8daf20ea1c3c63387ef16f637fc9be8f1922e203dc0778a2327064e162c385dea70720744468cd2a70322f445a881ca2e30fdc4ff8daf0f9600bc89e896720ea1c3c63387ef16f637fc9be8f1916ee31b46238b75204e45c40178daf1866435a8b8cc470e1e16140c69187135e1ab286bc8bd116a332c7448aed045e2bbc4d4831ca0eb1f2c253936d0b021fcc6308b7519fe2dec59f8b81153214643e584390a7e051447282b90cce39f402885b70b7245c24b3c3f713fe259c253901e8ed325fc3b44b679d16069c621496787ee27fc6d7802f227a259c80788e51ffa14640a287cb0e1e319c3f98de317022dec5ba8a99167e33fc15b909d0cce199473e91770b7217fc2fd8b6692cf403c472857d028a3ff43e5850d21ae3e1c5828463094a3074253808909ae1c3c4e487ef12ea259c5c08b7b014e2cfc1048667037a41d289ec76b0efe1e0486b4d499b5e31f404483f713fe3ff46d787cb0e1e00bc3c087ef16f64df463e8b3f17022a640538b7722a235242bc8463183a459c104820b096607040e1818d227a395c6d290851a1e1a3486a813b1692276c3324d4987ee27fc6d787cb0e1e00bc7fe87810fde2dec9be8dff16ee311c2708cd31a921774619888d0b12161c78885b904f230e40778c58a6ff070c571537d9bfe4dee0398e46a027129c2c08e8b044e01646f7845903d610bc809536d894e15fa670cc4719c1428e13c90a304f9435686a813b152d4da60768160a6bb04cc0b350d18c36185a83ec53115a9350e0d990068ba31ccc6a18f02851b1c343bf89850f921fb45bb8b7b16ea33c46ff8cff059e26ec4dc85df0bba3c6445a8955122a187c2db8c3913d62d3425f8b48846b118c0348089010201d40438235051a340c2e8802f13f20fdc4ff877f08da1c3423c87c90fda2ddc5c08b7b16ea311c6368cf115322cfc67f907d26da43440cf8985137225544f585190a6215dc9bb9204833f36ac6d28a57152e17fc07786310b0a173c0cf8661018a09ea868c4e109ce15dc6d285190a862a5c687813b056d41f60178c9f91ca45dc6d28a97027a17fc33245d1846a021c1f68c9f1a060a340438235065e0204034935d02f604949bd88fd176a2ea45d98a331c6634741d5907d13ea1f243328667019e1744868507d993e0cbc0348087046a4d740bd828d08c641f43869368a6f7235c64f507d824a146483e53698aee142c2848e178f06385a9aecc9f1a060a340448087046a0cbc03a806908c603a49bb85770232045408881050f023e64007935d0de61c34112822713ea07540c388bb26d223fa9aec57726ba10142bb851911aa154447e81d5176a3274519843107524de61ae838ca6ef4ddc6304c9f8112021c11a806908c60f8464f9363a40a150c082934d0aee39d46bf4c9f88c601a40448087046a0a349b683e1193e15dc28587830f964d8a9bbc111020a35fc0ed800e993f118c0348089010e08d40408075051a340c9b683e10a3214fc29d87cd0812) (ReplayFast.packedGroup 6 0x1fcc62b87790eda1bdc576868d22460ae40b28167008603b4511505d89d62b527c2c4eb1bbd3a860768c589bd701e40798168815b08e409a80ac97d708a40fe8f850569195652e8ffa815b02b41f18beb0caa37ac63e89f920d208e4806905d211137ae32a80ad17d60f8c6f58fbf1d42128c28485769d4300bc3bf82390caa02b45f5900d18fa320c0428ea120c541765c088e925d540361f180e9242d37ae017823917d637ac3bf87cd25d239a26f5c0ad07c62fac32a850518fa125c01781a50aee1f3450a851917022a6415b82b9045206f414a8f051d1643446c64de397022a6415c4beb97d602b432a82391bd640343e583e320d200bc6f1850d1cb205846b98b7b14363d843fa500d847200bc4fc87cd1bc537ae05683e30caa08e40178069010641a44fc877f0f9a1fcc5c08a991bd52fae05683e30caa08e401787cb17d627e450a8b811532378c03480831bd74174074850907220dac11085770a3214fc8fd4de38efe39a25f5c0ad0f960f8c32a823920d22fac38b8dae97d702b41f1865520d208e404187cb20c20f8c41d8d9510c2334c8068dfd0792447c194848f0a1215e2056c655047200bc8a380e901da0fbc8f08f9b05ba02b48f5870f010a2fac9ae8a4f1ae612ac7408b7b267e1fbc3e085df066a0c0464a4beb815a47ac387823923c21f343f78b81047200bc8a391e1015a47ac38783ef0caa14240748f9b0f9a1fbc5ba8cff16f637fc0428de30a720e4407680f3014e2a6455782b9213a08f40df820b18b22fac4ff847b1bd62b525f5c02f18fa372c2ef888d115616142c38beb0af947ae056823923c21f2c90e91eb0fdd48763888daea3d72e044748c830ad7020c9ae40ad847200bc8a386550a1203a41f7839123c202b47b489f913fe1c342b54f699db616042288f68815b08e401791470caa1f3428480e923c21fbc5c088e9153240bc55789f913fe08a414b80ad0d0215aa81dc46b2075451e8f591469b77032c2618dbaa3d708e48f0c3ef06592b663b5877f0eda273456c897f178233428c1c32d0fe5451e3e6905b04713e5e54b8a691f2e074283ec53720f9448e0969332a1af2b648c150d5970223a409a8160a0eb09e413a84171971414601787810fe53e5e4728e0a9ed3134c2a843d981ea1e041ec4eb78e1a26fa74ac5890bbd3a46630836d0719009e117822b01ea3c445768027152d3896096806f02c134b621881ba99830dcc26f4ba58a162b9e2be838c91c30e9c19a835d1f41195611c8135005e03d4300c78102ca35cc5bd87b8890b1f043f94479845e2d32146c42508520e341ca89c901ae3ee211cc02f0e721f2c6968601047227e414684790e2241d45bc8ee3090a10e44a28537212627ac4bf8ae6890b00bc1fb87391a5a08e44fc8655051a11e43e5871120ea2e04053848522ce2ddc623878111c2138413e8279031608ac1168d0f00e64212470c02f0e7234b411c828d08f21f2c388907516f23b8c4704ae78e222b9a470c9f911c22b9e7b489c891c327e41fb8965122243ec3ac88e115ce136c75b4ae793f20fdc1c8838d02222b9c1a983f70b012b9e508858091c3208473b8405080e135c26d8579095e3eba32ac0e90a160e541c8857d09b622ac73b899d086620fc7cb457d93922734219883f23d5121601787cb0e7234b423c871120ea2de4771823913f20fdc6158c652246305448888a30a16272223cc23913f21ce41fb909b243a27e4228909321a90a3611c89f907ee118c90e42398e721f2c6968601005e1e04470823908c62e9483a8b7717022de46238a991dc60a34237847b08f24e0472b822d0a62139c13b81f1056911e60178cf108de11ec241904309ce395c6418479136a244c40e888d1b9511e627389831302269440e85871f5206341a3428d805e1f2c39c8d2d0c0208e42318ba520ea2dec6ff8b3f17022a645bb8cf118da2dd43c088e107ee15f41468e4908f2410c27084e70aee395c567851915ce41442428981046a4e1440e44798a6e11b421f8cc51c120ae460d81251d210a361fb87390f96238469686010472118c5d2802f20ea2ddc5c08a9916f62cfc2be8c6d188e2dd43c088bd116a4e04146843907f60ffc4a2853708da10fc63089ef198a382415c858124be049432a8585043a03a4318428d95d61e041468cc5090a1044206827704fa08ac07480f70c4e05ec511812519810a3623c82351cae139c14647b59cae4e022bec02f0f6a30ac0548185030622543958111024a23bc2be853911ca0adc4f6866504521da25d2c3f70de61c4438680a9185606140c18895844e08940698031228d180667f8e2484731ce43e588e11a5a2254017878107ee08e438886f70e1a1c0c0548e25030a060c07487f316ee311c6368cf121ae18d4744802f117a244c16789b509de4a3c08889450a6e47844774239805e1e0483a8b7716ea2de47718c7719e218049a48965005e245c48a8ec10472258a300ccf1005e4e0440e8981136a245430089df974a1a32300c60125512256017878118561ee43868b7716f62dd45bc8cf119fe3b8c63b8895270220748ed89810bfa23642f884b713ce26d49548943128a28d244acc7719fe33c49a489df1d2a22544f589450472395c27389b8912b26144e988949d2b13bc48b8e94a69314dc2988e5709de245c4dc926193ae257a4efc9ed13de)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc40de81c1012e088a9e6c66b06ba04cc1bd853305fe22b41d386490c8e2b24441879b0b4608fc38d800f056206f40e0809722213ee61ae836d06e204cc299840912660bfc1d38ac9047e3232499c3e7171916c63d089fb21f6273426d8409086624d4499839507aa3ee400580e50c92192c2d8866a9f47138421c93c50f4227ec9d78f3ba1f6273401d8fb900160394324864b0cd620f47d1403b93f61e844e690fb07220e4c1f38f8f001600ec32587631e754ebe1ea93af07214f1627384ef15a94ebe6fe836d08063efc1ea84070f4227ec8d3839521f62dcc41f8f8f127600ec34886190c953aee07880eb01ea03a49d793c5279a138475d83d3266640dc9e88409007e10e462c93cf27a7138c2748ad49d774f3413282710f964f547138ebaa79b1f2c9e6813327aa149c2ae8afb160637b49e953d5826603d401793c5275e1f2c07483e70a160e441ae88d50a720eb4564823f27a734749e982b6a79b03d49e293af01d20f4c9e681350a561574581823f1a3a09849e9c2670f714f46176851107294f3e1e993cd8a163e0a69ec7831a794f1607a802f0f961e0c9e290caa52b22c494a53cb916223d29e4c3d3063637946309036a78f0adc22282b2a22b223c88a53c581ea4f0e469802ea7830bbc1ad83bb071d4ebe3e580f5005e03c407593af0f064ed43f98b7b1a724edc511802f277223fc44788cf1039103e19c8335081e0baa9dcc8b711fd4ebe07580f101ea00bc3e593b911a64eba9dfc4710ac14ef63fa87f30dea43929dcc0f5005e234c07a802f0f9603c40758135277201b451188fd2736432c5da826721ca2a6436682b2a7771dac86553b98f9603a40b38e691496099c6f68aaf04c20adc1ea850b13ea146459d53b7825a01b473453b58f06432a9d9c4e10aba4ec65d78b00a75f23f49cd90cb176a1bdc87288e9144604b49d6c06d02cd4eae44f8368a753224487a868b1316001c5d08b131186205c2e153a7856e11140e853a582ce293c52984ab17660cd419c88ff081e20b417553a389c240da91bca4f1d021772703c3af075a0bfc1808e070b5248dc15853a184fa09e4117822b045a2bb40cc81971b4a333429983aea73f234c3ed86669c6f1aa40118e36a73b09e415882730f0e3b5c0008e36a34316e48d0539b9eb21fd2089c1130cde2e7269bc70f0112120c1058d370fe9211636988451d094d9e16b82d904924d9a9ccc6f70fd94e5e15f8b0505294e5676c8200a72703d42768ecea68708349a1539192861b544f7538f857a47329c6c77f1ab14e2e1f58faaa71311f42b041b180123ec45828d59052e0a6c12481b10d294e1e240855ea7070fd46cb4d259a4a158a829c2bd05213fde7fb9052a6ff4dfc40687930d294dfe3cf880c999f333c4dd487d90fa2bf29bec7931e494d1673389f692c31e043b5896105354bae7718afea29333bc8a45051815a00bc15b934505712b660568ad91bda2bec89d80ad043a1f3456c8ded15f62dd48288a951ae60044005802f03464df42b1855f0aba28543f992eb08ca11c4270876b02ca4cfc0748da5053212cc7db89cca6fb068c0048f290fe61dac77d829a9f7b20fc7de534988e213a42ad4ad9805e02b400887cd15b2098415c93452692157c2ae856308c61194238847d09c24ba43c08d0f0fe60fc4088804f1702452451988e5075d4d2611487cd005e2c0c68e87f50fe61dac3c08dc3215b002479490aca68b4d145c088e91ace4cfc2af855d08ca11c425c8da4a68b1fd43f986cd0ef21db45a68aed267e35cc580855f0aba119423884b915a94cfe0b2816701da497e0368a969b2700bc05687cd0ac62c045818d731a3a05940b387f501da01b43818a2326712b663e680ad002200bc56c925f1b26158c09681271606288c68e93390ef21fca6c9c1250f9a02b40058009005e21fc2b18b031a3a1fd43f9870d0f0230ac6c9525f95b21f34056925f25d54cce27f9034a5d71f340058009005e28543fa87f30de61dac3bc876d0f02068c975887f1e520a6c6cd8ca0a5d700448918aed0dea36ba92fc01117022dd46b38cff0abe1574231846508e2138492f92e922462f1c6d284b909760ad44f586db19a14ba60d1800b001221fc79486e505360a4420392a98eb6097292fc01109c62b540a0813b18b1364e794817c95b302b423e821d24be157c5818d1d15f633fc3e68ad91afa36ba56cc7cd005e138456c82b5097203143fa87f30eda1e046c94ad9838607043e6802f14361fd43f9870515b1497e056847d0f9a48763878d1ea42f359c2af51fb8382070c6f3cacf1bcd47ae27084ed23c304541c84e4780ea391a844c65f0cca01342e1506192522d3441788290bf618ba77cc8211bfa3ed41c6811105f524261b58408843b2424056821d0a56158c5818d1d0f9a418401787f30fea1e0477c407d86720ccc03e82ea9a9b013c19c421d805e27c43bf87cd1a9a1f34056852b005e27c43bf9061015e157c2ae846508e211f427084e507e204543f98b81153242241309341024a08748a3cfad10fd422656a8a81005e1dfc0568229052e0a4435d87af0e7a0904001800526894186056802f20c227c43bf852b0f9a1fcc5c088e91532359c6f5855f0aba1194238847d09ca369489182611cd201b49a25061805e02b423f852b0f9a157c57d8b01160637b46b98d1d1bd6) (ReplayFast.packedGroup 6 0x33c468a8add026a254c3e98b8915da0b9c54b88b113024a5403589b704da080c4ac820092a703d407580f1038e03a475d803b1b8e2b7411f8c01152634545488cf1005e4f9c3088ad117122bb41738a971162231c4c0929500d6279c4db826d12a6080a56eca931a2a2a446788c47153200bc3c48915031a1c2c8b28add04ee22dc2cc82030382165a2ccc08500d635042cc45978406454c0df8d0e85cf2a4c68a8b89169a352c5768abd16122a5c1b3806b0a660b9c56a847b24250b9e54f8a931a2a08fc01783fb0a6e2514237844f06220b9c8428c390e2622dc489859716a92b4611f8c01152233c4017803b0d12260c3bb92e3252a49049e18ec10a6e3b044f390f70a62250403581bf15a14fc607a80e91d7600ec30893e70fd14fbe0df82b8a7db2fc4863cd3911f52b4640e8c391cae2d3423d818b045e2a12299c531045a14cc5684b0d922a2c3486353eb8fae16dc78a4dc7a7ce3aec1114acd9b8e1762150c2a1037e2e243bb8acca7d3280453d8882a7cf03d401780f101d62e3646a853902661f6c4e98e531d5a01145da8ba916d22a645198e33157214b45c6430f875a0ebc1b48ab916d60c3c5b44bdb97b2300c76087d3169a3afc54f89e905d226844c28bdb08de25729f2c7d903864f8e4f7925d05714f863bb82670f122e241584a8fa2ca2a3a9efc8a70fc54f7655d8da4a7b72a9418a49d585620ae4117822d158228d44ea53d994a64f365d98e52a4a3494479dcba91ca500ee3d089fb0a163cec01d525f837e484e0c58200a0232ed44748d569f47021c6ab461181ea00bc7d181c701e203ac9e68bab176a2ea46788a99156a33fc9ec881911622604463916522da26dc48b901112862554576925f0c2140464f389e90fb2484a308c33906760bac54d86111316352c298812d009e40429ecd3cd176a23a46ab93cd175233fc7198bab19e203d40178fa3038e03c4075815d00da4f0c3ed866521ee43d445b916ca7af22c446388f6a7ab12ac7718339254225729e6c0f5278f383401753af903a4e9646688fca46b168c05185f69fb3318428185711a02077c7ec5213969a41f288ec2eb154220727d1c0f5005e3aec7d190db810e274a7d1ca010cd649e459dc02f13a7234c2d8cf711aad103e1ea836b07150c2e5838ccd1536103a184c8b11c1d088e500901c838f3aec07a80f101d209c4132826b0446274c7d184e1061600ec27384ef005e06fc035812d0b62280424181c7040236ac6d28a7514de2a6c69c8ab11bda0c2415882b313ca23da2d8c4e1061600ec1ea81bf00d604b42d882b10566146429885370fb2278c3e9857908c6080453b8bd716763ee651a895c80774ebc01d4e3987aa2cea2d8c06b025a38e201dc5b100750c2e017806b025a0c2c7dc50cda46a0ac27dcc1bf00d604b42b58a4b149e37b468a820108c60ac4270911c9f47088c07480f501e23aec138826513a606fc035812d007e13847d18fb902cd0c2e0df89fb140213bc29c88d505622a54549823f158e345460083af0402080c185870b12ae1bfc94789e89f73292c6f6853905613e8e1f39036991b2e3c0b349d3807e13844e983e7206e0f9c2518577005e3ee46468e4380de2f7a646c7311b1a089422c8551145b134c1c849d3825a1384017806d13a6406c46b830126ba292c5278d5109560ebc28c857b08c60ce24e9c06d025a138401789fb1402139c27781c71b56395c6d28a9b1612274c1ae8a2d152a32347dc8301075628cc5628bb509560c2447b4c8d87aa0dac11085770a323232516c06d007e00bc6b98d39156235ec3358731061223dc46388cd11aa20741b68dfd104e003c0fe88250b46215c2fb4309916e22c420783091995274e0178a0113f601b40968a2d152a274c55888b70722103c18083d4945b04b40368a2d005e0ac402793a490a325044284a2d8a7228b24e9c02f15222a545498cf11ae634e47718d7b11ee231c46688d519960f54489838b136a0b744e9883512b61a6c2cb41c7838e0c142368537128a113c299c23f0561088e13284e11d7603d407880eb01d22da462c8ab9044600ec27393c50a6628b2367c3d509460bb47df85768a67138401d81330a663ee47218ac91aa22b1c11f8ba917fe0ac422686cf135227a2721c533074e0eb4224844b06d20ac444e823f180227a244cc3e707210e9e1d383af11320da25c6c13311ae3dfc9d583ac945b0f541c8422381d203d475d80eb01e231647d18a2304d6099427085b104464f12367c8f7005d0bde41882ea844716c40178223145a390c36783d51bfa0dac80d83950812280416e82ed05ee11b404388250676210c2558bad277223f447f888f10391b3e1ae81330a663ee46e7808707ce2e3436785769f73235c0174e43810a07047dc81330a66390c9ae4fb9810a0f541b5839508120b7486d82ec945b118c51680850382080453a8d7326ba0f541b58395084a1022516c4a30442129c043836b26ba484c85042239f720d74111840906d6134c0998533219a0e541f382ff074e2b2411f82b1278e06f40e087bb0e6207f4516857504494336299835d05ba0df42bb8463279a128c17f83a7219a0cca9e6c533005e07041588a95158e0bd646b83ac8447101449993cd07aa0e5416e82f508621094007822327aa020c86dc46b0402436c53a53d5812e1cc411342238382)) (q (ReplayFast.packedGroup 6 0xa8c26c8bd701c2273c14d894d10420dec1ea83d313ab14ac5428562854703a40e382a292d72d04333483f890202143898e188533071c6ac80e90f5a25ac14c883f1f8a0e4a41fc7ad1ab22e844ea89ce8bd320fc4a642998532071c3d680e917b62f8c12e80e30bd12fe60ef822497c70a640e387ad01d21d942f44bdb838e1eb46ac8a7781d20a5a14cc96b038e1eb46ac80e914ee2f6c3258be30532273c454876313392f8e07481c70f5a2f6c3258a771ab20e4c0728be3052d10ce033800e853310cc41f893b129a1a4414c80e304b92f8e3b2825c97b725ac0e387ad1ab203a45ed883d1ef92f6e0e387ad1ab203a45ed83931fd62e5a5edc1c70f5a35644e78a7701d20a5c5ebc0e11f6d29de07481c70f5a356414b896b038e1eb46ac80e909ba13644e7839313ab20fc7be496b838e1eb46ac80e914ee27545eb896b139d2f5e07481c714ee27544f987ad1ab22f5c5ed88a90d0a19225edc1c701d23d3c14b4bd781d2071c5d0c7ad1ab22db626e829693ab1eb46ac8e4f193627344e8892d17422db44ea8bb0974322a4455864b172e0e4a4eac4db09ba0e4c4ea829896db1eb44e889cd1e9e267414c87630c9600e48754b5593da2cae5d78bfe94ef071c3d68d5901d204d44698a770fb627d44e6897f16aa146429c8e3894ef071c46981350a5629dc4f987cd16da2e342cb80c311361d343078b2f165629245f180ff1322004c25d8d88971b38cc9b74b6d8a5604d44698b5593da300c5ff88e915322cfc69c8167056e0ae49cf859711f6004c05f8043275129de0e380e90f5a35644e68873115217a632485e90c95275601b82fa86cf16ec2dc9214838f0d9c07a81c701e203ac0748a7713a92b8e1c7839506d6145a53bc02f171a00bc53b83d317623ed456ec4e115a714ac568c55d150b4d4c5804a77a1b600ba538c4e117f1289e4108823110927561b380f5005e071c75d80f101d603a46d68873111a27543d08a27160235cc69c8d5711fa4ee40368a6f919e383a4eac02f13aa38cc5d48e0c944f02bc3d049d58cd600bc32485f90b2f234c2cb4953996220ce68d88fa8c2b4ac4307436781d203d475d81c701d603c41b38b011a724f1a308c98b147202321b3c3670c222a5c01f86150a56157a30ac47f015e19ac3d08eb30c92168c00786150fc5170647e802e8b3314742918da48b2f1f6c7bf4367805e0d9c24080850e26165c5938bb517b243c42ee88fd11fe25944158847111e46b21b3c02f06ce16642cb8b27176a23f447f888f0b8204b40b38d73160218445b688c310561dde2dd85d88dbb0bbc2994611a4162b4c90345c1911e262c0038a9717422994461882b0bb2177c38386fb15da04d46ab8657045e292c6f693a70565165e4748d6702ce04b48918c590b2d16660378c59152e4f1c5da8d670b2f481c90593d28a670f4c9e8933308123794248835a86cf00bc276852b015e2c0469c88fd11fe4f5c46688b718723164096806f1b110c4669c8c5911fa23fc45b90e6838f3aec07a802f01d200ec30883e727ce4f246e393f1038e0ba4188856706ce0bc4210c3830792214c12f436789464f241f3835b12a20db4631431189460f9c367838b244a0d6a150c79b05410ba625193c907ce19ac6c6873106b63e0c112822705de31840ef8d2d0d7e0b9e4418eb28543220c4028fd884cf1ddc3c48b4c838f371c07880eb0542250c3ec86ff0386071c62c812d00d6099c54982b9056614dc11e859714de170457142678b821b720e3c2a11b8e1bfc75d87d9128603d4074803b038e2a4c11f8ee31802258c23d844f20fa46020e3c2a10386371c37f8ebb0fb203d4074803b038e099c13682b3056a0574298907d089e245c70c41c78542070c6e386ff1d761f6434580f5005e03a401d81c706ce08f4116844f040a29c453b8cf117ae4a548b442a19d7603d401780e90076371c9f38611038e03c407582e705421a243c48915031a1c2c1888a9f0a6606fc0e08421252a26e44de8985116e113c56a82e914562f3c8b444218e1606345fa8bf3151a029c5708277045a343c2cb844f084220cc2cc45338e1606343c4853300d6254c5fa8a8d014e39cc10249538e16245401789b9137a261445b844f0b32499410245338e1606343c4820314e2311c13b822d089e39aa188c70b031a24543c483e718b200fc096806b037e080c5388a7719e22f5c81b8c61087249544ea42a185ce03c407583110fa608bc1508c59025a06fc15942a181d203d475d803b0622260c11787d312a60b9c6e381c701e203ac1b381c1026a0adc298907d0542245c5458bf313710d9e6e381c7056a0acc298907d02ba113c0c58a848623254c1738ebb1b8e4f9c07480f5007618440e3802f01e203ac5c48b4d15da448c54b806b15a20c445fa8a8d014e09dc100822d089d0c465768a97169a2af454f8b89252a0d9c299844f040229dc188853720fa297c51a88b705d2289a568c23d031641f4158444f88de11ec56a4311814e29dc94a8ad114be26f44dd894508de113c489831107992b4645b8c39119a2f6a4a9c2e71d7603d401780e90076371c30881c701e203ac3bb826704da2e245a68aed153e448c54b93e1056601ac29b89dd0a6241f451a847b040229c46788a2b136e22dc17442e79d7603d401780e90076371c9f38611038e03c40758a911526) (ReplayFast.packedGroup 6 0x37b429c87db11ca30d47bf8667056e373c1d785ff0bf616ec2dc84c308923f82013c02f038e05845258e330cce16dc2dd822b192a293c7408a4d038232642ef87091d7a009c5c48b4d05ca2b52702c78b04f9364e1f7850b18ca229c4518ae68fcf1f6c3f34d478d4e1a6c4ad47e783ce1f9c09981c702ca292c6f68539056e08ac29682b919fe38cc6a8802f11ca3dfc3338daf075a0ebc55785fd00a2213c7214d3397ce2642300c1c703ce00bc09986008fcf079c29c81330fce02b43e68e051a66364c0b28d91149635cc6f68b0116f6414415c855f18ae000421f86cd08e2351a6c9ce050fce079c0178539026603cc6c98dae9e7703a41f58d59065a354e1c887f306ba354a3f3c1e70fce320a721c5c316262ade55b83689c0f3cec01747e791ca1f6c0f38c91005e14e472180690106303c6d78e071406205440987930f3e1f9c71186e71e77087c2fb81a310de16ca721c13326ba373c5258bf91bda354471982b7057244a41d78f7f0cce130c18185fb0db23cca703c8e50fb614e4099856308fe34cc57d8e631bda354467f806d00f20adc15c83ad155e032c7cb4e0583ce320a699c56b08fa36c25efc225044e069c0d1869503ba003a557c9430fb227ba520c945087a258a0f3c539026623540f3834c926f1e241a34899a16643ca0f3c89903ce2abc46a8133126e390c47e898b176a29044748165038e03fa49bcbdf096e130c1fe8d3311322abc49b88d50a7204cc7028f3b0a7237b46a882b70fb2381a702c73102663634702935d149635cc6f68b01056215740de84a3044938163088045008643325efc8d50a7204cc7568d331132057c55788d50a7204cc5ef804516d2001c53e8a6511fa2ed45d488e9153233fc0b281c71c0a4e448bd4f7d834e089a76fcbb511f938161588f7d057134ce6998d511e7534ce44c8aaf1a6624dc0f381330a7223541d793cd14a608fc70281649ccb142414b4e118e162d32702c0e9038e1e8c2848e2b052e013c11482b09a6714e40af93871a0334cc5804ceb889e30e4186884d15aa245c4ae4a7b8f4227ec87d4899826603041a5c8d51695079e46a81331696057c557893711aa14e409981c701da0d2c0f388fb176a2ea44748a99146633fc9ae83af008a31645b48007157a29f453283ad11320ffc26284c313d227b415886d303a122661b4889d13d227b4369844b0fa6074412082b083cf071c45d87a503cd0d2e0af88d50a7204cc1a6834b27624e1a1a6cceb07590d2e1ae81c701d223542848f710ad622620afc15f1ca62ed4474856b26ba02146d6432f810636b20afc15f038e23540998b4a82bf2abc49b88d50a7204cc76f8e6502be1e8c3c988bb0d2a23ec5da88e91466359c1d7834b14020cbc53d8dc48697059c2ae855f00d201142758463087a3842197c32f034a14e446a893702be1e8c76f88bb11f62ea467f8e650e6628042538c43127e1f6c4f7432f926e057c3d18edf11aa22ec47d8bb511d204cc0b288d5026614e449b815f0f463b7c45d88fb176a28cc1d78ba919fe359c54c88e91cca1e4c34a80e901da0a44114834b02ce15742af82b1008a13ac272832f087a322a1a5ca01094e34042bd84d50aa1057e49b87330a7204cc7f5834b053603a40af434b9fd614e449b8edf1cca1ccc55788d5034a0d2c50084a7101e310c2bd86e908b638121a5c34b034606940998afb1496157c0b2935d08c603a40348225052e4a9c34a8ba103ba1024125800e869704cc6f68d51075a0ebc1ae834b11f62ed44748d6702ca4d742af855d01820114206843d09ca377a1a5c1331176048414b8391072608a41fc834b05620d349394feb8a723b7c55788d502661384284855d1b22362457d8b011aa234e41d683af11f6030402288bb1c55399639981330f3e069c7f580e905360a4c2708229099e3a6c74581bd1cca14227f5c1a70f3e1ccc099815f09c23644284415f85360a5411480d503da118c253855f15f62c046f68d730562057c0de8069043d3f660748d5905353b7e49b87a50e6627cc40787bb0a7204cc7e28feb0d2a3f643758edf02ca4d740748069044a118c74d855f0a022bec14b8ded1e7d3b7e46a853902663b7a7f5c9370f4a1ccc4f9880f0ebe24dc3d292de9fb3129c3d28f030d2a1bac9af85f50d06048401d4fc58d1e41c256bc8fb15ae058a59bc8fb166e18da7c1c8570b953df63e982409dbf292c6b98d5116020eb41d7855f0aba10f420684b715e736ac5794ebb927e27a2739d0c717fd38e611787d3056d38664a193e49b8f10f42248200832f065c3c38274955f23546e3493791aa2abc49b8dc79ee23506099816500264d72557c7cd11aa14e40998bf9075a2b24529823f02ca02fc5574bf98182032c76f8164926f04cc29c88d50f9a2fe45ed89370602001c53288fd27362ed44748a990ad60ae465ec6cd03a12fe646a853902663ab249bc7cd11aa14e4099893717b646c4022804f26ba2f8e65e82b897b7112c22493e2926f213447e89ef067b33fc5d442a389b2038412e41e78546071c6ac80e9052e0a6c21885e9006e27444e784dd17ae0e440f3833d05f620847a7433d941a0f9a0f3c4dd1f6e003421884090ece00dc4fd8f4f1042208c17d834b07a60d3419e854d17421a3c0d381e7126e11825d0c1b90d2a305c5fc42a3838e35640748e590726))) (q (q (ReplayFast.packedGroup 6 0x3efc25385810996154422d8def202625f441b86c1127a3f8c7c345d1894e08e433e8733102a17444e2897c890f100c20284a7212627d424354018dfa2d329ffc929169a2ef29fec76d0bf618d246ec5fd11ba19921cfc39f073a19929fdc58523414fe623293f78a42155a9fac27d04f2090c6598a7d03322b6a9f9c4cb0a2210226b7cd6f0ab94fc62338da4a74f4e9c2af53e791ae1eec86553e586da04341c753e39a36155a9f0c8d70b6e1f0c3334d5f85fe11ac6af903aa79b23fc67287f4a753214c41253a781121c3c32bcaff16022c0c7408d391a3a177447e86570fe94e766b587f4a6df0fc433e8c6490b321641ad535385da100c202850307ce0d6c42c825f065620840068f64a56349cc90a8c170d2a089c11281ab03ae095c1288408a4e748541248f7ca4cb34042af46158c2a0d6a92cca232701490607a81649efb305c7be8694a45327ec3f5522589d248a290ac1d90e3e08928f6cbf90529471e47e91bf9a36157a8d6c227044a06a48f651839d260b6416b81d7237d4606234924c8d3f05940b480410d3d45ee54c88e9025a059c02182b8a1e70cf44f64a13815a284a86ac7410e9e09d2866c9e71282250c2e1460b952e182c6655083825a01ac0b05019810a2e42791c81d1d9b251472b4c4980120034091490d8f061fca050c723238d009e01380a08f8f439c47e46cf8dee1f1c3fa44858ede121230ac8590655028625183db2032028430a806912a20db462490cd0d9e0f6c2848c610ace1e0c6f287b9078e2e04092890c989318546c6806901421c3462485090a16435461b4c498c2a25441b683db0d9d185605084a3203243ac1ed82e90c2a10846f2834318c20ee42bb46158946406405083db219a25dc5d882271bfa061c30a86cf8d9e0e3230ac4e10a121e0c62487b885d336b4251901907b60ba42bb86cf07720d6a174ca050a150286251901921d60f6c86d80a10c2a3c8c76683db09464f24174835b07121b3a791c0a10946406487583db21b618543988227030e3b344fd88bb0f163c8c2bb84e118c209f46f28a8906b634e41c188f5118a0f22791c4a320323efc2b3887b97721f8a30ac4a3203227ec1ed84212792379445d8c6121061b3c1dcc3b9071910861ed84a306b60bb417886cf1f7e1082050c4a3203227ec1ed90eb00d236344a880a101760db47918da90aee13846308de510f60f1c462812502c21f6c5268a4b14a6311c7198bb3063a199c2cb88f50b7222dc45888bb0c293c8e4a8836d07b63efc2b38f22a1d702b450150db94021ccc2c0857f202610b47df50cd93ea419a863c25d05213a461ea850909461b3c2bb853f1f7e30247488950a107406c50183d50aee118c2518221010e0dac47f8bb511d22ad40b18339024a0bf41e3505187aa1424828507187aa14243d1812120a30a5c9608fbf0aee088426c83909d9b1cc4766502f800e31645898c390b86244c4a186c912b53fae07992589fc3234c3ed89410b7e27bc28c85370a6236a42318fb89d9b128c6048fbf1b513af62fb88390b65284e5018a129ccb092c1484da98a120f542bb4c3581d239925fcc7930f3e1a525a2cd6f0ac529e64c089e8942732447668a1294cf119456a4a1387c631924ecc1d114ce29f24b5c4710aad1f9e37988128fb311dc170833a861f1f9c013808703ce00bc0998167149638cc6a88ded149e14e43ed88e5186a44a47bf8667056e373c4b58e0b0bf617f42db84c3192a0da455c8a6715b610045b481d103220b7c0798a1285cb046c7ee40278fce009c037807b03ce00bc29c813305ca02b43e6830f0fb22e044748a991ace059415b82b90abe03b425c840d087e377a3ecc2e50f9a079c3f387f50e1a31f2187c55d160634741f5918285cb1f6c013830f05ca1f9c037807b03ce00bc29c813311ca25ac62c87d9157a2a5459f8ac71efe0eb42fe84b706d125ae0998bf901da36a2187c2e5004e14e4099830f0fb623944b58165149637b46a882b70fb2032c1d6496b91ca1f6c17287e7004e01bc042807b03ce00bc29c813301da1f6454a8ded1ae62cfc5638afb205e199c1d785570b7210f48d847d98fce01bc03d8a9714fe29a447287db010a079c0178539026630d415b87d904821a2c2fd81d11efe112453c8b428fb30ffc26181d1075a16dc4b58ac8861f1f9c037808500f6079c0178539026627f44fb8a031b2215740768afd15f62a5c6788ded1aa233fc5a287d90fa62bb43c28915059e26f44dc88b513b226141874b45952e29fc5348c59157a14e415b82b90c020e9c12084490d160742300c3ff07fa486a172c7e7004e01bc03d85390266071c0b28a4b1bda354471987db056e0ae41158c591556239433383af0b72112418a402783ce00bc3f3853902660b940e3860102ce29345258a4f188e37b46a88e811c72009c1ff83fd045a14b415887d9168a4e7427084e314060fd484a4b45805e06fc75e8b450bbe1c4c63e4b458b0e325464488db168919d63c3818d04e9009e099853905ca079c3f38167149637b471c8d510fb6239461a82b7075e009c22487e70266059c5258e331aa237b429c87db11ca30d433383af00a216e418a85b70ce93e5e38485de9d7b2d343849082846f08dc3a2874f18b216243184e438e0e177a3a8c75113d9326642785d885cb079c01787e70266059c5258e331aa2) (ReplayFast.packedGroup 6 0x494694848928061ccc112805d001e037c29387db11aa21a45d8839724a10cae1c284a9198a0fa4004811105de21641ad82fd0656115c22e88d51faa05ec4bb81250afe14a47564385895233141f4838502f64f04477438589524d8c66283e901d2046408281150222003c477831b207e0d6c63c8dad17620e1477588d3114619fc3998227030e34b435d86c1139e47ac3c588bb04fa4c4447a5363895233141f4823926c518560ea81d718c215dc6a282ed0c29516611c8f50a8af27cc399897d044e24bc49681baa51327344e8899325114fce42586d71d093c4e45c8f12a5af115c1a193f3071931e61ad82ef071231e286ac8fd176a2ea46b38cff0aba27b42708f469ce7235473992628c07395c6d2868d21aa180c96b545587c20602a12d4250415514e386870f2805472e8e587f4a8a31c240c6820aa797232c9e5544f92520bac5508bbea89b2c84a25c8211046097aa24c71322d1511e42c825e8927124c6838394a88b1c349cd54438d5e30e2a20c6af0fe9506e08c941aa87f014c02683aea87b14a4658543b87da0602a1cc4a726bd50de386870f094e07549af53a1875e0eb41818ccd199603049d0511d862e289440e402186720cec181841b00424472a1ac70f2735304e3c18c12a86723dc68d80aea86323f42ea942f964a2ecaa16c527196150ae68a81bd040950a623e93891a2f345c1055427841250960538bb49a17120c68588f6a83b2a6415a5417880e0fb46308371071535860df8d608bc31784323540b856a098c102534fa76239824c7c189131d2f465e889eea5274a4c6d246e5993a1b9422e835a95d7157ca05855c92db043c04d81a3215a0a6c11484cf1d36327411381bd0de631141594489a84a1f34a01852b11a650b4a13896d282a1e04337941d282e2d0c7198b3f1ace2dd45ff855d0abe4ef473e840d08822bac244496da85a509c4b694030a564d3c337941d285612a409288ef28524ba4270935aa69f50b4a13942512da22ec33f83d7266635649a78e9b25d223baa16c11511a650543c08118a69f02a44b6934ea85750741ee8cc52842060c33f8116a83b234ca0e542991a650943e68b8d0cca199c44886230e82045ca13866f28521c049cd54298b6e46846a588b716de1e32a0bc8d30f9a1df43b8942b0cca50a4115941704c150ae46987cd0a5604eca14865f0b6e2d3447e8bb51752359c67f855d0abe39f422093d2a85322443078b2915b61bd49cd542792da509c1ee8cc50309509e4699403283b23f446987cd0a562ed45d48bb31ace33fc68e855d0abe39f44f687b90fea1034232941ca84b500ca11c7cd0a56234c9ce88fb176a2ea45d98d6719fe34742ae855f1cfa27b43dc840d08825076365874309765072a10c3dd283f33140bd4bdb9a761ee24b6d403280a25b45ed88d50f9a50543b58781028a04645c68db6a8370fa40bf54158f9a432a5edc8d50f9a432c46a87cd0a561df43b887810cde05145c6866727c216e42dd8aed15523ab45ed831492db501466284a911aa1f34a01852b282a25b411281bd2835507634c8a1ca83723543e694198a56121ca0bcbaf15295056a028cc511aa1f34a018a0b1886504e379939aa8230fa40c24c4389524d2c604822518861bbc22f8869129d25b637987230fea2c145c08b751ace33fc2ae89ed09c225fc4b65407a472157c9a484e3280d503e18182ff128d50362768abf06d20eb41d4813f06060bfc51190d91cae065416f892308e228aaa05c4e509d6501aa04c88d10e5501646a87cd280614aca028e53176a2ea46b38cff2472157c4f6840d0976501e2328e56a80b2354a01852b11fa2d8c46a87cd17522ecc67f8d1d13da1ee43fa940513de1a643658718a80b432c9cd86990e861bd4346540387da08e29bbd1d50d1a1c043f6517f827e0c0475650139ad628527afc8d5273534f68bf89ec8ba323548654487828a0ae21a7c97d0d82310a192c6f318ad08e6253834f0472140c2c04239869e129c19285d104720d3c2438403080a129c2a8937302f63d7c1a78a010f9a08e42438d3d0ba20d3c25381a512ee089a2e8c239069e121c2058403080a129c0348cc5015221fc2e8901314021f3447f8bb517522ecc55a8cff1a3a243451b81031c3e14643b587ed0dea1c044698e7d13da4a3c22584410671404e11c84a7069e1014201848710fe17449b68581085a141480986f30e66436e3c18d5a84730d3c2018405094e08e450190db0aa24db22e8c5d10472280c8fccc610b01174645d8c610aee15447ca434f894e17448758a0113ea1f341a785770a124d544864f33a6ee06126f7cb2d1791378e2308a0f078e252445388ea927b0bf4230434f8ba227d450090eb094e14647df8567069e1cd40548225037a116420484b309a636b449e8ce5917604641c8493d91aa1f3449e88fb19ca243249ec14511aa23ec5da8ba9153228cc7198cff05760ebc894939f0cca27bc066874f06061b5c799434f8ba243ac7df88d50a3228043e689f5069e23f45da8ba9176628cc7198cff1a3a27bc4f68983028a382c6f787010ef61fb21a7c5d11f7e25dc50085670a321f344fa84a7198a08940de84590812134c0a2834f1bc624321a7c115069d1746253936d0b023efc265855108b6174446a893d0de644bc3994def828a4f848fc8eac938b0514332493da6da)) (q (ReplayFast.packedGroup 6 0x334c48188e11bfa14ac56c88ef06de25c422b854b080a132c77c48e198560fc410e802f0f021fcc5bd8dff1702359c5198ab50a4e24840a28db30aba119468184e127a623847738a6b06020742173c52b18ca334c462888d189627b49a087ef287a0b9a490c7cb1c4e121e293848686ff076c3998225044e0dfc7e786bb26a10dfe3998227030e08940de80392806076c1bf8f4b09da14ac0578afd15f6311c6f6892101d2381408c492182fa0494611437f865600e4a018733044a06f40ed86790ce614ac46987db06fe23f440d85fd176a2ea46b38e3319fe157ca03865f13de11945e585b7128d0dfe29588d30fb623f45da8ba91532359c67f82b51962501c4f682e7845e08b4699403986560dfc399822503aa411c39682e70072289c33c403990461ccc11281d5044e48540be85cb1a5200e451385f68e5b0fc433e818485cf0dfc3998227044a0754823887303b6485490282e71086075c19588d50e5a19cc4908d2902f60fb429488fd175233fc42c9457263224fc3dd89ee90b314a446a88fd176a28cc8948bab19e231b43c588bb09da409c4dd80f7130a2162490c8730e660cac0058011035606a401b8fff081212cc98c8b2107da216629488d511fa2eac5da8c6d19e228cc6b391290a5213b43c588bb106e15644de9027124211940778dde8e5b0cac0ea9047240a23540eb8733219232b40be83ed09da049469482cb267623f47568011035606a44068bab176a0bfc180885908121dac6368cf1146622ec41b84b3075a26f481389211b4a030454b42e783aa411c0eb8733065620944a7872d140227f417389f290b319cc9a342e7904e20e441b867305cd20de27688d50a521e2c45d88ff17562ed46788a331ace4a544dd8559130a11942388da520ae2aec75683a9018e0da2396c83712f90dfe0ed88591a52354c39681d5001e04140bd83ed240a0fc446b81d7081209441b880e703b21f24778852909da25b41bf86130b7a089c34a86c121a9354e42c8d290f92354c1138c9d0de607540078105240a05ec472939b07e1354e201840510b234a40ed8431085a10d48c9914d044a46b40ec810522ae354c12982d70ebe1d544e7514d8f921bcc391821105a2354c08c8781234a234c8a651a587e247a44f885491e4239da8c9c42d0862061c3e48403080a216469481db0f06464c00791ad03aa1bcc3ff8d530fda03a408c8b7716f6311c69c8cbf07e22e84276827ca3270414772817b07e20fb42768ef0a2af028434a9053835a089a6a9d20502f615241f6485990b2414c1f648598222354c42c920503b6235c829945918c21e0c0eb87c9044a1bcc8a6cf590fd9414e0888d5310b213849028ef191ae4d3a6a9c85909c2044490281db005e0fc43c08ef117412166088920503b621641f88ba107e205ec092802f0f0214a43e488e51aa53bc6294935a974327fc81c485982222e840bd88590aee35141648edd835232726eec03707292e861f6885983b60444902832b06fe089c11281ab0072076434a885911aa1f244b6866f233a432a4b6c7c926e9216639e86ef0dea1c0442c868c913309f413b80bf048521667298bb51ace1fbe29494068ddf394c2a7d19317650dfe99483258de62b2a0edc1150fde0fb41eb81db0346089c64e86f301421ccc19281d704924732192d2e90a4e13848d241db8fde0f5c1f683f1269604542a7817d0dde13846ac8d0706fe216419287330ce608944b688bb11ae05140ed88ff001e2ea40738e330fb63bc2192c527269615745808b031a72347419281df03b6003c34a824d01ce1d5c14982111132039c30988bb19750c96192822490b305f45bf81d7044a4d7c05c8c9d05a61bcc399873508ae0a3c46b875d0cfe23f4073864b175a003c2c18e811dba019a377c1150a9e05f43f783f10dde21645d090a9052e0754695c24926bd2e869a5897701421cd433f879692ef089c11281a5050607540ec81d7001e1a54204875706e2039a377d34b0e66089411381a512da0a5c3d28bf9100e1bbc6ae496d844e06949538bdf1742377242cc7ef09120fc22a7c7ef07ae0fb41f8811502e634a442c848911ae34a49a58733044a089c02e8f4b034a056406e80db052e1e4c3d18ba11176102447d87db0a9e2ea48ab84de90b31fbc1f883d711ae0fb4694852702e6049419584e11ab2341c21c88590e660894113805d051e056486280bb01be453445d88fb176a2ea45198d671c6633fc1d6855911ba45dc1b4847127b921662448d288fdf0454195817b024a25b469488ef2806149c42c803f00ba08949af86f30e461ccc39e87cb0fde25dc2708d2a92ef1f2c14b8229188a4d023f7c7cb0a4e1dac85787ef17022dec68f8a991ace2cfc232847126820ae42ae84b915aa2a04535824103a217fc36c866090b325b408a817b001e216406d81a50a1e0a424b6c115030a05ec092832b0346089c64e87230e661cd44bb8d0703ae14244b69052a6231dfc45d8d5a92db19fc3e590af12d9414e2958ad892ef068c974905290b304540bd832b001e03741c2cfdd071d0cae63e832b2806216408a83850a4e05144bb472d993a089439681ba86570cac42c8105001e04642548cc507d243240ea82250e6619fc39a52519a5205ea4bbc8d71d5a23f468d88698abe1574206843d09c6366242cc32b070a12a466283e902f6) (q (ReplayFast.packedGroup 6 0x20344f98bf90f46235445d88fd175238cc0a287db273e41dc7394d5d8f76235c0a288fd176a2ea45198e33075a19941ae936a9a0721fc082809b1a5209149a18e8b05a6069c7ff41ef8f9200e443f810506fe235c47e8bb31a3a07ba56cca0b1ab907be3a482e3007221fc56c8245013634a4082837f011e1fcc3b590a90cf6138410681ef1bbd2b663a4832b007221fc082837f015201a42938d0311ae05143e588fd22fe432c9cd8bb517521a6437a8a991c66121c9a090ff0cc91b4e3c0919c85c71d2401c80a9065621fc082806906fe377417185291bbe340c9e988d711fa2ed45d98d671a3a313c9a48e5721ca4b32171c32b007201a4054887f0e9204141bf8ad91bba02ec65688d709da23f42948bb5175228cc6b38cff0ab211942388e571b4a2b545978bcb15760b8c369898313020da430783a906062162369c9ed13d21b4ca078653075d3776271851b1bbd2b663a4803910fe04141bf832b00d2149c6818ddd15b2138c6efcd010ab93776293847124c9340e23282ff1d96157a56cc749007221fc082837f0176369455d8ad896a70c041d34ad98a4e235c0a288fd176a2ea45198e33075a0da444f91ee8e930fb411c90c88dd72efc27687831c2e1bac38086f517562ecc3468cf11a3a330c3a493bc85c71bac5d68e81175238cc5da8a33175633c4276852922522a5c1718ad90cbe17643ea858d1fc92b662dc85b7103a099c94a42e39d02163c45b82e30bb2177c8b68b530b6e1a7434646eba7964ee447e88d119950dfe1eb907886170dc405d830b069314a42af430b89662bfc58084ab1a720cec18582dd09fe0e4a10cc4a700720d241f8832b10fe084c04d808f1d361254375816f020a08642ab8ad908c6235c1bf88fd04a22ed40f7921695b3129c74d846309da235c47e8bb51ace50b42ac825103dd155e27e8e648693129c1958039013621fc0478e9b092a1bac1b884b30426118c08280bb00d20e442708cc909fe133c4b985270aae2bfc58084ab1a720c2c1958039013621fc0478e9b092a1bac109810506e20e4466484cf12e6051427084a70a4e118c683855715f633fc7198d511bda2bf427f84b3017600bc1a488e51c72121c46e9263075e1b6ca07940d17950c2e9dc88fd27960cec19c88d120ae0b7c18549739a5202e2375c371020a0f5c47780f919920e4207cc2cd00c73ddc4b84039865600e42318e9b094e018c01783f101f21bac4b987810f921fcc5bb8c47164248142a29231269a03a411482551cea2b625b6c4ff071a3e3c4e44b218a5236ca4b9c4fd022a091c0bd92ad05211bae03180f90072129c74d87cb12e613fc29586ea92e700e474d84a700c603e4195821d0f9600bc231852b0dd636cc3b58781139a04545b646eb805e1dfc375496d92e62722375c4631b6516be2958db281f3018c1f8803909421ccc33e89fd1f9e1cb48648813022a044482387551f8a308c34a4063807225b439980f900c619cc4bc881480c71bac07c8039094e018c1958e9b0966118c08a84fd05360a5c0d38247049e1a5436288d30a561f6c7bd8bb5175228cc6b38cff164215644f7814509d64b4c1d78e571796503a07cc5af12da1bac3d1806311762fe436281150ed600e4253873306563a6c259846317562ed45d48c6d1466359c7198b2111ae340c0be8185024a3f34969852701f2156489483af09d60c0c72b8b1b0b864e7a681cbf90d8a1e8c27e876b096619e43fc8d0301f2076466b40f98a4e05142ac9129075a4b4c2758b711b4a030455d8a4501f20da42c485fd0c5d340e08a812502e6340c69485272485340e89b92fe964313f408a83d720691bae01c84a700c613b4231932b0b5f018c4b68e5308ae32fc339445787ae3c0483c41eb81de17fc33286630c621f449fd406392da1ccc4f981eb1026203c98c806300723a6c27f84a708c60dfc0ec821f08ae34a466b44578f4a1a4c005926902e637720f5c06300723a6c27f896d13e61ccc25384950f7616bc0048457043e1bac65381eb11a648147ff892d139623f44bf8ba919fe285a22bc5af00c625b401c84a71d36118c0d58fff06ff115c8e388d706fd16be01c8e9b09fe25b44f985af041e377c0d3892d0f3a340c4e58d291641377e01c85af041e018c74d84ff12da27cc25384a11ffe06ec3d282971e06092c12784d9001e1a541c886e70a56234c1eb817300ce051417e8eac8b5f00e474d84ff12da27cc39984a708c6087c3758f4b194e19e43398c9b0b5e39fc7ff85478a5605de46991c680c700e474d84ff12da27cc399832b0942045408890471846329c98c8f031936018c0bb82fb0a8d354e8df88fe98471a3c0ee81bb043d018e01c84a7022a3a6c4b684ff0222411c61187330f76340c10f81bd00c601747a58177059a235ca0c4d0389423f140dd4c2393e61ccc6568d2903aa335c10f87f91ffe1b044e58b2189ba135c05c496d8072129c74d846312da03a408c81150222411c3c084891a52075466b87bb1b661fcc28c8b770172311c114825515b309d40508b8a92db00e4253846309122484902494f88c62486294926491c325fc3e489ec8a9714a43e48db288af149c1bfc3d72665076e458911511f500e601c837f0912076a173d1011379076e1bf80390f960dfc1958039043a0fc40ed802f0f02500c3f98b8116ea2a646b38cff05ce) (ReplayFast.packedGroup 6 0x23b613a818d04f2105c50e4397872e208c4764ec389da3b0a0f5c13b03d53a5e85790b694870f9c5214e2f88fe38ba63dc7d518f503e620380f898f30f7463c4e659fd64cfa185c00b0615308e0048c229b2727e46c94b0d905e2c32713c3d71df138261e993a29c074d1450146698cd619a26f3c66b24f137869088fbe9bbb19ac89f4d5d91fe280a5c2c3e7170934c609a939e9a5b03d47ec419781ee065a681c7d51c11190629a864099bb19bc95d4cc788a23e6264bc7c925cd324e1e9903686f3208c1bc4bd7826e380a5d0c13724892c8e3358e9695d3071c74f45578212155a49ec3ef1741247e0829416881f13dc2074895a7d21e82442ca3111290a6614c802e90b3151491848558ce6466a41bc67925010a261448cdc8fdf19ac937474987aa43e2375c3dd22251536337919e8983332484b445b9d8e00ba222c4dd1e9d10be26d8bd6885700dc696438589ba3eda1bac02f07ae00e46698daf18ce2234625936f0e1e407423e837508163be41c28a7516f645449c687f6870b0fec3878ab11bfe4e142ef85dd1c8e16142dc91a1103a1db451287f7062e2e0419b80a70836082a1baccd318964dbc80e803908fa36bc387802f111a319c1ba83850efe1fdc5c08b7b014e37fc10593850bba1aac2dc8de0870b00bc6d78cd3111a1f243fa91cb16f616e46ff9385198e24921bac03919a6312c9b7901d1b5e1c3c0178c6706ea4e1474087c916f21fd21bac0391b5e334c625936f0e1e00bc6fe888d18ce0f5c23e83750f921fd48e58b8116f616ec2dc85b7014e359c6ff8c3916d6082c10485df03362e8c7378ffb117e156c3c0826b16450dd6387877f23d61fdc5bb8b8116f633c40538d671bfe26f44dc82090ab6177426084450b721ed2195c4eb1a61086649f8e7c807300e410c83f110fe041404d830b06550d3e122934301710c2e1a7830b07090d3e10d830b86ea334a171ce93043710ac1c8421983be12240b780390152077c33f821b049605c40bc832b043221fc08280bb00d2282c46988fd176a2ea45d98e3319fe3474171850909ee140c63085672206075c3ff868f1fc50b8e3e485770a3235142a189ed081645dc126898313020bfc56a8e57165a4ddc3078c92849b28cc55a833507520b7411cc35d0715086e01c816f02f221fc11c82e306da394c5da8a33049a00e412581df10fe05bc0bc823905c60db47298bb31a3a2ed46b380e106e205c4082830b085e1eec486803902de05e411c824b02e2086443f810526860a4405c821b034a0d3c22d8548885f0b4c16b93430a3232c2185c03910fe05bc0bc823905c603841b8836d03be092c0b88219020a0c2c28b8e17080610bc21686f30c762ba2185c50f1a0e4d0c2a682d308b62d9c050821b19b6325a11cc23920710b8e01c821902de077c12582e302e205e443f810508560c2c683848903ae09142a682d301ce116c3ae80a116cd15360eb824501710c2e0ef824b007205bc0b88179015221fc082808f00d20cac28b84070966132c07c830b08ca11c472b86eb1b4910ae215838e88bb215444242e382f221fc082839084970b8c01c816f02f20cac43f81050136092a171c1df007205bc0bc821928b20cac0b8887f06da0dc4070940511aa23f45da8bb31ace347422e854908060b8a22ec87f020a02a43e480b926861fbc9de42e3807205bc0bc821928b20cac43f836d0a52235447e8bb51ace3bec082809b03df3f741ca41df807205bc0b88179043221fc082809b01520cac39981df1a0607bc4f9824b06e203841718511125e25f442a91f511090b8e20481d701723f8c22d931e84970e14288839083df00e410c873303be340c0b7867302e205e4054832b011e21fc034878b117607bc500880109da234c65f8bab176a2ea45d68cf11ace33fc74089bb137a4a544c2824b06da0efc28c8e930ab2102c2328e57177e0b8c40b85b9124e16142ec42e39d26102c4c285190ab2119472b8bcb1b4a0b8c66589470b0e16dc2ec43bf85b225c41e381d71eed0b8e4c285191d2615644f7840b08ca1f546d2928f123e332a125c837102e21620f7c16f0ce622ec01c82190e66077c681878b02f20cac054887f02d613b447f8bab19e226f4488897d10aa2214413883b106e30ba0efc16f0ce61ccc01c817102f202a4195821910fe041404d940303be14ac46987db11fa2ed45d48a331ace33fc1268cb10aba27bc4f981f3127e3e3c4be41df8e6607bc0ef81a5049613846838d59087222ec47f8bb5175228cc6b38e3319fe093429587db01ce17e42ac847111a6197c2dc85b713da27bc4c28de6849b0d741b688d70a4e05141d6424b852e0e444038bf90f4a0dc44cf840883df03840f78281072107be07082290e663a2c0de87db03de3cd46838d5908b2117445d83c7197605145da8a990a4e0aea0f7c8070f3e0a249b28f8f071505be01c821910fe04143a482e306fe07bc3998d030a4e05bc114824b049a153474581bd1e960efc3d188bb197605143ed8bb515320aea1dfc3bf101915362938733034a069c141820d08121a5440686e911aa15340a2893d1d5905be3a4803910fe0414171837f043207bc3998d030a4e077c1068d5d024a05bc06e88d7072223f47568d0709fa0a3c5d482fd218a33fc2a68ef313dd077e74582910526341c0ef8bf89abb1ccc1068d5d1026))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1374128825509b2133c01481fd0e562e2c4e48463094615d425383ef07aa47d43d89075147e03ac07888d5219623f45da8bb311d234743fb87030dee1efc908caed248e4eb454b4a3f947e2a246b98d3902d2059447e93b900da01e40949370947f1cac0fe822904ea09e40c38417043e06f40ec81d504ae1a545cc80110b4e1a5c92b803d05ba28fa83ac0f511762e4447f8d5b00da01e45d58bb50e0641d23d8c7b1139a15f42de839318462e624e4c72b03fa46fc8ce82250d2a06ac12b47b1939a272435c87b09fa31e0c3be877113f20be446a8f7311fa01e45da8bb311d234740b292471fa22bb25c5c53d099e15dc25184d909ba091c5c5876b0f061e041c8838d139e3e7e08f8f8e9717133c123825109b2485c12a802903fa3e7c395822924221fdc5bb8391071a311c019827504ae2e2a90bc02f07224c041c652118a7a133c2bb84a70dee1c0c26c8edb09463e7c50282f911aa3dcc86588fd00f21efc9088bb4a0eb311c63688e920ea18d406481648053091c26784d90a7a00a42bb8edb0946129c043870d242e1fdc5c088e91f3e05a290ec087241b1c3490652178f0627e417c88d51f3e4412908c8e915da491c0b251eba3a21fda014c53d048e13742678fd909b2095412883ef005247aa7ecc57b2616118c25191f52036021c38687f71af22e045bd8ab51a723f641f751f58ed61e0c4e651eb87ce0f54123825504a210142ba91f523d6235447e910527362ed407580f10f8a23a487292b9144547d63799437233a089c00781ab0d2947ae043920c805307f41f783d5239600a48efc95103fa095c8e6c0b300ae0b628e5c7bb27ce1e0c4fa8c638e1a3d7a014c02918c546fe0fe872b044d469626c825504a213dc2bd840501d20f54958919f05b2095c631c02d18c5467e02b8156a33b1a3c0ec8fe2a33740e41f7901b11aa203c3b58463044215a42b788fd176a2ad45b180e91bce03d444187ef03b2021c326833b09b219b26f3c221048e22ba5b1c8d5094e23f45d68ee3176a28cc4748bab18da08842598463026e058c705806d00f2021c6f388bb0c6a18dc2fd85ff0bfa288c62c916916c62b5434d8715122e250c4ae51939846055a2fac7eb11aa17d4607915791fa477c5da45f593f6204c4078ca70f42485434185f4a27f1ca43ce880e8fd727ec7ff8f4d0f3a20543f58221126b274449a857a9c4744545019157042a027c7115115a22a44fc8abc64d229b027c7ff513fa22a280c10983ef0afd4456034911510020b5c092931ca22b445405c812500d24c7288ac1d7042631842bd511383ae440e1f3873ea0a71a5460b9052a1ff1024128825512a24ac287cc1d703aa371491f4f839f0617da30ac4a30c2a089283bc00b02ad18560eb84a307ce318430a85430aed1fae27d89fb1ffe1e7470084fb13f614f476d83ef1ffe1e744fd84fb0fd6101c20284af20ee27344bf891108c61a5c3dd82f911a6383409b8bb517522eb44748e3319fe3b8c333866513ce259436b90b700761fbc074808702c542de34185fb212f1c546a58b5ca0ef3ffc3ce84fb13f6274249ac9351a8940de286857a9fb323f41d283389e870794765c64d05b2036c12d4d43951235cc574499f852a3cd41c24043840a082c02181d28fcf07640eb81d5160a328479490a88e733ae43eb87d11699155e1fb94031a8a4db205ac40b0d4a3d0c1f887390cfa36bc05a9037200a13a482590490316022404f94291ffe1f9a05acf430e7236bc76583f111ca1a94205802f028a14e405a907726de475c63e8cd318ce11dc453815901d2044482382fb007e0e34285818b0fb60fec277878b04fa423c5418a87045608bc7198cff1a2a3a044f78c331fb1056633e943b1a861cb205acdaf0cfa0fc42588115030a44dc02b809f016a05640dc80db0aae0a4c2048c410f4a267c5fc507788e614e43ed814511ca0fec274855b15f62bfc6f68e3319fe345424382b71c7227bc0df81c304563f6633385b9128e43645e0870922ce001a39ccf430d4a3b2c20587391fb236bc29387cb08e648727ecc6a508163d0c39c8473005e0fc47b0870f1fb204545658b81014e445c2708417041601a4044938b24a13f66387847307fa0fec0c5878109d21fdc5bb8b81188e029c13e8277041608148b380ef00e6001c5b48a6514fa074c34582429ec30fc4615904c8e730fc439c8fd89e873d843528f43005e03d42058c87206e11cc2748efea06f0fbc7eccd4517253d861878eca9e873b2c18786a51d963f3c7ec8c671ec23d0a810c7bd0fe53d0e09b84731d92059c20b8f429fcb34541054fd98d4a3f3c2398ecb190e04dc7648167082e13ac5278ef91a2a1bcc1054fcf87de4082352cecb18fa1a941f78471069200e463e8daf010e3b2c7e6cb011ae63f7a7dbc7f702ce1c049238aec8d4b00e47658c7d005e334c6d7888d010e0c3c81c85290d493be677c87a525311a962388fb70abe10543524fb788e2158477f8aff01e603b4255833906760b846664f9997f23dde7ff880e9e9f239473e4f4b89fa091c0d3821f05223c0e0ea8fb09d973b2c63e4ef98f4a1452779c4711cc5346668c93be9d970dd4677840b19a621846d78dfd1896021c76384e117ae3b2c1e4911f05fa0ca4229857f08e20ce45588b01277d3b2e20585191f7e11c46ed4ec79bfa3ed41c680331fb9) (ReplayFast.packedGroup 6 0xfbc1ccc381018d09ee00b853d0c9a076444180c7041a099407a8ca70ed64b2c09285771db6128c10982171406201c45d88d311fa2eac5da8c6d11d218dc0b18583010e3e0a132c0170a7a051c43f82651db6201c864426582e609942bd8217102509962ba8805044d083629e864d03b24b2c0638405041e15dc10686bb0d2a06ec3ac800b09be0ed40ab83ec841b005c29e864d041e15ec5008a03042248a42bb820d2596099434881ab001e037426f89990ffa1852132c0170a7a1934108880d02e64b2c06384050376002c0ab83d4818f005c29e84071b8a091c0148c1f05ae07645fc91ed052e083c108888480533ffc3ef81a723d9005e29e84070052005c6e28247006a34a44b982d703aa1f9c79484d1107900d60879032802f00a429e84b3080a13dc00b802f07ee155c3c091e90aee118c25180350f921fb45bb8b7516f233c497a8c6d1dc63d8471892671e6225945be8941128a3a241e68e57146a2bbc9c08f6304ca4ff201ac6f30e1a02a4615818319d234a40a580310069005e014803900520fb400b408b8b7a43745ce40418a9e23f200bc7190dda14f427b8029096610142bb88d508c6128c47e8bab176a2ea45d68bb3188e2ad45198e3319fe3b8c68e827b011625944b18911128a0e6419c8333002e182c20e8ead15aa031c0208c58873313dc37688d5073223843e487ed0ed6273a045c8d511fa2ea467f8e330e061c342a687c901160c041cd83990cce199473e85fb1cf5022e38688fd175238cc5da8a33156a0ce41998017073a44a4756808b018e22ba1cec39d073e199c023886284f709ec1d583a906720ccc29a8041002e182c386808b027a22be4c58a388c1725944b1841d1286278c72b90e50fd909ee180830305fe09ec56a8e570c16258c4a190e523b1182e58c87030dee1c343578b4d0b8615342fd865e84f7182c13d89650de61c34054817b208e075461182d084f7106420f841d067601a40bd80e90222411c08c81d50f0225cc114827a8c17049469480110f92199c33288630fda25944b187710efa246c36b860b15d9218e38186f70e1a11b42a6471980520fb429e84f7140a3b6a376c53d09ee00a41f082f90aee3b6c50284a6806b00d443186ec8aaf27fc2ab434b826e0d2a26dc1a325850df6223894686e30a445188c9c85cb17dc142c8570dd907be5c78f2c805300a429e840509ee0df42bb8edb0946129c172802f13f21dfc14284db03de31241b844db89ee002c90b836b06e6487460a4371880a003c1b880d309be0e3416b875f05f620844cc4285805213dc172802f0a7a0df476d89f90aee22bc14284d1852e0a443aa861b21650a1629e84f706fa15dc01488af0f763b6c17289f9005e1dfc25384a308c612cc0748fb1007e075414280b9024a28c403088e509a2292c5278d731aa238cc7718b7b1c16199c33287ed273217ec3868703146a39ec4ae44d191ca00bc3bf8feb02c6021c26887ed22e22dec5ba8b790a6a2cfc67f8ee316fa327a268c6f31e96241c703446d8bf617fc62a42e58a7a13dc1be8edb0aee129c50282e4870303d445d8b1e85cb14f427b837d0aee129c2518edb00520be446a88fd176a23a4172838105ae4b2c092816501d20e441b88156870323f45da88e90f764f9c9cd8fd10ee21df437b80eb01e24842172c0290a7a101c17280b9036307640ea8b0503622e2c00742e58a7a13dc1be8577005222bc3dd84a709460be446a88fd175233fc7198bb5146623a42598405024a0b9426f835d07560c041c0829103463f747cd4381824a03a409081631fd6021c333866511ba17ec2ff8b69000e2f84589899121990b9629e84f706fa15dc251840509b60e44172838c86fb00a429e83ef07ce0f541be838105ae193496581d908da265c4ca88d511fa2ed447487191f622c142684719824a1a740b2869501d203d42de859f1842192a34ecf711af511b61f783d511ae00a41be853d070219349658a3f05ae04941f7897f07aa0f9c259846d116e22c476f88e91466059c0b2806d00f203ac6668b6907562ae41b4446da76a1e0c47d8bab176a2ecc67888e9156a34744dd89b502ce35ec0b287f709de1a74036807901d61b1c4c58a9715362d746d2871905fe11b448982eb066528fe27b883d1f620a4426881a70eb21eba41ec1d9215e43e23d8c8bb20250e061f783d527ce1ec4005838106fa1d7c26d83d507ce0fbc27b8407080a1dac5c5883d0f061e04395810d072628fc7c7857513a12e2e7d88e1e947f46743f049c99f6240ca3d8c38106fa1d7c29e8029245a1ec241ec7bb0a7a472c631930a8f630f540ab80b887030df43af87bb07aa0f9c1f780290a7a00fc0ea80b9024a015ca1c88d711fa2ed45d48bb311d238cc67f8d1d0cce19941c087b12736059437b80f1258d1ec63dd897f09a203a409081631fd617fc0438a23163643321c0c7bb27750df61ea83ef09ee00a429e84df07020dc41be85750f6200a429e93e710791ec6014853d080a1dac14b87830f02273c3d8883d85ae4b2c0ab47b191aa27d43dd91cb273607f4379919d044e25343f0883d0eba192a1bec0290a7a13dc26f838106fa1dac8fa829686fb13dc29e802909be0dc41be838107de15ec1ea93e711aa0b5c32692cb1bce23f40928213041e003c7ec8bb5007a23a492085a2805312cc2028229048e)) (q (ReplayFast.packedGroup 6 0x39a212ac8211ced08561648edd1a5100c601889fb23cd00c61f689fb002e08840188fff0f3a142c49a403193f600c4556421392a2085412982d28357142c2bd40318a1600c20b9c009037500c601889fb002e08842bd8d450a8605cc16181ab0bea084c21a81a91e364854885805701663242109ce8b193a0e74398420f834a0dc20d5c0e9018e488a018c9fb002e08840188d450a86141c0b982d3035617d407480c70f4a4b020d5d13f03561a4c90a8cf9221632440ad825b034906ae65386950ece27320b9c9fb1a8a141c85a8543002e08840ec82bf194e203c408821123da031c2fa890a818f03a407a803a8063005c11092d0802f14f400b803102e6031c4fd922909f6128c3f5931b05b1031e0b980c7002e12cc0d5820f140628042ba825507aa235409b8e0d17562ed45d48c6d19e223a45198e331c16084c07480f5050a1eec40086650bf21fec324428582e6031c25980170356083c5018a010aea09541ea88d5026e38345d58c6d19e22ed44748ba91c6628cc7058213006214f48d282d68427058c0348c0f00da021c03c921504f6220c3358b23101a1eec109427b8f1622ec31a85ff152e31646d293c5208909560d5820f0aea14f42039102841f101c6308173002e14f42bd84a30356031c80d813707de38345da88e9041e35ec3f7420f894603d43c58b628357005c29e81ab041b129c500857e835740e429e840709a209ec0ea81d9041a005c50181730062031c29e8e0d176a2ad40d580f509ee220c2bb8463042e083c142825481f30dac07c42558cd60954942428589ee03a4043914084af0b741ca42558cd62c8c1428b94835738345d68ee3175238cc5da88e9175631b446981d503b210140d582d704a2095426c92b104ae305c34a83bf08c6083c09b8163073e021c2d382e4835738345d48e33176a23a45d58c6d11a61eec7ff8f4d10021fec0d581630426021c2c18b230f1622ec31b41ab8d2e38345d68ee3175631b409b813102562164007801103562a5c62c822716c22aac23182bd12221b0c2d385ab1e621e2c45d8b70857b3b8c9ea895d12ca021c945427b841a005c50181730062031c29e840505b202e43dd8fff0fba3d3440087fb04a2136426792b1043e128c0d586bf1c1a003c5da8ba911d238cc469839101d23124109813717ae457442d42138cce058c2da80870bed083600b8a03006214f410680b904a207f44448950841b14f420382130e7d05ce00b8173041a2004132c3ed219108361f6903882e714f401882d7099e05cc1f690b482e714f401882d7002e0954202825110fe4ac416c85751ce900c60638017041a094412a84d9099e0b1415e8c1704f634a443f82651faa087c215803102e615d41c54173a16a05cc40942cb8ed61e2c165427b873214f4063820d04a2095416282bd002e305c2ab857508c6280c46989fb1402133c26c8125080e101426883a90c16087c08f9111072238343cd80e917562ed45d48bad04f6203208fc11f006e0e2a305c2c51462477c016838a8aaf3f548ef822489a3128c88143a9917603d460b88fb17562ed45d48bad18da23a47198ee302c601a4958821f08c60e7c40686bb0f6d0e6600b820d04aa305c1628251024a031c202880f0752406c2688399194e467c8c944d1802e14f410684cf0af6128c12a8c17058a203c8cd87a087530834162801704aa305c40784cf216a0af412880c7080a0f8c8cf8157043e002435d81ba841b101c630820c859719cc406427b98da23a47198ee3073d083609280170a7a08347ff8f4d0596099413d857b09460ea410f806909a2058c6398e2289a3015c063801701ea406c3f7815b02ad0ea600b820d1ffe3d3416582650a7a09ec2bd84a30fd64c2c23190b50fba1eec09280c703561afc35d88150752003c0a988e507de38345d58bb517522eb463688e91c663b8c332839f0bf203a407a864a8753034c06e84df13322084508839284f7005c1068fff1e9a0b2c13287dd0f76031c29e8a03140227ec40087fb11a609ec0d586bf0752003c06980df01ba191426f878b01ea22ec7bd897f13322eac5d4888d18da33c467f8635136a279c2fd8e708753049402b806102a608942fb84a3010e394c5da8ba911d238cc0b1866501d203d41cdc5f90c8909ee10f8e8b00d2015c5188463094615d47068bb5156a0ea2132c1471a5221fc0d5821e841b049406380170a7a19340de820d04ca09ec5018a0113f6234c1cd814f028e21fc26882170a9f0fb42bb44d1844e203423184a311fa19e43398ba9175a340c3c588bb1c663b8c3208cb51c624f146df8b4c8737005c29e864d04ca09ec50188d313f6280410692cb024a031c1cd857708c6128c10b880d11fa2eac5da8ba9175a31b44748ab51c663b8c1cf80e901ea19ac04383a986760b741c5840f01ba055a1cfc163010e19ac3c588bb0c6e18d42fd85fd22d21a6c85b86c90faa199a1cdc0170a7a19340de92cb018e101c2ba839b044e203488a80f522060f54335839d82b6467a1cdc575002e280c46989fb14020494063853d080e1bcc60b8731101223f45d58bb517522eb463688e91d020e6c1ce81630bbe03a42c183d50c8a184c0ab439d981e440a1cdc78b01ea22ec31a863702c616242c2806f1a0611b213dc57b042e203a132c20d0a7a19340ec8125002e329c441826504f6) (ReplayFast.packedGroup 6 0x1364379905516ee2e0462388e904fa05a40c3932085930fbc284802f002e08842bb8d45034a0afc15e816b1d1616ac12485ad140600c449e872b21a23cf4020854300d21dfc37980e91fe50afe0ea82bf19f50af616485a6849b311c6368cf104fa18dc8b289bd083e4b6210ac1651bd6491a0d8c227044a06940bcc1d70811041e349905e81ab1bcc3998735010e41b2020c03901aa041c054870d0b7a01049888030820f085400b82210a9e010406a85bd002e08841f690c918c2075c15e822481ab085400b822101aa0fb42bf85772192318440481d7044903561f680d481c32fe485440d5a19203540eb81bd0b7a02a404d8d29198a023c43f8031008222ec10a8017044205e42bf857703620c3440084e10f162ea45d688d31a060b5c51480e10c820efa06ac09b1a52085400b822105b203540bc88010afd035604d8d29042a21fc4b980d528750106020867307da42e2020c215002e0884083883d0082327411281a31a521ffa020c09b008221fa083c215006216f400b82210f06041c126809b015221fc0478cc51a521c3416581d71c260c3672983e106da42ea165c70d05b21eec3f68b7b1a72394c5029324820f041c86e81d502963a9a132c2ef289909361f6854d0e1a16f410a8017044215dc67a80310f06394c5d98d1d0fda1eec63081d7193a089476586b5221908561f68265002e08846a282150816150c2de88d50a3200c4126817b01d23ce408c88bb0f16182c33c921520a61cf447a8bab17522eb46368cff0c6a18dc78985fd0b0a3afc76091a113d21f541e6928f061a2d62126c2651a8a102c2a185bd11aa146401880690152331447e8bb517522ecc55a8cff1a3a428412686730f9239f44f691771286260c72b9376849b33142a185bd11aa146401880a911fa2ed451982650c1644a445d8069156a42845d58cf118da21fc05d8175011e15046a28017044205ac2818801100e20241268b8b05960c0c813904301ee185e62c93c48c1700c42de8a05207117ce8018814842b051c43f82148b7b005c11083f72192241c0b542898d6a10aa0d8c017044215dc51b828916fe075c856897283571efc3a689ec8117226c4c84041848a25ca018c08b008206ac4fc8031002e08841f6850b0aee351486481b1042a05ec08282bd235910d63499268857b19fc2f941b18cfe02a2045c1ab00621f244fc82f911aa27d4a2281ab006201043e489f905f2235400b8221015219bc9cd86f3044a07640ea90dd01164b22020c1ab13f20be446a804111f90436719866480830af40ec801703ae102402081ad0d2a07540d4800f086a10c40c38031036206ac305856d0816424c0de89f913ea13445d58c47175a02ec39e82f90c8204343c080f504ea09f425c8cb2821b094c2de810d0726273c06e875f05ad010601881ab13f20be446a80170442185c11386f30081185e03488fd0c272ed44748fde8363075c0d8460b835627e417c88d5057a075c8498017044215dc28c860b026e184a305c1ab13f20be42abc8d51dbd0af60d589f905f2235415e85190ada159c2ab860b024a3b7c309c8e9146637e40b2460b8c1606ac15e85670ada351400b822105a6184c7458431086a185c06a80e10715185e16992690ece1d6c4e746138062182c0d582bd0ace35144fc82f913ea005c11086130d261a443b3875b04a61cdc0fe8c9d086a273a309c6f311aa096c39580bb11fa4e6c5da8bb30f7e1f144748d1d2572418c3be90e515da288c078869e8c170af46a281ab0ace14644fc82f911aa00c400b8221034a0b942d68e8b00d21bcc39588fd176a2ea45d68a331c663a042ee85df287e17d43d681211e7917d646a85890b0a1f2409b8a5b0cc916ae1698cdb0529169e161820e857b155c16c812500621f2415e4557835627e417c87bb026e0af2283ce8b044a3f540d381a5001e1a5420493051f010af60d589f905f22354018801704423dc40b38069282608920d5c01704420af40d544d99d1608940c3806904fa0e7e80b816887331d9c3af864c857b479c6a28565073210d44e88d45073210d48f385651eda0af21cccd4523ce159415e82e507da00c41cc879501ea1dac2a1801704420e7411386f323d50e760348284873300c48f383ed1a8a159415e82e50e7a150c00b8221073e089c0348371073a1c0c37b8aed073223547b988fd01e22ed49239064873f1bcc01891e707da35142b282bd05ca150c377839e87534744565439f805e1e0407a91ea873b00c48f383ed1a8a159415e82e50a8601a43778399805e1e0414243718aca44246a242e5849206943cc8294857b479c2b28d45002e088415e81a506e23a2c172872a86e307649cb42e5802e08840188d4523ce159415e837100d2150c28c83ed0de60b943b58b050f5a1b141f788d511fa2ed45d68bb311d228cc7408d1d0bbe17743f685890b0a50fc3df8aed192a491c9b442e58062005c11091e70aca351415e837100d206941f6829b07de03a4172854286e306942d6822703b20afc050872b0c2e0a5215ed1e707da00c415e86f301421cac1b8808715590dc61b8802f0f0203d483743718dde150a15ed1e707da15942a18d45002e088415e8695035a24d43d3822701ea01a41f782e591aa3dca15ec03123ce0fb42b285431a8a005c11081d91d16089421a806913a21dac142c7c9026e))) (q (q (ReplayFast.packedGroup 6 0x14246d483d50442128c1b58253176a2ecc4748d1d0f72315c3b5869920a203a47d8812102ca00fc6f59339024e288a129c8fd118a0e4411cd11f1f6106b600b830f004e02b40838fbf0a761264282901b07aa06b2106c1a50a0a126401380170f72315c3b586f325823cd40f641ad940a06941878fad04ba46fc14a8291138203a40ab8358820f009c00b80ad0d2606b418787cd041a14647df853f093214140d2829d0de6041c62b8b811532406c50287991e6a2fac14a420d802e0c3c10682211b51083600b8027061e06b405684f9041a281480d420d849e0c3c4cb91aa835b06b401380170f9a083450a8b7b1a7232fc056420d802e0c3c4fa901a835b005c3cb830f035a3efc09092c0835b005c18780d5894e36a2020d01111f5009e00b830f002e010401381c701d2405406a880520a1035600b8041004e071c74840418082005c1878a1301aa27ec500813511a61f6c7068bb517522eb44748e3319fe3b8c574816702ca165c698807900da030c0038b13219a26043a68fe1205d06a6469930715d1035600b830f2035010600b830f01aa06a487580408353005c09a80d5002e0c3c83880171af60c3c5c788bb13f60f5483340d5802e071c06a815791a6441206bc94512b9035600b830f21d6406a020c3e320d100c6409880f0d061e8200bc23901ae01040ab80d5035200c400b8221041a23542d58069010e01e40368225044e48540bc81d70176102462c840b20a606b447e87dd04a62eac5da8c6d19e228cc26c88bb01ea1e2c31a86370b7a049470585ad0a5e2b522dec8d505ae14642d6c78b026e17f41d78e0b199a4f147b540578166056c02b92688b57083406b80410b4f04dc46a8bdc89b319ac9a3420d8472055c06a80d7002e08842a184d90a8207f41b6815107aa08343fe885a8a83089490a817903ae0544204905304a61f7416b44d98a86005c11084d90a81159e0988c548a830f5439f44d982ae035402080170442075c26c815b044908e60d4803101ae08e4283c7c92769136600b822101aa05e40d484030a82075c7ea8fe3001e1a4402b91f082f308948d6817889a329bc47e423991a6035a0abc1a901ae01040188157155a13440348d8d047228043c182a191aa432c47e8f730f7e1f145da8bb301e223a468e8fb6847301042688d8d00d2035c0d4803104723cdc210423981ae010455683e702ae03540d480170442235428380e901ea23f426c8bb5175228cc71982390aee440c150850303ae3f8c74586910d7e3b2c3dd88010736199211cc3e70a3235142b383ad05da08e22a7c9331a89141e06b815711aa1344034915700811366020813702ad134606a861482af0f6c2a180d5002e088488181d71bca134411240d581ae00c402086f30352055c06a87310f0630dc6ad8b8116f622dc45888e91a7223f426c807900da29bc07591b889b335e40b480eb01e204c453744218f0630dc6ad906f17022dec45b88b101d603c44748d391bfe386c47e84d90bb9084ea1785dc82e7235c09b869c81ab055c06b888901a9055e06a80d7002e0884109815707b605cc8818de5084213464a8815105d30db41e3417382ae035c3988d8d05d1055e06a81570e6200c406b8a051559055e10980d7006203540d480170442055c3c1810727ce444c7654157842601040d4801704423d3460b872909a2100c0eb864d05b2094c8cf815702e63272193c07b004a177a109c5410a86351406a80d70062005c1108c61155a0f9c1768a051e9a305c398935312a2084c06e80d30715035637981a901ae00c439987830fee2dec69c80d51ca6150a06ac0d700621ccc0d487830de601043fb8b7b1bfe34e45c088e90e6a0c9c04380d52772177447f88fd1c3603ac07888b109b3211c7074327864e035c018873303521e0c37987f716f634e455689691ca60c621dfc0eb24950c9e018873303521e0c37987f716f634e400b822101ae31842bb8e5307a90c3644687e285ab3d347fa8c168597305c38f824923d90af60d8800d0595083e74582d90c9a221402b8281050642a20d4c041002e088428481a90aee0f9c10782c903620af40708e8b1faa069c7ff91cd05a903860ec81d501c10b267a68c170e3e3fd4124821123d9083e2848017044206a42bb83e71b52010406b82c911aa083c39a80a1010e23f41248bb511d20c340ea92f0861b092405c8ff5024a336c53b8162841f06a400b82210362083c00681d50597015c15fc507049202e2107c017044206a415e81b10a120b242bb83e71b52010485482bf0166003c122834f2686193410784091f96252c8588867064d0b262848017044206a42bd80d7140a00c215fc017044206a415e8509215206c44e48fd5005a09240ec81d70d2a102435c9276857b04247d8888503da075413f80b88353142400b82211a8a069415e82bf1d1616ac12480a1182e035c2a188d5008214246a281a5057e005c1108e8b193a23f45d98d1d175a3a045d48e33176a28cc15e81a9155a1bcc034851904921cac75b85dd287e17d40908e45258106a600b82211d16035c01885ab0492305c50280a081af00bc018801704420fbc0b58a030efe010416480f5059615dc6a2854301ae0e7401782270de6474482a40d7835210c41c6839501ae048a165c01704420fbc0b58a0300820b2401780f500621dfc2708c6103ae) (ReplayFast.packedGroup 6 0x37fc5c08a33153214e44f6926303560ae415b889b0382131c066834d1dde2cbc5e5881d00fe183c49889468207043c24c81031cbd126646b810f028a005c1f681030122027466c8f290fb614e4284849913f60fdc81f84a30ce50fde06d80dd052e0a441c5879f02eb0bb40dc410387da043c0ba8c5f0cf242440819144844314241c84175821e005c0d984f902ea14241fb8221203e3b6c26084510f2612bc2028427218d0fde28483f689f3043c00b81b3200e04540c044d594021cbc40a410f87da043a253c5fb0fa2199212ec089270a17742ef85b90b0a3ae439c82ad15aa11dc104410f821e19f446b8673028a142408a817b226e09743ed8539093227ec251c80711760a5c47a8229176a2a6415b44998a12005c80f8edb18a2125c26084d50f3e06e4148448d894a28042c0425d822a142412e83f794023da41c8425d822a142400b8221203e3b6c26084510f2612bc20284270522036c12e42218cfa03544fd410f87da04540c2403597f21e7c3d1871b10261b9c75e4027821e44dc0be4017802e00d4875802707ee02b433e8c6510a6406c8eb88f1114e08842518cc51e664252110c027002e00d4875901b07ee02b433e8c6510a6500c44380a90e62060c0c28885226e088450884f7071908d651a896516fa08d472b85df0b0a1a321bbc7d7184d0d66468884f1d59026e44d874d1d0900d601a8017004e500c1f6809b203628141278673002e009ca0180350136406c50283ed049e19e440388d30fb622ec47a8bab17522eb46368e3319fe3a041ac837701d2411c08a803f0f16409c5b885b9155e340c154939e86ef33c4636802707da00d400b940320a205ec3c5812511de199c33280110b7616dc2ff85fb08da32545b889150e0e459413586ac86b331b400b87db006a009ca01806910fe05d405d90510f160aec0a083590cbe17742ec85fb0df632521acc1410f1631b432885b725c6325431742bb8cce19942dd85b70bf632545b885df01ee1c1c236424fa0f2115c082887e8137234c00b87db006a009ca01853901aa331412789ed17fe34e415d8f7b004e19cc04d42bb91a600d400b8027280614e43ed824f13da300468e80d509460fb4502890d203d093e00b81450a72234c3ed824f18062ffc54c8b3f0cca0aec06682b68577005c01a88d3049e2ffc69c82df0fb6051459f86650cce300c51989831302261429c8359019e0ec442782bb18710d6655e82bb965a3dec307424f806a26044c28017004e500c06a81450a72234c3ed9263155e25044a2824f168638cc54c8a3317520b7c665881d14d2289455f835903a20c5415d83b101960da21acc0351302005c013940311a61f6c9318941049e38cc5d482df103a2afc6658a7f16ea2d0c5198a991306261406a8cc5028a14e41f6803f000a411c1b481850762013c15d88f5048222ec4868672849f005c013940311a61f6c01a9263128a250429c8aaf130626044c280d5028a199c332835914da0d345648d51047e2ea412782df03a230e415d8b2d11ea033445d860e86b300d44c18017004e500c4c088d30fb6498c73889410a722abc06a8cc509460fb458d881d0d1a209c45b82df17562ed454c824f0b86162c41a82dd288d0d365128abf019e0ec40298314819f033c1b442df916e23d2127c017028a14e43ed8051057103560a2853911a61f6c8bf8ead1ca60c0c17f8bb5175228cc7198cff075a199c3329177155e27b444d80cf06d22ae458a840116d22dac2e182df0b1e2f4a04dc02707da45ba01ac02707da00d2047c7030ef21fb201ac08f006a005c013809b0a16160487589fb11aa1f3447e939b176a1bcca298a990152051493a409b806a142c2bb408f802e009c6b489fb21d60f8401a94030a1615dc28c8fbf0a7e102c04780a901aa4dcc0bd80e9022a234c3e687810fe6225c5bb8b7b16ea311c69c8cff11ea39f44f688b91282251440e8e57045a12ec13c408f804e35a44fd801728a643ac031c7cd11a64e6a01ac0270442128c2468035013621fc047824f07c214ec477837700c60f1a127c027006a21fc25180690442118c12788d511fa2ed455a833b05ba247a127c027006a02a42518017280643ac05683f70cfa465201ac22109f6128c013801707da00d487580ad0e5a35a484d8f690222135c5b64035844212cc00b803513f6406c3ed88d30a7205147068bb5175228cc7198cff075a19944f6889d019e1d34045820d86d22afc5f34035802e1f3401a84a3004e500c11084fb0932234c1068539028a45fc70690cb27363ab45da87710efa1bdc17f8a991dae0ae2106c3ed0a760dac1c683911c4e00cc10640d58cde41ea01ac017004e03543d280ad0f32088427d83ed022a05ec092824f006a0e44477835d0a7223541a6424f804e0fb427d801705460e4206ac22109f6009c00b80d5049e0a8c1ac857523c10d66110824f09ba13ec4e6424f804e0a9a106c8ef10b503561108027049e0a9a013c01701aa009c57441ad8d9e1fcc3fb87c124a5009e00b802718e602b2083c12d024e316206ac017061e0d640748107035a02842538027002e035428c8fbf0f9a14140d2820d1d160a445c081bd0452507206ac1ad01a91366286930c86b3041c0d680a1094e36a47df81a5041a089c5c0806916610a763868d5a84a704d463a41ad835a005c1878027015a)) (q (ReplayFast.packedGroup 6 0x64438787050df21c44457807d116e040430587f3171e1a3445b84d912e6119c0ff890b02ce26ec32e93ec92e722246d688b71032205c9dc8083176a2e440b38ab5017a45e226ccdad08fa4ee468d8968820322dc69d407d915e064438787050df21c4426c88b1020201f45838ccb187220745db8aed0c162ddc5c08cf111d2359c49e896908e6119c4858cc292d315842af890b0a42148c498493d911205a40b28077126b04ac62c49318cde0f5c826407d8e221be438281910e1e233c47e90cb176a1ef455a8d670aca1a3454f8dad08fa4e2457584eb1216110c03e491f82a61e5a485c4e509d6395a080c4d9116222bc4858b8116f623a455a8d671a723d6c0c8847d2712157c27684e509d64ebc5248e570886246c4708101017a4c0a48dc013003a0cc2485c1910e1e1c1437c87110c161fcc2b2868d15b61f2c54f8c391652233c32588fd176a2ea44748ab51ace38cc48580bd11c2004c00e86711b59242e3878663109e242c4708013003a0cd4483490b83221c3c38880031b5a11f49c4833309d60baa483c0110026059c33788f1815634a4a0d48e1949203f44448a2289b31c143888d3b0c1615945de910109b122be45d8d3b0b59225e1779312911301ac6164863919e2324665483d98da18d4317883d18da33c4317882f136920f6079859a901319143cc87ff89ca41723f5cbb910491f464c889e88f3319142ae8fef0ac11e5e1e98fab1f6517463b687bf0ba11e56201832917711d6623e8dac8e9b11144e745f58b7a03cc07685f489b326d426c89ba8a0f1fcc31b862f01e603b4283473fa74a30e239cc339109223f239bc8d111f91c7e45c88fe8d7311f48e346ad87ae3e4a322c4672499141e3a38c5489b31064493439787223e7c1c64373983a38fc1f6811907220dcc43941918e22064460e84f7072d07a6006814703d10e5e6e183970f92234c3888191183a4ed44fa870f261221ca1cbc191072e1c444bc43978e2206442478dc5183a126c2528463072e35141238507010619143b584d90d5a0a440c381b9001207a40928167149e35cc68a8b7b040206f46b68c1e8d5b19143b5871103221294283808309360e5c6a28c1d048e03a40b48d7316f61fcc3dd8c1f05ae01747d844d98c8a1c440c884a50a0e020c1cb8c1d048e123c6e28dc30f521eac35d88bb09b20a42322c71103221294283808309360e5c60e8247091e37142318b33052a0a5c3478691030e03a40b48a4f1a2a08040de87e1183d141e388819109360e5c6a283ed1ff90e5e38883970206403a1cbc5070e22064424d8dc302be3efc2528083091e371460e846306d60f5422f83970ed60e441c68c9b02362842283c7110322370c0af84a50106307430a836b07aa3f2226cc0e91721117e1b5890f12e2447c17e81251f62059c1c58ea9149d086646a86b8832306446e182190737234c28341919b8608647ad87050df21c444698191010623f43098644832306441f087c91b86234c10c870f0de623f45d48e330f62045c22f41918f92370c46982190e1e3d6c0c88e530f620e6a10cc7111b861bcc4fa86ad11a61c7c807810309b214646a288fd125e2ea44be8cff04311c7e37987111b863d6c35688d301061c7c47e901105f11c7e4fa88d503ce23f481b8ba90a32351467f892f1ba625f44bf8eba872f27d43e4839705f2403c04192dc8e33212c86c46ed91a61ae63e490ca8d5b142c387871113ea21cc4468dc30e0a1be446987c921961dac3c091f50ee2393c4bf899515b61024594843911fa2ed45d488e91c6633fc4f389ed21b2146442591a70cbe0fb4608864b8186183a22fc66f0302117c47746158f9a1dfc50a93b70f6239a45c08b7b119a231c30a46458f92234c32293b50c81191609a804102ce0df45298bb3274919062a18da886fb234c3e488b71162332c1e68bc715da182c5ba8cff13ce0df44f6404191a6010230ac12711d234e46f593b91c1d182e3de876f0fe517d69238a9700d6059a2dec16902ca01dc92345ad8f9228522d5c12b16e21dcc64a459587de40b22c7d00119c61c6c5fc45738262058a2b7c06f00f611b22b6c06f252d15a637d8d031e11159638286f9169912f61d784bd07550e6e5d98d1d175233fc7198017022e1534337839b0ed642bc3f686f30e22117c694817d18be024c12285050a3215942b4856d1cfa0a4449f888b12f9141669481e903ca25ca22fc66f19ce168c0be85f7024a4af21cdc66f022e2ea47198bb5014e117c0be81251a5219942d1839a88bf153408b801700d2317c67390bd048a061c44582970ade15942828dc50ae625cc0dc81bd08be1ad44be84830e22081a081c01702060644056449996f62cfc6db41918f96051429c81910df2311484e4191828a1f2c46b853909320eb499e90cb11fa1c145da8a9903220ada2bac893113e23ec33284f996822eca0c8c7451b75043e1f9810f0156128c08180ad11ae005c3e581910f6212944fa8f868947045c337818489331f2c5648ac7168208fc68e8bff0cca0adc56589ed0356131c7fc41918a721f2c0a28711143638645bb8b8116f62dd454c8b3f19fe0ae415b86670cca237425389ed24c606fc26380cd128239ec7778e550ef224642ca81910d59043e08180ad11ae005c3e581450e1e1fd45bd8b3f27c2199c33285b90e1e1fd45ba8cff16f6) (ReplayFast.packedGroup 6 0xa7c062801709da1fdc5bb8b8116f6311c6788d671a72157415585608203040440e42ab802e13b413b827d097e10ec07a802f03b60aac72b93b9275d0aae276827d01d6071c07884131372260c0988db911310a7e68a8b79186d03163c18203018a0aac670829e818b080c024820b087e1e0c06280f101ea03ac62c802f278a30dc5bb8b7b19e234e40ed810109a10316101820b087e1e0c1cf804904ea09f406284e709de4f146598a6b0d16074a5aec01703222d843fb8b5d16ee2e0462380a7040604dc17c829f838e0a7c13a4b61802e06443b8877d16c235dc0b38a4b149e354468a820b040610fc36a90e51cae2d8c5b68ed9009e235c25e4b6d802e2e2446b8c8896c71f3417c4b618efa1dc400b8191026e0be40e38127171205a4747820296bb005c0c88d78969722e41754b339ff61aa46ce44dd860201c419c43998c9a0e6426e8eca9663139c1168278965328043f74737a7721cdc40e8b1f919623f258ac5550a4a147c19d84151b490e8e5bd8dff1702359c55a80a708fa4e9c044820b27120ce420b84b507463a9256dd3e311f125f6276878b196222ec66747d78fae199241cc9f72216329c2f9445d8e6627cc55f8cad0c76089c34a8ca7125a1b0c4be85eb1072117255fc6930e661f7498c4a7795aa32cc0cd85ff26c1296e26180cb196528fe2948f4e942b2854643877f142a01f43fb8b8111d228fc52d816914cf0fbc23180e901ea14242c0857713fe3514241893294b701f43bf847708ce1fdc5c088e91ace210456a8da50b7a03cc3b7924700d635e251fca151b8202b2514cda51b3237ac9238e64908313944204a15802e11dc2948a2909ca16b45c088e9142a005c23b8daf146e299c63e4a37a5721dbc0b28169025215b250ac46915aa28546d24a29802e14a43bf935a942b2aec09b88e91466059c0b280f301da316402283a6938b1f6c4e2492991de508223bc47712520b9c2068a118a562666469855d1a363dea173c47708e211d463e847708ea11cc01c84771176118c239847108ea0b9c39989c10816266407480f51422265446b88fb175633c4724876b101a42a427e93350361266645d8a11171e2662508c4771176118c239847108ea0b9c39989c11ffe234c47d8bab19e239243b5878b238a3ec40d3867a933311dc45d846308e611c423a82e70e66270420588d311f62eac6788e490ed61e2c4cc8994938302540ea822493333ec485484fd036201a47934995a306054c4ca42e7882610343bf892911760b9a4cbc0190c2126560a891c4925311dc238847518f911de209840d002e11ec23b892912f231f400b807d0efe22ec6d3497994022ab2494c01708ee11ec205846312f228044948fbf07b615fa494c01708ee11ec63e801708f611dc49488bb11aa4fb47244979802e11ec23b892900fa02b445d87f7189a3922494c77f0f16280480a830f1402043c80a48358d0617ca3c6c58710691d668c0890b0e9f15742b0851f0e2311d472b470f9d0212ac64c83348e0b311c63682790c621d3c12146f9a47a1394275924e8c1b11942af4565995e32148494375815a4e0a19ec07f1d2908ee3448929176e2c1c4c58dab131a183411d8b4880fb1c4438783751b861f244698dad11fa432c0418ba912f201f47b98e3302621d0c19e407d8aca01f219ecdc311a61f243ac81910e1e1be43c687410a4a197c38285c3109623f419e89e68e0b1c1458d4989825619940618b4a8f1b157c6d98afb0e863552382c37512f204c409581351b86234c3ac86f914da288c0e9801b0402063e5d78a7480fb0dd44bc8131025604d43e48759032201f438286f90d1a352c5118b6f031e05a407880f300361e343f98db3170214940539394831f2bdc5278d731a2a2c0432285610abe3b649e9851f0402063c27a49799b86234c5ee83748eb3064438787110eb125ce2948e7c925714a46d88f2c86eb1c3c3888375125636b40c88529005e234c35c492b86ea046401788d30e1e19bc3e4892b024a23bc5c686650b46478a495c3d7023219bc0c043758f92064438787050df21c441ba87f30eda1594346892b11ca14a44bc8f6111fa2f245da8ba91ace33fc4b9879892f3064449588e50f920dd43f9870f0e2205146d787c928462e34311866492571be438287c903220dd43f9876d15da1e043b5807d0e1e1c446d788d307ae356408a89791312508c45988b91f6a332c4218825125643524c4c3d7029e22ba4bcc52b267622ba4b9c6450abe334425d8926915f0454153817b048a317a1f2cc2b07ca42421bac1911702359c388870f00fa1d642af852916f634e470689f106ea3d6a3b7c0f31d4101f66e1807d0f061be48ea877f03221c3c388876f124e25e44d988ff176a359c4b488af1b59249e23984671cad1dbe382807d0ede15945de81910e1e1c44272897307fa206446488b11312249c47d8cf3136d25e63878711281201f43b7856503221c3c38889739b5a4e245808d3927721cfa48dc467241101f648d807d26b22eca03ec07d135223fa48dc07d03221c1437c891b15fa2c045818cf11a72347447f81db0c1622dc2b2873e923715842398467251d22be041819108fa2ed45d988e9014e2ad46b38d1d1112059c0b493890c1602f471584e509d6159400d891b1b8e2b5232ed27f1769136617782f1001e209445280e680fb)))) (q (q (q (ReplayFast.packedGroup 6 0xbc27081210afe1e8c14d8187005e008c044847d064e234c0c7820a8aff13ac272808908fa01f41d187f7136623fc5da8bad014e2ad474085759d4a0ce21d1c07d16f60e8c5d7406380c600e22b5c9f310a9018e017817300c500363d68d5902420e542b590a9052e0e440d281a3001a091c1bd882105f515ae14d82950216092412381d501424afa031c063004600bc15f84370f4227cc3998397101e138427dce011ffd10de0178023072e00bc46987c9220a09c486542bf8f5a3564090829721520a6c1228249048e07540a981a501423a6c74982be80c700e40318087057b169c017406380c60af4017802309da0e5e46988fd220a2ed407580f111d2359c6a7927c857b1ccc09087a3072e13f46838e9b0362075c69a815b1faa0af400743978e6642a414b80e10536091c0d28e9b1d260af2193c02f0046234c47e8bad1d022ea467f8bb5156a23a4043910502ce353c0958e2b003a007c19d83350bb21c3c2328471062e1b2432c8aa515522b3c5e389851c5d076e9d293d7277230e2031c02f00461f24469939b11fa432c37a8bb523aa359c57592390a4a242a011c01703b6018c1cb832700461e844fd867320e5008e1cb801700c6120c38981db01121f2c50d8d3716f62de46ff8ee30bbe259401186a9105e107c8b04327872e005c03184830e26022401784371ac215ac6af8a4b149e354468a84ab1d02082c19d90f1064e106c81186a90b3a2c24587898b1b56439c6444437872e005c03184830e26022409a8167149e34542558e812076082c19d833921e23c64723832720461aa4900439783b600bc17c88d7002e018c241871301123d747298bb5175a2ad47408ee30bbe25948118025083a057e353916080c7057c017806303b627d400b850b02320fb401d8191267a32ba0afc06303b627d4017850b072e1e8453d8e4f125a057c6a28fff101e25d42bd4397802e0644031802f11ae0224a1a88fd0d3a44145d68bb3025e04a47408d1d0bbe17743fb801f0da2288c350406383b627d400b802f05f20e5c1f0900f00c61e84339881121de3f143218b971ea610dc76d857f09f6307221bc53b0a7e3efc60e9093125e10da031c02f05f2005c0c88062872f076c2ba87a113ea43ec28583d51c9e0e5c7df836b234d15d601781db05f2005c0448191213d0d863be8b4c83b7005c044802f03b615d438984831ca6235c5d58bb5175a3d7455a8e811dc6288480485df18662df44b28025161a46d48d789870c0e2c2445888a106c236aa2bac02f03b62ee45008ab110aa040c46b81450fb614e47298ead176a2ea454c8a331c6633fc71c82b7075a0ddc4e29263045615d43078def281d2ac6017817303b5212650087a30242142414b8249048e1c9c60e880f058e15ea0edcbb903b60f843398017023206140c088e10366343402b8eb283b7005c60881db17722ac401784830e26071c75a90191eea359452788b1116e212468a8e811dc630e48b390f112ca2c3c8da4ab1802e120c38980890f460484284829b030e082c53a8d731bfe05a46bd8e1b17d643c2436cbb511d23e8a0edcbb910da04640ed486d802e30442418713005e2ee4044886d156229d45ea8bf10416454c8b38c7712c6120c4a088d31eba4414175826b04da2a6c94a8b069563120c38980891ae634e45588dff1d6a386c47f88fd27720cec19380eb116229ba436c02f002e120c389854301121e8c09085091b520a6c2138187095e10e47068bb5175a029c55a8e81040e0ce47238c331e3221b2608cbb904452fde5298bb327712fae093920e94430bfc7f3448f8a86005c6d48c1d091e091c51082cc97af048414b82490c3219225e9c6bf20152ee69e1802f11fa2ecc68e801703222b2a5b6d019002d2d867df83ce91c30f840c08185005a23ba3c7c7a30f42015c3c782dd06fe13b4375938915fe0f5c255818500d219c23c7c7a30f4213b45b646b9976a23fa1dac1c709da12042b08afd1602311c6b9908311310ece27684811cce2bf45808cf11a7226f48b6916512262bb443188f680af1e6c3c787a311061ae47ff80570a86103c7a18b6083b719cc0a7945480af2ee43cd86b91ffe1e3c3d087a31106076c60b81d909a2015c7498ae30c9a0b6476583b5099e0e4a02bc1d9080a3b2c02b842307260ecc1ca405783b2305c90a8fd51d16015c21681fd06da0e4a268c3d315c64f94202849d12a205e20edcbb90f421e8c3b584d1005e2f4c57e8c4721162c0469c8d7319e2076c5eb927b277203ac47093ae97af2f4c5808d7315fe3b8c74083d3071e37f48fe80eb11c22c445d887e3090238c438990f118ee16725e9c4d10ac24e242408bc987a64c9a5dcc6b90ce6053c5b1c3d703011ae63c78b630d7219cc1f08181030a05246868647184222b41c746b996c61ae45dc4bbd98be168c477817e8d7300bc339852b11a60f5c35c907897732d8c5dbc6730dd52e2e2408d8e96df02bc29587db11a62fdc57d44cd899a0e525b1c7a31a861e8c3d084d111061b143b58b6316db1e8c0e3929c96c713440e3831d04fa2cc400b818d03162d3456a843916c30f54630839488d711ac1828338913309e413e831d22bd134627683d51b9107760ee809500cd12fe02d8328882722e46ad439f93ea1ada155c369075503163c180c51af10a7e00b9257196210ec2b040c58f06) (ReplayFast.packedGroup 6 0xc6c0a983cf0a32471a39bce9302a602e2368c4a91382310c8e28151069d1af6490802e842700bc15e82128caf232c468881c8427084c2a3c02f054b01f43a5421384261554206802f00460a942718d990882234c5958e7c854b118c27087ad0a8e02841248121052d084e206802f09c213b427282130242118c01780231b3248cc21c81a50812091c14b876b215e1c8c0ec822515b201a44a886e9050a0a922a3c7ad138248fa109c08508ce01f44938ad5016e1fdc3fa89b323aa1b4410988fe816f2e045bd88e91bfe059c0b48e1b0bbe02f400f8c5880c7282c6214023816e008c031839788fe151c017415f8e1a1f2c3fa8d1f279a4e6c5bc85230a3a223c4678ee312ca10644148cde816f008c031847f005e195c7298bb51ace1584017802300c6195c7298bad1dc63a0446b80b708fe0e5c04487131eba25942ef8415106200940af439789c200bc1cb802300c6195c7298bad1dc62ea467f80b708fe1cdc3d086730232192475986bd0de6305c4b287630e8b24444e746bd901a4a143dd86bd1e8e285a39bc02f0046018c32b8e53176634745d68ee3176a359c23f870d0d47259420c870d11ae471c9cd91bb20c6313c28d87bd0cb71a8c50e46578046018c23f802f0cb60e5c3a286570046018c23f802f0e1f1c342b08aff16022c0c7718d391a3a25944b188fd11fe1fd483188290d4623243de88448caf0e5c011806308fe00bc32b865b81121c4c70688d3176a2eb47ae8ab51d023b8c19c8f191c8e177c4b28a41062e00948ff91b48aeb234c23f85750a3e471a2bac713011238344698bb5175a3d740538ab51d0210542ba465789c2195a190c32100cd195e08c92050d5a21fa1d2c087074a15821cbc02f02e60e5a1d2caff160212ac6b98d39067235ec1d288fc872f008c01780630e6e0e5c389865b27110e5e017802300c611fc04387370cae02dc1cb87a11ab21c3a32bc70d0cae158232dc08715fe2c047408d731a7217746bd865b11f91cde0178a85005e008c031847f1c1a2ed44748ab5010e0cec469855f1ee6353c6bd8b15003a02f454b470f82421a9a15ec70d0e9504ce221844706724be44b140b78046018c23f802f057a1cdc05b8e530a4e4f8a05bc73702661c3c33982bd0046018c08c83d70f1e41e40448713016e3ba239bc023105a00bc15e806308fe1cda416c1330e1e19cc0a7811916c51d1633983d721711cde7298bb51ace14a42ac470f80c615fe386857e8d3b053c902834f10fd15fe3a5802e857b04cc011806308fe00bc27084ed02320af42bf86730f460a6c30386598a4e4992303c3d7030a060401588ee8aff1c343e5865927990af60998023023213b427082bd0ce61e8c14d8297048a2f5c4108bd31d650af6011806308fe00bc38682bd1ca62eb45d98ee31a3a25944d891d8857b008c27681330232138401783d70afe451c67a41338046018c01780870d3a0af43038133121613942758da5031e04d446488cf02ce2fdc40e469d8046018c017869d0c0d1aa69368fb88c0f021c23f91bd1dd22bfc58084ab1ae634e4303833a8d3b021c011802f00c6138427681210d3a1e8c14d81870d52169c35346a9810e11fc389883f135e509447f46a7853642a40d381a502a61a867ff91828d3b1c3432c88ff1ab62eb44d88ee32185196638689af1366430c77690628c1b2e1c46143058b6e16e44a34063860a018c0178023007215ae23e8546860b00bc0318087060a15ac2cecbb51c1915ae474829902d110de25c874514390cd6291860c860b018c043802f00460af418281c709da05a47678eff14a614742388bb31cae0cd2182c02f0046018c04382bd060a04ce9ae81330a4e294c6c48bb312161cda182c06310da10dc017802300c60af404388ff27720c14458851d026a4ebc0b38d191cad10de017802300c60af4485886d066b00bc47f93b911624eba184c10718710c16017802311fe22c49dc82bd010e36242ae8ecf024e04b457f8e2b0956007400f83350e1e44720c7caa9010e23f48828bb5175a23a455a818f1af50af6043852308ca157c7468aff160212ac6b98d3906760ce46bd88ff27721ce400e8305024e0c220c7c12d2246007400f83350e1e0c5a031c023005e018c15e856b0046018c0c7802f073313b45429388857b00bc011818f057a0e5c270802f0046018c0c7859d011211f421b87a113e6393c4e689d11d2624b47ff88d3101e0e6447e86f3037a509a2cec08908fa13b493d938901d603c457f8b01095635cc69c83391af623f447f93b90b39063e0318023005e063c32c856b8ad601f41d18aca8cb3008c0c7811700c6022423e802f0cb2235c7298bb517522eb45d980a7156a359c67f8e811a3a288419c8c330d3a19cc3d185290ab21384485829717960924a078727218a27ba34ec089186611f403e860b2712082c2ef84eb16651966011818f022e018c017814f0afe19cc5b1457f811201f42bf86572711063e0c782bd80c6022415e418f80c6008c044847d005e063c93d938915fe2c042558d731a7219c419c8d7b11fa23fc39c801d009602f4447882d1c1d063e011802f031e018c23e88d3238e3d7428f8525082a2bca0c7c0630046022423e802f031e49ec9c48aff160212ac6b98d390ce2181e19c8d7b11fa23fc9dc801d017a16760258327911e29ba0c7c0630046)) (q (ReplayFast.packedGroup 6 0xbe40c880c711a630dc5bb8cf10f064a54623908b16f637fc69c808511ea177461988b70b7216ec1be8c39230e03ac62c40a1961215fc00d80c701420af403e80851d6a3bfc7678a4d1ae6119c239851f188e2dec56a918728810af6050807d010a006c06380eb01e21f245658d77170204c46b381e598b21e62050c0a1023b008c1e9811d012a25445cc815106da4f949998d2e823b0f4c254802f017a2e649e885331d260d0c10840bd87a60c6c0a9835b079e0bb4749403197320f4c01880b187a6492444b8ae2814300bc1cd801a80632ec46fe821a805727ec556401b80361424015803100362b64018801b109100c6017801b00620be400b8085026e2902018c02f0036008c5568509140a2872015c01b0a122a1200dc02f15d600c401780c7004602840f2808500561c4c5c58481123e158477f801b15fe2c047408d731a7243c470d816711fa20ac05e83268057008c0188121005613f4620402b8142008c01881e50f4600bc1e98d071bca34d40158293048a2f241c182ef023a0f1a015cd071a6a379428782810056078439b402b842200ac058421187a60d6c44b83ce83cb1e8c10881e5253e27048e2810b0cf610b40d38fff132908463d1849d19921af426793150526042c0ea873683cb1e8c0f2810b051602548b541e583ca254433d8151085a069c35041e5a4e648541498f7d085a069c3ee8e931f32084432640a18a8e00bc15e8031005e008c25486850d6a02840f2851319423a4c18c81d712960b4235ad0af051e18ea050c4a902a6054408591c5001e02840d18f2483cb00bc09088751a0e0c6469a8a0b12921b444128c3f014100c658486b503ca1eb40638023161a02140188481123e3bfc0c380e9053500c60118b0d0f5a00bc4f989d1139a24b452887671ffe1c9c01846b596121ad25aac0e906951ad60f287ad004600bc09083d31f2a3ed41ca86850c923acc30c8691172d019e91f831b02a602540ea80671e0a1cdc8c18249048e1b9c35e81b10d2a1ad464e4b0f875e156417e846306b52c363d1923f012a075478288c28e472704112810b2152076485741e5818e008c09087230f460a6c0c388d1010a247c6c381e4923f1c4c2408d170ac107961e981210f460a5c123888b188210246f2891f048e10247498245005e07941608de291a30a5c122895111a12116422895a803f23f47b98bad003e392a0f2c2d705b20924123840903c2079400790af21491c8e3918b09805e2bae0638ef08e4715fc3914a6f89021c3a391c023005e0a94391488b87a6375a391c121005e12a491981a514163a4c3688723014242bc4c347a99a8a0d46694857706a205ea35bc297048a091c66c8c5102f60b0c2bb41e9802e150c4458df318a2122c66c824703d1031e06380230d6e1e9e339904a8d6f031c2708023005e0fa408c8f911a520a94a0f414b822e0a5c1228cd9048e092414d923f105a069c35e817902960c7c34a86e103b9084e08b83e9042605ec04e8cd9048a0a5c14887a9072a0bb40dc8cc484270fa47c88d28818f00bc1098a6f0d6e1e9c17c80c706951e9e10980170f4e1c4c0178a6f010a138401184e712f223547b988fd04d603ac0788bb511d2029c95c820b15633164227497991164f24628874902a605445cc800f05de103a3d3c2130d6e008c4bc46b78426005c5378085005e1adc17c82a111aa09c47b946b7805e1adc1098017032229bc04284208d6f084c00b819114de13840118ab1036f27d400b83e70d6e3e446a28e511c9e1e9c0db4ab1986e35d404280c504d63ad2537c4e1042629bc5428ab115b31e8c011802f07ce048414b8245048e31442bb8d4505da512c1bd838a956313841098a6f002e021401780170e26008c55683e702422ac46a28a0527a12ac61f380170aee290c6288d15048e2de47228296950b005c01183db1116314424b8a7b848e04841b582970522047c3d481b894df084c00b808509c2008c252888b026e2124520c01703224c8a50ec023094a0f9c8f2488b8a860f6c2bb4213805e084c44584e91482287453785a71ca62ed44748d671e5a46ec075856d27a529be0118e0910db054c18d83d310da172618d81d502a60254033921510ae1722520c88b09da084c3d084e1004600bc4f98ca51c9e27444e6892d1ffe24bc04285a71c120f4c74991c311464ea2497c733101d222e017892f111620fc50ec7130902021470688d3176a2eb48e388e9014e3a046a78209186639ba445c92f010a00bc2d3888a930f092414b488b805e234c4c3892f04261e8c270802302420f4c14d81871482222c27284eb143a1c2437e88d309d625d476f808511d2029c6a78e6f040129060178525238d261e4978467081a084c3d1802f09c2008c09083d30536234c4c38a1d09ca222a50ec187005e2b3c532808511fa2ed45d688e9014e3a046a782031866074a4c3c7090dfa119c2aa840d09c2008c0178975111727cc4e88f91111525d6469890b251e1a343e78b54925f084c3d1802f09c2008c91f809503aa3c144618e53176a23a446880e91e59234614b882d092249ca461c1d50d4e3a4c39b82c904fe087a450c4a90e662702447c249266121b624e86bd1d260b3242ac4b515e520fe20b8419107d20be20c8964905b0a5c14d824723511af6248849d0811084e1098023005e234c35e8e0907a6) (ReplayFast.packedGroup 6 0x37fc67f8ec1056e27149bd818d126e163411590f687071f6c29c8017021e235c0a283e7091a24345c08b7b16ea2a645198b3f19fe0ae4296909d138a4e7c4f689ef038216e44c082e9928e0d345e5417182be04640638023279e008c06393c902be04641f3838318c214fc24586eb18f233640b882e887070e0c0af8119018e006c011802f0caa13621c1c15f0705195646983e7002e0fcc5bd8d39140a23d45b98ce51266242226cc023018e4f240af811907ce00bc252888b09b22d82309c9fb0fd1162e1f980168883118c28c8da883e3231c38981c7010a05845268a4b149e311c6f68d151dc60c748a99449086614c411682b103e209ca219c713038e02140b08433149e14dc4f08ee31b4a256c48988628867231c38981c7010a05845258a4f1bda3a047718e3921e251242378da510c6244c2c58fa882bf031c00b80851676006a06dc8d317b9031e01780c70036008c1f4811901b6051429388d711fa2ed45198d6705ea15741ae8bc281b7006c06381190046036c01784410866057c33985c91c1231fc220815f018e046401183e90ce641e438980db0f4219242fc8eb30b0600bc00d8afb15fe38cc74085df00d2506c09288d323dd1726048814d2835057e0178023018e110406d81190866006c3e5870d0fea2e046b3815f18fd1166332866711224fca219c3e927a24ccc2048de508c61204662853321c20bbc12f885311de215c7758a0f06da1164219415f8046031c08c83e91c1202440a6817a81b700bc00d80db02be3404a16415f818e057c1c1c023099d036e063815f0232008c1f4802f00362edc06d852709c2377a0afc441003600bc0af83828aff0fa42318481198a24a400482ef03461b920afc02f0882057c00d45538a56234c4f789ed22fa0b7c89e4489854a122208bc117176d136608c83e911de02749e044cf82322eda220c0c7005e110446b801b0a4e133c9d9801b028a00e408c802307d200bc1c88f9106ba0bd45648d1d07e619cc3d089f3231a3aca267c0c7005e110400d85270072046401183e9099e377a268c7db138a45dc06744cf818e00bc46b801b09c213b406d848580fa44ba06dc6730f460a5c0c2818101b6401a220c01b018e0464011802f15ba0fa4210cfb517610fce3e5807d0fe909b60838164818f031c13643dd893a3caa1dac0850e2612041e28b27176a2f6487885dd11fa23fc4b2896318ee1b5c42388b1135e0c9c4d68ccb123e0ed432a43c5890223a40538d6702ce08241549386818f031c0178ad300350e0e3e5870d07064e6c9e692071192233c45b8cca87071c3457f8b0116063b8c69c8d1d11fa23fc83184850fea22dc458877b135a2112063c4e109da0484063415f8f961c340af939b279a11a446488cf116e242c40e40c7803604d4017852b0fb638340638bb50f462a6479f829686c3205c8d84355820e059a150c1070e7d0a262958c011606157c6cc8441087e27bc4668c39020e2f8c0b2426d80360a6409a816514a62ecc9e3424b826a05946b98b01149633fc7198ded04964a72132c07d2249092e29587db11a6314c698855f13da27bc2dc840d097647ea0f2c51d0ab9052e29587db11a62b4c47e89a921e5031e3e5942315a6234c4d990ca80630794017401b818e005c011801b07e60a840c8802f00621bbc17c4031818e005c011801b07e60a840c8802f0062394c5d98d1d186e052a018c02f0046006c06383f30542005c0c88543029e00c45d98d1d186e0d52109c01703221d2a0a5c5090425031e011801b0f4e151c0178265018e092c386826d11ae23f45da8bb31ace34740a592d52366418c62783608297008c00d8cc50f5a1f9c0a58ca10a0212440d88c9d16fe474c36f91a284db00bc12580230036331406383dd1bf6437408b831b03aa1c3c2318cd513820a241ad424b803600bc12582658036008c3d3802f04da031c537826486fb111c949435582320f740a7821302f6341c66c8de51a6a0ba2193c91708ea2592188c46927ed099600d802f04da008c08c8dfb198a0fa40bd8d29028e0992136c01b004609b43d342bd928e26144f4426d805e09b400d80c7007201f446b8e5327362ed45d987c31ace347442085610fee249c8ea426d8046006c1ee826d054319cc50f855301224372136c02f00360a9401c401b805e09b4729801b002e09b4042861284db006c00b8023005e0f6c2a180851c1a2ed44748167024a07969e483ce806323f44628b84803700bc018801b018e04767068bb511d2359c6a7855d0ac2460428f84751b4a2b541df816502561a7a062d10b110617ca018cb09018a00bc4698f73006200bc469801b023a031c07580f11dbe23a46b38d4f03c900c6062801b005e00c446981b701d603c40508ede836f234c7b940a191d2359c6a78c59101100c601183d30036028439984a90b922e645d88dfd09a2086c1aa8e93006103160118085095201a405088f3044e228400d811d173200c4749842d111500c64508b99095208940eb802f0a820844202836b185243fc2688031078a1362050c02f0036028415e80c5002e02140c8842111aa0a8487688fd003e09b45da8b5d014e454a062c02f057a028400b81910036008c0db80850f0630dc0628d7916f606240978129062106de28581b6857b028400b80850322006c01782f90842028400d802f002e))) (q (q (ReplayFast.packedGroup 6 0x359c5ba87591ea90dce0b785f90b6a003400d87cb026a19845a18e3311d22dd4574816702ca1b3c009829923e628ec524808d000a039a197c02f00af235c09b805684b311d42b0421990ba172a0efc8d7026e199a0b7c01b0bc2006c2f2415f8902248207fc50f1bad039e00980fe819701dc03590f4815f149c3e5807d07e6427c68f8b8103ea2a6424340638106169a02bce53007713e4331400d80ae00340318895140200ec00d83ed06e647e201dc057002e00343b5803b005e2354187853f0322385202bc00d0ed600ec01788d50a52015c0a287db01ce220c3d187a10d8a13b45b780af15fa2bec6788ded1aa24a54243915b0a5a0bd41d7844d109a077c4a340578036015c337802f007614a4006876b11aa039c39788830f461e8460284ed0aba2bf457d8c4719e2354494a815f106622dc439816f02fa049469482f5075e004466680cb018209e20b7c01b0cde4482073c0570076057c01c807d2315015e01d8529061e015c031c03b005e00343b58218801b006c006866f00c61354073816f005e00ec3ed81450a7223540af913b15f637b46a88cff2682121c17a83af24c6285c26180cb0386503c44e81df956e2f020b7c063001a077c01740e78036018c397800d0cde20347ff859f1c81018e031801703221f240178f5f0075031e34381d280c700bc0068489007600bc00d800d0cde05bc03e8f0708fa044c478400d80760c3c00680c70a7e005c03e8062801b00ec1878529001a015e0af803b026e015c041847d1dc1015e00d872f0a021362006c02f0076031c187813700c601f402b83f901ce003401d40638f9204dc01788d507522b2c074849880af00ec09b830f00ae018a063c02f003619ac109801b0cd61f2401d852902be031c07cc07d2265031e017803b07f2006c09b866b061e039c006c0c70019039e01d87c9005e235400d8b8d1eb2199c565860b0b19015e01d85290f9200bc46a801b00ae2d0c5c08c030cce199456587f303560e0a02bca331ace21a41d7403b807603e400d80e70e5e19ac26a8883180a238402b403b81f2005c0af8083005e274c01d40f98036039c33580f90f4230c207cc0f90036039c335803b02320f5c3c7814b10e637f47da81131902086c28b84cb11de25c20a5c3d70232006c3359173094503e6017803b0a56039c09a87db11a603e43d089f30532059494e8a4b09c233fc69e40f9805e234c01d801b01ce19ac5c685970bf2052ca1987a302421922073c32f0cd200ec00b83f301ce049400d81190cde5152073c669005e234c00d832f1b5a04645bd8b3f17022a64339803b0f960f8433786650bf219ec6738c5f012623bc1b680e704520adc28c80f904b21d6c324467b8cd2046419783e1003619bc0bf8149177a191a339c3e1003619bc8489163094519a601d832f002e0644896815e865f006c197866f02320f5c8ba4655a2c606122a6cb7b1a722e046b3801b005e4f5c9dc8969275d0cbe00d854d007601f4197909e8c1f14ac3e68d1e8a9b153401d458d87061fca2c5c8b1116e1f2c4d984e509d61fcc5c08b7b1ace34e419a8e57275d1536017801b11a6508c5c685971a6250543a083831bea44944d9829887071b2434c90d68077006c01d853f070624c229fc01b1651136600d866b0f464a421c1c02f003600ec397866b09b214fc0af83830f4227cc334880b1d66190c3ee8fff01d20364454892d180e49ea1c1c4ed27122c046b983828a7f006c01d872f0cd604843d18b9b2509136601d84d902be140600d866b195a13b49e38bb511d2359c733923d08c6140400d872f10ce006c3358225242a07549a385cb17291406034816702d204c41df44d9803619ac062872f02421e8c9428b230d22069c361867b12de46fa01dc03b09b200ec00b8191005e0be4280815f186e2e045bd88e9070734e41c1450187aa005c3208509093629ec60e44d987c20afa245c8d30f924e7222fcc690fed018e00d8735005e363425487230362018c280438381064f5c9d293b9111205a41df8c3885d30f542a180170c82142423184a5183a020c22f42bf803615320afc01b1b5900ee2a387c9005e234c00d873502be00ec0a98151173207f400793b502e34aac0d181d7271d057e15f80c7807200bc3e488d30036432c47e939b0ee21df45d48e3319fe435c36586c91cfa279c333865f0a3e022c0958be5165a226c307403b805e1f24469803b1f4a432a01dc02f1416006c39a80c700763a4c8c1815f03b21ba45b392a50171057e3f090af05a21d840eb8d07052d031e1cd802e8077143c0d284a12465008e0a681828037031c00b801b004600bc0af811902e2051408788d705d200ec2c587cb17022dec5ba8a9914662cfc67f86670cca16e41a6c52d0a7238e44f682b90116226c0e0834d17cd0ba6174848b02be046406386732876006c0b8802307ce061480380dd01be0e3c32486470f362e5a174c0c70706318421c84e10036057c0118171021e046400b802f05d219cc500889525dd0ba63ed853911ae0514486878316ee2e045bd8b7519e22a645198b3f19fe4a54296909d138a4e7c4f785b905d10e0e0af802f02e2006c08c80c700460f9c1c1848b0ce650ec0c28fbb200d122e06380170e2600bc0af801b0fb605c429c8023021e235c0a2890d18262ddc5c08b7b16ea22dc4588a99167e) (ReplayFast.packedGroup 6 0xec462802f001a019c01e847f11fa2ed45d68bb31ace3b8c68e80af223202fc03e90df12ca1f0c3de8372817f006c33792c90036168c005866f017e229432340af805e003401d88c5007a23f45da8d6708fe006c033866f07ae158427086ad0722317c1e1817e807b019c00d866f07d200f2046c01b0cde02aca0d83e90786449c477406780ce09c4017406780ce0404057808c8203019c073c16f0119019e017803b118a00343e4814900ce508c29581010dee1c0c0738b4318063dfc4c481ab11221eca0a4c02f0076231410c4067807623140a487c9005e23f45d98d1d2736432c48686f30ed6019a0a4c01b1b1a0f4c01793d126663a4c20486bd1bca02f41084067803636340338d0709fa12440d840bf803619bc8c28112807700bc01d8212807b02ac0c2403b817e1f2c01e802f001a00ec03e83f3090235f468f8b7b16f213842938d391dc6052486f854d274a430c9e688c9105218320a4c01b0cde1724649403b817e00bc00681db08fe196401e801b015219bc01d83d702fe05244778bbd246a044c32387570e55076e01e801b01520c6205fc03d075202fc03e803d005e00340ed81e511ae437c47e87c30f7a2ed45d68bb31ace3b8c68e837321850796006802f007a02fc240801b0cde0f5c0a784f902fe25c41b68c5e83b7006c33780ab07d2506c0a38d290b460bbc24c8646817f006c01e866f007600bc00680a9259248142d19235209605f446b86f30e4223f43fe8e9717661b4c691403d805e003401e87cb026a02fc38b801702021bdc073859c817f00f43e581db005e00341f98b7b167e2e0454c88e900fa04041f3813504ca19dc5748889002638ac06180bf0cca0adc46b85192792243c1e48c511bfa1f920edc03d0f96005c0f28101805e04d400691250fea0a645c08b7b1ace039c59f8d3903b61a2c9eb8b2f0c961f5c467810083cb00f43e58017001a1bdc0738bb5278d039e09a800d11d2359c574816702ca0a640ed8b1b1eaa47545bd802f0036432c07388cf008e170a0edd20b121609640ed4101805e00340808f5483b7242c0f28e5681cf00bc59f8d390cc2076c0618a4701cd00f6017803d04e30a94017800d002e11fc3e4827127361fd468f88c9119e2e04244911684e300bc2ce800d0e061bdc3e484bd005e005c23f801b11d22ad46b385630ac24f0c47e90cb17522eb47198ee3131209c409884c30b862c4c58b800700f22c52261c817109e212c199833912ba105403c89b11c5109c60178bdd02ca01e403682711c551226017800d16f62de469c8ee3091223fa25ec00d002e11fc01793c311fa432c9cd8bb517521bdc3818ab51c66199c32f898902621d043468a2300f23dcc00e833a8913259441484b5001a18344d784eb065f0df44ae4329805e084c0b7c02f0aae05bc19487c3001a120409b802f11ae01f400d88e9014e28cc6b388891e5a46ec9c38561120e146c1978b17152e170c060884f07550cbe5348da5082e010a194c02f11ae086686f800c82df00342408137005e235c03e801b02de1ef419782190fee0ca447d8bb511d2359c4448f2d0ac2030c13889071c550ca6017889127b204dc79681670186032a10cc02f11ae2dec69c85c082df077c71a87f4807b151c01e808d826e00bc46b8017001a006c2d38e53176a2ea44748a331ace38cc79691bb0026023419786670e8e030c3088045075612f444f80cf21fa192a046c013008e184404680c114720eac5518df6807b0f4c00d8d8d002e0194924815102a6003c2d182ef007a14cc26681a280cb0f4c76a821a807700bc00685b502de17e410c806500761f2c1948a1b16f62cfc1e8c8d30cbd0ca6006802f002e11fc32c8328876f149c8e34329803619bc1bf403b80ca0034017821902de17e42da803b00fa120c19488d711fa2ed45d48bad1766359c7198ee31a3a197c4b287c30f7a0dcc1d4c3ed057d0dce03e8563271246ec3fb851b0832196a194c06505b70f5c15f403b803619bc01780a9240a05f446b8125007623f2032c065005e0864006816f0bf216d43e5813506e6198400b8b431c6611fc4748d67175205942b088ff0b160a62032c02f0b6a05bc2fc8057054a0192071c36d098501960068219002e11fc017816f003613e41d4806501c60b6c03080df001e168c75987fd220d019600d806509aa283c1e48061115a003c8838b9c80cb006c032885f0652172c22986e71e91096e1b6825a875300bc0068219002e11fc27c816f0b6a18e426580e305b601841d485cb1046207c61084890d221d8c28043a98bf216d4006802f0d1e1a4c6548821115228341d489c685b70f441b688ad0c321d743b282d681c70edc032885f0652172c203840303ae1a4c373918305b6038c12d44cb82de18e4017800d0432005c23f84f90b6a132c50783c900c222b461086930d221d8c2e5881f0912140650689c689f314640bb44d581ca054477544cb8036178c2f3806510be0ca42e5840708a63f5c3478693036210ac9f2838f098722b430c44998036446c08944898bf20ea21f0ced5079108662a3821886e705bc2fc85b50f9604d48db83f28433006c6c68219063319bca08421986e616d40b785f9065e0f4c00d8d8d07c214cc99993d105e20bbc20492490b8a0c64030821887c305bc2da85f9002e0ea6017800d0f92234c32f8b431c66)) (q (ReplayFast.packedGroup 6 0xf616d8067005e030401887a111a6006c33580c51eea0f4c01e93d126663acc74984090b46379496183ce818b019c01782f9001a030424088d3265a03a40068481005e019403388d309c2031404191c717ba149409883bf27a5031601887a1003619ac32482131fb600341e993d1072224ec0718763139d030603380310f42006c398866b250a1a444068b23018a00bc17c800d03ca190c01e87fd01b1008e62f802280cf00bc469800d00ca006c018866b00ce04641eb9079057e1f6c060852b09da12042ad8afd15f62bfc6238ded19fe345455789ef13da25144c080fd1d8622dc08584ce81fb003451e8983130a019415f87db22b605bc842870b15da4a3c522818b1456007407e416f80ca0afc8ad8119003600c43358069002605fc716812527dd03061eb8119003600c433586552875019e017806500ce04d40e387db02de005c0608bab176a2ea45d68c4711d22a647198cff1dc6420c0b08d310b2e01dc0f181f900ca0c743ed802f11a6003400d8ba711321e2473d89e7134625720f1c7db00ca13bc27381ff1a1e4f141598c590386182413388ec818300bc469800d05be05bc00b87db00ca071c09a88f51162078c0608161149a292c5278c4719e238cc67f8ee3063a07dc4a0894308b230e41338c5c83ef279c4f78985134e268429b92550dfe2b02060c13500ca071c3ed816f002e078c01788b111a6003403b806b03f207dc48b818b042203044ae8c7104f90846032800d003600bc4a08943187239541338899273e2cfc54441f78fb607e401788b111a6003403281ff1a1e0844060827915062a1c6f68ee3056607dc4b140c1935a269c06042118fb6019400689411286076c61c853104ce423a0ffc7db005e234c00680650a6e25148ac925d13dd07e6032800d08f611bc0fc81f51a1e49ac13941e3805e22c4469800d00ca13bc27389af1352076c4f380c118062ff44748ee302c207fc4ad41db92823c8a060d0e312b9019e01788d3001a01940ba81ab00ce120c0418e0d1eea39ac5ee8bb517522eb407880eb02622ad467f8ee3152e316419c8ba715da2aac95080c080cf150c018801b0fde00bc1e993c912f215c403383ce8357019401788d3001a13b42408561160235cc69c888927ae4e9416f8c39077e24f20bac01b006219ac006802f002e281c062416f80ca071c94d414b8796344c5d34121863a31ac8b6411789c613a45674103824e44d2032c12100c903063e7926c80cb00c43d1801b0cd6030408b80650ce6040c0a54065822e00bc469801700ca020c2d88031003603043d1866b02972e6c7ff4117822e00341cb8064822f0304018801b0cd6003401781e30b1d0306017806500621e8c00d866b018220344698117018619cc09a8c0f17b9047e053820681830034017806508fe030446b83b7022f00c43d1801b0cd605bc4068c3b0e4a09249be8297085a2e740dc410b805e00342958b4481b717bc0be40c180ca00bc018814b018204d40ed8c0f01b50306085816e80cb048406080310422030c0328fc507b606ac3d18509052e0a6c3b082a30716047c0ba40c3861e040a032c01b00621e8c335880d0062006c38d8725018206ac28480651fd23efc6288da8818306ac108800d005e030401880c3022d0306293938715f62c046a88d7311ae051406083ac83b700c43d1801b0cd62032060c01b018202ac0ed40c1842206ac79680c11a8222247154213803600c433585a11d65019600d80648187084409a802f0fb6234c061400985ae002483b410b801a120400d80310cd6163c3d1802f101a1bcc61d82490426042c0a982d705a6146474981bd270e281c2898aff052a086668a81870409084e124937d052e061c270842d0ac23a4c57f942b1fe9084601887a3003619ac090821107ce142414b8249048e30ec628880d058e15da108c031003619ac090858f0f46003401781e5101a30ec1248297140e35620f2c01b006219ac006802f03c73ffc5038fda8357006c6c681ab03b70fa425141ab803605bc09a80310e621e8c335880d0f764f0c061c02f11fa2f745da8ba911d238cc0b286650cce004c06180471c5505be00d80310e6213620a4ce870cc9039e5408240813302642e380e68203014472a40e78636054c0f140bfa3021d3a057c51f1cad02966048994811b0b0410f4031805e0a94006808d002e11fc017803102322e6401f812101d24f0c47e8f73176a01e44748d6702ca158409584e309d22a5c8c08da4811b00c408c808d002e03a41328031023203a4017834b007902360188b99007e046409080e9001a02343e58265026a449457486f70e06292c6b98ded16022dec90587f30ee243945a68ed727a60ae42b0851d0e210236018811901ce00f65cc801b01320c6c1e981530076302c43d403b87a6492474993df078d00c6017803b118a00f400b8191011a00f400b80310f960522018c03d0062005c19483a8806300f400b8191007623140178031011b44bc01e8017001a120c0178191007623141d4808321be23f45ee87c30f7a2ed45d6812b0262029c77182090416258c22692b2806300f401d808d002e06445658b8111d200c446287c916f62cfc7bf801703220994444909f15d2004c90c4031807a4f240188c510e92103c0a988968063150c9e483d5003600bc018806782a605440528210807b) (q (ReplayFast.packedGroup 6 0x1e74653863b242a10ac1ab8394852700340428e8d124e0a4c45c86571ee50a6600680f50531033e2338473124e369440e8abb0b72033c331429f801a23e432b8f130b0e1dd43c394010bbd0a660068d911ade3b3c2ae8129025e22e403d8b011446195c5d74271802a14a41384293a7e200345c785f484e300340b781c504e203ac27284eb002a235c09b8f7b176a23a45198d67075e00342af8a37087a2b52138c1c502de03ac006899902dd099e0068d6711d228dc8d9420f801a021424087131fa64e1c6968aff030e3f920e2c16f002a083429481c4841b003407a834a838b071400a816f1ca62ed46b393870f4a356446841c582de00547298bb51ace32c4006801502de394c5da8d67270e1a0c0e284e111a22fe4503910a83f3091c35e41c5801a05bc45d8015026e394c5da8ba919fe359c5d58cf111ae156418882e70389071e2b68ad4838b31ec0ff416f98fa00340b789f7002a0fac0e280f5038d07de6128391072a2094455857c838f3cb45258d51026e14a44728d9109c2490a0e2cd590f4a309498b829a82df05bc63e41ab8a523c9c0fc8d7316020c420b7c1c702de13b4938801482df05bc0d581e3038e0fac00a81c503ee003409b851911ca31ec2708d0709fa10e40fc806900de01ec90a9273036232747be8dcb17f21bcc7a681870e7a223410682e704262b145648d5104b23a045a088bd04ce16e410785d484cf00341088ccb15da1e1412fc91515bd084e006873d11ca31ec1d682130b72250412f8b1d179a17544ad8c9506be28d212fce3319fe198c3b489e884b32b0c5638cf117fe07fa109c3ad075e16a49ed4211801a161c2c28e84841b1564975916883f3003409b88e518f63c9c5268a4b149e35cc6788d511c6633fc7408b01075e156417381f903fe08342dc8c99041f187c331420d801a0c54512938083ff003452f8785251e27a44aa89b683f300344728c7b0b76198c0fc8a5f0c3e17620fcc00d0c3a17620fbc8d10f3e1e4c5fc8fff182e33e44e091c505063eec16941e5801a18943138a5e838f00340b780f5035614640e281c683c7075c68380e0838f003400a813701ea03cc07688e518f6071c034806f0ada48549398a9717f23df446882930e7a13840c38c9515da46cc3838785068e2bf20d5c17f0d7a06ac0eb82d50362453410741c7801a04dc07681671b9e292c6b98e33160246ec420855f05ce2b54200876f157216ec1b485fd0cc507161f586bd199228b20d5c17f1a0e102407082c91fe105fe27e824701c205d6014864c82df005429480851f9a4e1a08cd0a9105a0a5c0f080951a55044e0068683195903c61239315052103ae00689f301cb1a0c80240e393ee1e944e68445052d037e3d28296819717cc8858bf88183021477f40b187923bac74982f3258501961e982ed05de019474992c324410056006801b002a0be41e993d1266610246f28065071e0e541b68dfd1ab203d45d88067160235cc75a89510a65019e2708a710ac20d6c240895080cb379474983d305de4b0c92483c71bfa303200ac015003624cc0338dfd06d63144606800d002e190407a80850a8622ec72e8125171e058200ac00d003622ec1e9801510a6019c6fe8bb1104a0194612406787a60e3c177834325860b8c1e3406591fe2ed46b38a7109c2214c1e98b8b04be0bc41c7836d077a25441ad401587a600541ca82ed05de4b0c9244015801a006c45d88ff176a359c4748bab19e2311c1e984e100ca102c10d850f1bfa03d43c58e051762406413c89bb02d200548b284c7053d0196006801b117623fc5da8d6714e213841e98e932492470c961815101620bbc683838f1bca37f41ad8bb11716254201ec00d0bfa26045ad4031801a1c4c2c38c771d623b42017c00d149a293c6368d1518360714813401d8bba2c9c6ff8d6717aa156c4f08962803748ac1e99226801b0074018800d13f6019a006c01d0062006c017803d001a19ac1d4811907da50ec0c2913718be037c06e801b006219ac323821b071e168417d402f807a00bc006801d00c7018c00b400d801a0304071400d807a00741d48137005e006c03288d706962f7407880eb061a00741d4801700d6316455e802f001a00f47298bad1dc62ed451981370036235c065902f06b2213c29782aa819700bc01e8e53175238cc00e801700ae077c3a380ca818b257c4a18042803b00f4017800d00ca14a4072801d018a1f6c0a2911915f637b46a88cff1c72456c29682f5142e036e44e820d13210316018801d0f42031400d866b19ba046475981e50226203469480da803b0034072847f005e00f429488d700ca00c400d84ed140e156457e8afb1602311c6f68d5119fe34e447b93cb116e05bc3b588830f361b148aa87db028a2dbc71c82b722ee3b0c9d08e7103b6007411e8a2a82df00bc01e800d01ca235c294847f00ca13b42ac8b011a7223dc45b93cb15fe3b8c57d8cff1bda281c062801b006219ac66e8837192e051471c810b9d8203f6385916881cb0314071c01b015600c433581192821036623f8920818b00bc01e8b55001a00bc01e80c500621e84187801b0cd63acc0af8b22818b00f418781ab02e9019e00d8ddd001900f601e803100ce1e8400d866b02320f5c08982130c923acc4778bbd02fe0394617912b015500f601e80c1805e234c0328f7115d1) (ReplayFast.packedGroup 6 0x29345258a4f188e3a047028279030e08a41594199801a13b4138878b272632c46c8806f00f62bf457d8b010256311c67f8d730d3e288c126827914fe4e0446f894122fa27a43e789850485000600685250a3e1464276801501d21e2c8468001024a04c4095819915aa395c567840118b22a9455c801106260d8c091836d12e223140e68a89151a0b5c8ed41cd801a2a043c58c590b121c1459e82792116090c16185fb0f9e078432f85b92701066600684ed0f16245c0ca8a8715163b8c5f989b913ae25720cac00d024a146400a840b1cba231448b812b0262149428f84ed0f1603a47028279032a316454b8a23155629fc18982430d1639e40f08bef04624e02000c00d0a4a147c276801501d21e2c8468161149a292c52788e9188e33c47198ee31c0a09e4017800103322b545678a6b154a07341898d0305ae08ca0ccc00d0a4a147c276878b211a107c0cc89b90bfe276c4ee8664800300343c584ed188e09e46788001000a066453b868924ad066600684ed0f160cac0cc841f116a39e49fa8ebf0df6257a017c00d149e3a0468a878b0e26454c78c87b5005d08c62dc894116b102c61f590e106b637346ca80b08427003403d806f042613b43c5908d0ab62bf457d8aff188e31b46788e3319fe3b8c7028279046231ec5b888b51d861f3c14592db0e0e3d9a118c00d0f16237c46c881d144617fc11886310ba645a216fccff2722340a16dc95713d50b5e46f85b910a108ce006878b14be22d49c08c391cae261411992f313710b261f58dcd12e10ace1598fff1e9a027c11342b385ae193444281bd0de6305c681873d1c6e177a109c00d09da1e2c04287130902156c57e8aff1602311c6368e811ae6422c78c8161026204ac92c902682df05bc3d289f7002a03a410985291fa607e44078c171ab227344c98dca842700540b783df035e3a4c10941f98f4a3ffc7a68d59034e00a40fc933684b300342fd87cf1d5d084e1ef87a513ee35647d88515139a0c6c4368fa7088a29420b7c00d059205bc294801501d2239412c821309ca13ac15588bd116a26a40ed89e9239e300a155c00d0a52239409b8c7b00de2dc48e78b3884ff1f3c332425f8e0e245463b89b512be26040ed4213801a005407482590212239403485291fa64234109873d0d121f3c60b8bdf08c639b2109c00d002a03a4037852911ca04dc63d825904fe22d48468fd31f62075403d80690556118c1738469138248549398c9d0de63d3460b8bf9030e084c5648d5116820a2c2c2825e8557003445a852911ca04dc63d855915f62bfc7198ee31c620a2e006856f055509fe0f0846905650966006852911ca04dc63d807b00de1dcc3c2868d0ade288c145825909ca13ac1638bfb17fe31b459f827e851700343c28773117a22d44d38ebf234227a45f6866284b3003429488e518f60a2c2ac831105ce096472b835f07590a2e0068afd15f631b4719827f8c66173c331417585aa087c145827f02e90b260b781ab802a3ec401f800d0a520054074813711ca3c9c0d58267149a292c27284eb18da33fc1638f1716e222d44d481db13d10b1e00687730f0a26ac3468ecd13d10b0e00685b714d631640e685890ad10afe7e08660856700345b881e1167214946c042aba342198a133c5b70faa37a20f0c00d14be24e45b8416f802a039608d8fb125863f1a00ac00d003e005c042801501ca06440b7829314ea2dec3fb87f50eda1de44b081870566080c21f86d51db2014491b92b882df003400f8017010a03940b780f503221e047f687f682df003400b8191270641545c080a702de005a0eecaf509e10396006801f002e005407280f503ba4f6475a41dd803e04665018aac81cb003400f811903ba280407241dd802a007c08c829314ea005c042871302df153c521411987ea280c572401f801a00540b7826705262a245808b7b003e03d43c090630fee01f408c81dd10d2235c09b8f2d1b160eba0eec00d0f02148496693d2823315742b0827d0a42146c2088d98803f078400a816f04ce0a4c5808b7b17aa0aac0ee84e1057e118c00f87f70de601f408c8b0503b20e74112401f801a0aac15f8555081a118c0f0801502de099c1498b0116f62f540ee84e10ed61db43bc8119010a01f42338af3096e007a160c13705e9007e1498b7b0fea23543e28dcf15da007c92342bf802a099c1498b0106910ace042807d04150786006801502de099c1498b0116f62f5415581dd09c222ec3bf87f70de601f437a87010952270408c91c50176091414888d7034e23ec3d78bab176a1cf463688e92572325428341dd89c21c34831876b0d46118c24090a9105a0a5c14d81e113820c7c8e986e10dc60774161846085570054133829316023982149c00d1ae634e467b8a3711721f1a133c00d02de0a4c3c0801504ce31f48318b8111d2359c8dd922485270a4c63e42a580fa082c10482991ff6176c0e94299841608247fd86d90bad0a4e00a8529002a05bc14981c523a2418a149c00d02de099c00a81c520c62e044748a331ace28dc95c855f23762aac57b8a1508ea13d425b829302ba316a149c16f002a0714906427189020302133cc7d02de00541338b8120c607161f5832c82df0054294800d04e203d40e2816f002a0a6427084ed09d2138c14982a4853f4f4c72b829e854b00344f984a9106a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c23f85291642158c69287bf0f8a2c043818aed1ae608522ebc20d00ce03d42eb85f388fe24aa2ebc20d01ea3cb45298bb31c1a32441eccd931829083603380f5041a0bcc2eb847f0be61f243f983d91b662e0403c806d0a4a23a49e9893502c917ce23f82f301ea158497e8efe8b5f1f342d745d780ce083417980f5002e06447fb420d841a32444fb83e199de3b4a0fdc94103f6258a1dec9f714260f8c2a1850b1db5083603380f5041a11fc70688d3176a471c7b988e91ace147c292807900da05940a89138877311fc2958b450ac63a348e382f105862c0403c826d919a35cc1368c38841b03d400b89fb05f2120c0418f751aca05a45c888c5119a231c17e83d50a16293c1788b51160e243c68a84ab154a2a6c19d82dd071a0e541b68dfd024639dc00889110bae497c9ea406780ce320a094c4b70581019e10680668203005c0c88a190fee01dc0358b8116f623a469c81650252288c306406781ea0ee4033810105e61f2c72d8ae88773040417980f5002e064417c83db0fee2e045bd8b7511d22cfc67f87cd2106142c2fa857708c63144259813511a634c42cb84a70be60d2403b8a2317ce2c6c04590cc82030834080415188ea13a42b04101820217e407a806787720f84462825100ca0f4c3f188fd1bfa2ed41e3838d1ace0544033425187a6379418d8c29077a18243028825071a228c3ca82ef0812003c1288cc087730f4c28c8e931e16144417683b907ba120427c43e187a60f846f286050c0518261e986088c1b23f447f82f10cad04062fc8ae914a62ecc5258cff1c6637b429581a911a6314c69893a505e20b0c55781008c1337941de8faf0c0b144470e43b987a60ee2301cc290bfe21dc3f545ff9bca0f4c20493330bfb0f4c2048e5d06d6034c1c682ef024517ee07a8b908bf327ec55681e70c2517d6285887b1f7d17ce3ed813511a603d40b08a4b149e38cc67f8d151a62165c25383cb069242143858b4d15da2f9458b808b219a27b40df921320f9003659b800c8827104c006447788ee0032173c2e700190f661ec800c8bdf381400645e58e3e00322f1ca11001917462e8800c8bc3299c00645db92fa00322ebcb4b0019172e3b7800c8b9328a400645c794ee00322e2c705001917063c6800c8b6b20f40064235846a0032047c08f001916ce41a800c8b5b16b400644a7894e003212ec25d00190cf619e800c8b63185400642bb857600322d5c5ab0019169e9c2800c8b473c4c0064215842a0032236c46d00191686301800c849b0934006459f9892003213dc27b0019167665f800c83d707ac00645939ef600321c0c381001908de11b800c8b231ec4006458d9fd600322c5d3fd0019162633a800c8b0f2374006458596ca00322b7d061001915a66f5800c8aaf4154006454f9a5a00322a6cf170019151e732800c832f065c006453fa0860032299d3930019149e64f800c8a2f4e04006419f833e0032283cb7100191406786800c89bf423400641238246003226ccf6b00191356341800c899f19fc00644cd8d020032265c7af0019130e3db800c897b186c00644a39836003224ccf1100191226744800c88c339e4006445b9c9a0032167c2cf00191166787800c888b3c74006443d8c420032216c62b001903d607a800c885718b400644118c4a00321fac62900190efe3c3800c876f1e1400643a98b0a00321cec77900190e5e311800c870f187c00643738c4e00321b1c5fb00190d7e3ba800c86b31dcc00643578eda0032077c0ef00190d262ff800c81db03b400643438b220032194c58700190c7e302800c863b17f400640f781ee0032079c0f300190c662c4800c8623164c006430d8efe0032179c78100190bc645c800c85c722d400642c39166003215fc62f00190ace318800c851718cc00642718c6e0032121c78b001908c631a800c838f325400641958b6600320b7c8bd0019035e45d800c800300541f58001035e27dc06b85190a5234fc118838709fe10246f289030791035e006801502de00044fb83eb01d2065409b8f2d125623946c88a4d149611a423a8c7b09c2138c6368d5119fe2b546d283ad15760d741c682ef0afa048c4bf80bb13d215b41b4894101ae224c60d4195802a0fac00081af1d2608c427084ff032a10240428491038d08c61f581cd24924b0c6e580331e4107361f58d951b9a3eba06bc00d09c2116c48887870eea05845258a4f1c663a047718199169a4f4c23480d6832b00540b783eb000206bc74980e9039a156c57e8afb160206546368cff1ae605840928131025639744628d9505be209c623800d16e209f413c81e1247632545d186310bfa22fa0f0c7cf0ea107361f581af1d26118c24081c721fe10241b584ff1f1a137a0e3cde503ae02c4518809f1ffe0b620ccc00d0df616dc3ea82be832b00343c3877507d603a457d8b011ae605840928131025639744628d9505be0bc43468a230022048c1b683c7071a379470e400182de000400a80e90a520662000c00d02de13b400a80e90332147c2928001032a2a246238d7315fa05942b0812b05ce071a0cac00d00f601bc00a80e90332149428f84ed04e21e2c13c819502ca29345258d7318da38cc580856105ce067c3e78a76832b149428f812b032a071a000c00d002a03a40b781990a3213b4138878b07d600040b4846305ce) (ReplayFast.packedGroup 6 0xcbe0b782e3135e0cba1a7c52911ca04dc2b18afb160235446b992d30643151c6d242198076320c2d68b811ace23a423f85630ad215848c0851f09d608646d241298316343a086c6530fe502662a384eb0b31019e175833080c7028c0fe92c3069d00ee03180990076019c1878529025204dc47287c9064211fc2b18b2112562bec208810c8643071479d905a85b735643d581a7052905e61ce863e82531e944fb8c9119c5026604c812900c605e423f856316022c0c6b98d1d0ad21f241568d1f011e1bdc57682198a8e04ac0988a9682f300ec64141758d7a06c204cc03b0a320b6c0338d5915f204a4031851f0a4a02645c081791ace05d20bcc06700c604a428c82db00762be46ac851f0a4a02645bc8ee317022ad405388e916ee31b4677855515e6105c20c84150816320c0ce81fd067601b410c80e91cb23ed4999840912ca1bcc0bc8d9b262a17a4141874c843315a40b2812b14462c444b286f70e061a3423683570b160acc415859a833b01f4041820a82eb06742b040998f92086450d87f50fe62b540fe86f30ed6102c14a81a3034e4b0c007936703aa3d1411286e701320c84256417180fa0822094c03b1906019c64887a513ee4a04041806319c604a46d09386825300ec0338c910f4a27dc031852b19c500ee031806702e213d45da8a331ace46ec01d855f0aba11d4094403b80c600ec0b884f5176a359c5d98d1d175a3b8c5d48e33146623a4033851b026e235c10c82ad1e5a059c55e91b301da03cc2aa81750dee1c0c3468a23008a011c1d593ab0cc505d610c8af702e913d67298170825304a457943c5840a4e1a156c357204105d641784f482e3019c0ba803b00c60f140b88e0d176a2ecc6b38d1d2302157c2b1855d08c611d46c68af309660c940d842959d460a5414d81fd04923ec4395897a82e300ec0b88b01160634e468e82ac82e3018c292851f0a32019c01d8175078a38345da8bad17662ad47718d1d02e211fc2b08af3083210544b2895d06760ccc37b8703128227844f1806d21960c5c1ab8f1e82e3363410c8acb15aa1bcc20582512586046c0b8425187a6492412883ce878b12041029181270e1584062c51f018908165808b031a72347410283bc818b01f45798417083203141de8bad17663b8c68e895f13c6286a062c07d14d608145c08b79014e3b8c06242ad877a086656587c90dee1c0c15687f2840b01f450d87f7073a1aba0d6c7f718de08c20bac13505b6081407980ed02ea00ec03180670432059c2918b031a3a0f145a2854703590f166ac83c48a470b6c03382051ab203cc076817500c6158c1e2c611050300fc3cb421985b6019c01d8063149635cc67f8b0116f6157c2ae8281097608620d6c42b03590b6e2958062855f1f2c3f9842b11fd08161028e9e855b0d5c5a64281a416157c2ae847515e508663e682db18ad081601d8d7316f61b3c5298bb3224a1f2c38187f306ae2d341de41758076018c240807d04ca03b407981751b6a4e1c3b58357073a2bfc2a78b89043105d6076807d02ea057415783c517021fd20bac51d0a4605d403e848102ce43a456a87cb07e635f45bc84191dc625920bac07d0902293c6b98d1516022dec9c3891b0ac2286c36787f70a3a1f04156839d169a081420b8ad4807700ec03387a500c605d4140834b01d2356406c88d0850300ec031828101da14a49c38b011ae634e41de85cb21d24ada140c03b1e5e018c01d8529270d05d60f3803a811b366c0d88281262900a67ff8029034e023201dc03b00c611fc03387a5077216f470684f9176a23a46b3856109c21a9c074816900d23c0c0ba45bd80ce018c01d83b908fe1e9404188d31c1a3dcc5ee91c7176a03b4079854f0262149405381870c1a2a5c53443b988fe14ac1dc8563168a471c0798b0105e20b0c4668d731872172c08393ac8077019c3d285f901d20f4c6ac85bd11a231cc44485cb077a2ed46b3803b1b7a4b0a2dec0671ab203cc07680e90f4a018c29586191b1a16f414b8229026a1f6c6ab82b70c222a540238b3f273d18662959387160235cc69c83bd06ab43a41aa43bda74a0ef22fcc0670bf218643988d8d18121e946ac88c30f2d18662fc8c7302ca0494469893d00762c0469c8615a74a0dd447d403b80c646049c385190a3e2b542058e5d04a200ea306c20b04021bfc0e945f980c614ac785850d1d3e16f6398852b149635cc6f68b010abe118c11281bd18a514362958481270e3a3458080771ae634e40b293a5020e0ef647f837585e20b0c61c406380ce0ef4031850d06ea005c04183ef065a0a12286c9f919220c3c2c744978106120c7ba81691722232c52782f11a2a12ac010820a80c70dd403183bc86eb019c28683bd0bf20dd40f38017020203a41f380ff0aee314424b8247052230d435d8fab037103fe1f380ff1a89040646a801702020d5c1ce860d0b7a2bb43e290de8c1b23546b98a5316f62ecc50d8b1f274a23ec35782f1187117e61de806713f6030c55643bd8bf2019c1de86030c13143405689f907c6150c76d4603802e0644041909f05f10ef600b85f901060ef44e982f88bf3019c2fa8375002e019c2fa819105f217e4245cc5716f62cfc2cb8373091517e600b85f50322449417c45f593f640522ebc2c3046108560c6820d8e16082a033c06701ea08342eb82f32052)) (q (ReplayFast.packedGroup 6 0x9401d80d711fe2eac63680e101ea0e045c88271025604c44cb40e1804a363407087310006005c01d81df08c6089c90a81a7140e3e620fecfb103c5077e07087310006005c0128d8d0076077c2c98bb51ace157c2b0851909c213b40148175048e05fc781864c83bf234c00140e18146000c01d80a581ae356a051c0a3008f000c012803b026a02940b2816701da03cc3088047273e035c7198ba911fd029606b8b8e8147028c07a80e9004a3634379817509fa101c416876b1e9612cc60480ed0006005c01d80d7014a05fc0f18bf90a323a4c11286c5026e235c231859317562ed45d48bad1a7231b45198d671c6633fc77182c1075e1564275810d212e038448a82bf12ba0c742258eaa821b0d8c3e7898303c22d1a052c6f70e06132c39e868d169a0ef45da8d670eb1028e05180030076035c47f8bab175231b471980a504620d641db90970d921b1c1e840a58006005c01d80d711fe2eb47718ba919fe028c37980251b1a0d8c052876b076e090c84b86c50d8e1b2c50388d3101e279c3ee89a31efa118c4ae40a586920d8c00180170076035c47f8bad1dc62ea47198bab19e231b405186f3004a09c42c1869b01c2425c36286cb014a13b41c08131049902966c6801701ae2fe40528911140e3e640d386c2814b25744de846309c200a405240a380760c3400180d711fe2eac5da8bb318da23a468e8231021a059204cc0ed01e603d41758a9b153e262c0cd804f0342081a02bc30d1ab50096001803b01ae23fc5da8ab5004a005c241808306760b7404c80e901ea015c1ea8f9a80af026407980ed000600ec06b88ff176a2ad401280170906020c19d8bad1dc6137480485cb14462a7c58d805716fa31dc175405780061c2c37f846d0b86015a04cc0250076000c04bc0d7002e020c5c840258076000c06b88ff176a359c55a88e9012e009406b88ff176a359c4748135168a0264774409788fe020c4449389270e05a419c808d8b961394275844315a9009623f803b0006023406b88ff176a359c3988a07014600943b5880f1ffe069c14a84e11a0e15646cd85190a52025c7d88062804b00ec001808d0146234c503847f01ae23fc5d68ee3176a359c5198bab19e2009410c81fd03be430c63b8963128625044a28a3d0a7e12244858239962216d20efc00311a600ec04680d711fe2eb47718ba919fe2ed46b38bab0472425c38a898306c6077c5af41fd81d2078c2c78731000600ec06b88ff175a3b8c34b89151ffe3e644ae81fd127e3a4c37881a50bce087a11cc47f12861f544f3895d134a3ba210cc0f301da14a409b855922524b4c2728f8483fb1cc407480f500c6078c27a402588fe000c01d80d711fe2eb47718bb5156a23a45d58c6d04e208c41a4802500da07ec51190c318ee2c44818406d80da15ca012c079004a0cea0fdc69b0692288c2368b110d96166c489895c83bf2c2c2da40e18d36425c36386c903bd023606b88ff176634745da88e9061a356c0bc860b0ad21bdc8f98aed0a8e04ac74c4003990602341f780170106120c01d8c1510de22340708a03192231944628d95061e04dc2c780f5048639ac0b48d6504b22934527830105fe0c0c6368d1509563b8c19d8ba7173e3b6434680030692080455082310316116a070cc1507de005c0418191061a16b43e4828516ee2e045bc8c4b1bfa23a40538ee31742067461e816113060d8c11e8b48818f19844f28662811b023410c8c83014700ec276824301ea11fc93d8ee9088a1cc457e8aff160201a403c806d188e3b8c6b9827d02ca061c09582271b36093451184ad0a2e102c0fd408d847200ec0468c83026a1f6c295847f1dd24a747318afd15f603b4079808300da33c46f68cff16d2288c62982b722fa29f428b92870c020902046cc830472086401d847f03fa0234041927b1dd235c407680f315fe04c44c580071a2a295c53280a307fe0ff43068287018e0682051c007154a262c52b84ab1a2a2a5c05184491b49028e48b93d4811b324439880e10a1e341c27e8e93011a027c0518fff25864d9a070c7310b1e0d3c051809725863ec407041fd88fe08e410c803b0a52239409b855915fa2bec5808cf11aa235cc7059129075e163418181fd01063b220fecc910e6207f41a78d071b36069c147928483fb1cc4648809f03fa4a1405d876b1446145c29f4239807613ac2728219047210446414523856626cc1454411826a14ac23f85631cc62bec58080690106303c6f68d7318a6151c0de8da5044a087c21c899a869f00a49bf880d03b2485410f81a5050612b4228864c8473320c10c8c910b1e00ec27584e509c211fc1a78411024a04ac09882390ac62bfc5808d15095635cc2b48a9714ba36942c5816901d20384224c28708920ce2070c7310a461a9c0708e930ff60b4c0d292c48b1701a40418c0f00524dfc8c181d9034a087a11cc03b09ca13ac1a782191922163c2708238882300ec27284eb069e0864648858f09c2104407480ed01e6162c2b18b011ae6059c0348083181e03842918225043e109c749458b88fe00ec27584e509c214642928da51b56151c54b8a57149e01b468a84ab0a463534143c201050e0822291c7310d4e038403187fb09eb0b6495592c2882300ec27284eb069e0864648858f09c205946b98b010ac608e628c8cef182a24046fe82391f69) (ReplayFast.packedGroup 6 0xd52031c06d01ea00246ac80e900060c8439a826105b603c417481a3034a4b0c7498063044a25dc0ea90a884c30d0c00b8047001201b407a80f301da1f34295830908ca11c413082af87022e045da82ae8703005c54c8d6722f6157454b8af314d212e465e82b484c303d407980ed06d20d846fa815d15322bcc25c82608613005c29583430f9a01b407980030c1e16bc2af839d08560d5c57d8b0121ae37b469c86cd274a179447d82b9118e0c221a1c0030e6a011c03680f50012356407489f30f4a0d0c64d880f0a9e0a5c0d181a50ec20a8c95a4321808e002403680f501e603b4041832100fa0da40cec2f908fa0d840538d67033a191489d9389082e147c579436197022ed41b087f70fea4e942f288c7073a510a1b4c7cd18ae35dc5bd812d020e34e451193a50bca1854463881c864301b407a80091ab2000c4f9872f0f4a06c470083211eed0d865c08bb50fee10ac47d43558f4a27cc187833f89f6203a190c8d306422d0c5da859706e623ea190c52b11d22a646b38d5718a607d42af42e98522092412282471d3646fa0d8c3d51ef1002600180091b5d03c624a84a11d36341c74980f08013000c06b800903620c3c46a852911f62ed44748d67008e08e689d855f10820b9c23285c8836306c40f1d3550b5906c6004806d01ea03a4001872f008e08e417481e3036215147498e9b1fe106c6397806302fe3a6c0d842e991a6164c5da8d6711d2178c09a833509ca13ac19042bd81ae1ae44748d6702ce041c89186f881ff1ae407980ed11d2359c1aa88088013035c00b82e911aa23ec5d98d1d02ea000c03680e901ea0ba418788d501fe035c47d8ba919fe38cc5da8a3301e61cbc5009001026e382c00485191a8a0bd41d79129081616a418185cb0a4e2f0456a87d50579002650080f50a12005c074857b093630741238c3505221e7c3fc8009037103fe28484a507ce03fc2bb42e9802e035c03680f500060f547bc807d0aae2dec69c8047010623ec2d888c505d10a3e27484e31cae369440e8863051d01b6001806d1b5d01e603c92f6850f04ac1a48660812f3e746a2839e80db000c143833f008e1f24469806d149635cc529834f1c662dec5d982ad15961fcc47d8383072e197a036c8d3067e1f240238287012e000c0b4806d01062f9430a8ba9176638cc67f8d1d055a2b2c3f9839d0706435c32f86cb063a39f44f3851f13210d3e6b98b7b1602293c68a808308fa49ec03e8645019a3a3410587f5073a147c20b91c0867f094c04b8003008e0cfc4698f75068727cc39787a5101e3ffc80281a708ba39fc24a85eb194200a219fc047050e234c1108f7100db05942b4806d1269088630a8bb51ace48f411082958abe158429293d2851f0b0c47d42519d260942143c253012e0be40018017026e36b404193d902c5093603e847d0c1d088623293d2812f000c04b8dae83f727f48024097812e07ec02342078a4e2c6c62c87d50b860d2433141b183624d2c11385451ffe136c9b341fb81ae234c47d8bb511d2359c03681650ad204ac54b8c590df107be18681df81ae2f6a066c07d1fed025e04b80468147005c186819120d901de00b8dc30fed01ae47f84ed01ae090c5d58bb5188e31b46788d670bde09e4118916d1376399c658832b019a131c21d8cb2808f000c6d6404183ea45a201dc50d01da03cc30c402587a637941dd8d0707150066186807d1ab5000e023803b0006035c00c81350082234c3ed807700d6164c5da8ba9175a23a47198cff1dc605946988597094e03b418e8a23163640bc86689410b7e2614560853713dd00660ef803b0032090c1db83590ed6000c4698593175a3b8c5da88e9008e009406b8889014607ec0f780e901da03cc61a824d205619020f7c88903de05945c88543025601dc6d48a2308c62e9c34641fb91a6164c5da88e91752035c446803d06ba07ec07483e7044107ee0f7816507b6150c092885a8033000c01d88d30b262eb47718bb511d22eac6788c6d1752077c02380d71112028c57b820703f603d41c08b91001a04ac03b8a2316220a1c1a184d900324f142378ba6850f30e42cd89411a8d07ee01d800303be234c2c98ba9175631b46788047176a23a40518af7040e222401281fb01d203b4079824d0c823144207833f00c909360ef8509004a0f9c0018abd0076234c2c98bad1dc62ed45198047026e03fc2bb8c5109660da416083ab0a6a0d8467541fb8006011c01d88d30b262ed447480a303be2ea45d58c6d19e22bdc1038889175a3b8c06b81ef17220034118854300ee0d8c6d4846303f645a2103c8d301ae260418e9295007a26d411884b7122e03d427841df808e000c01d820703bd08e64698593176a08664748d6701462022103c48101ae23fc5da8bad11d2359c77180a30ac24e1c27284eb13622b54223895c83bf011c24080030076035c47f8bab176a2eb463688e91ace3b8c44480a30ac24e1c27284eb15aa111c4b1895d0e161bfc4d2801901da03cc511846d04710066138823102d2006423640a39112028a0bac07d0aad028e2e5893c808f011c05140e186c60afa051c0a30006005c0128d8d0076035c070876b06b20c34121873111a605d42c984b317562ed45d48bad19e2359c67f8ee3140e203c3dd87df0fba00a47be84e108c615647c485251286275c83540e18006))) (q (q (ReplayFast.packedGroup 6 0x260c195875317e50136026848300061c4c04280d302d235945278d1509563a0481d820b04120cec4df8e3d037e106c18b8ffb14b22a92069c04d0906000c042813502c2292c52788e91bda38cc68a80030e26459c0429153026a1f6c083853122b101e66ac8796809b013401580ad0902000c389860e80af05d45c08b791ace040403c404d809a034c02b85f481a7034c24080030e26021429581350fb605845258a4f1bda34546298e3902064102069c02b009a034a083c0030e2604d404287db1ba2454c56a945122ce0f2c8428b4d22b208ac1a4835f094e276c57840d393ee1fa2026c003010a00ac0268099090204d40b08d731602034c080c51d09ca156a069c02b009a02642408003010a04d40b08a4f00f3000c38980851a2a3b8c10489650382245c6d58a5700f102668759014809b090c0018713010a04d40b08a4d149e311c6368d151d022cc42a691531e3240f401dcda51cae332c28b831d046100ae026802b01d203d46ac80990076040406987a501be041c14d86a7048a091c0d181a507f20e441bd882105f60e52069c03b0056000c38680d311fe356c5d683f51d0226fa08ec7a50d4d041e04c80030e2600ec23f8087005603d402687a5041e153c0998187285220fc42a410181320ee401d40d380061c3401d802b085610b48318e83137d00ee01580e90006026400f803b0e1a122a01dc04d005603d43d280e90006026400f8d59052e08a44e98099007614ac01580f301da000c037815d0ada2a5c1de8a69176a2a646b382b1056e482c7104099802e034c241809900061c4c01580f5009a35647298083175a27ec3d291f681a7026401580e90006079c00a4099805603d40268d5901d20f5404c8603019727ec3d2901f09823b6a04cc04d05f2000c00b8713010a00ac07a85f518ae2dec69c8dff0bbe10b447f402b8056026423f8003010e46f45c881691d1a0bc41618a4f14a612d42558bb30e720ce419d881d0886105472b4099869606dc04c800304a600540268069010a032c47e83d31f62231418d815307ba4922065c003010a01a400a8bb5176623a468e8165024a032c38687f50fee1eec3b591830a26069424e8f0505ca3cd40ea81d9001e1a5401981b4819707e48c18513034a0b2c60440c985e641ba05fc15123024e94431881d1b4a138c05f4099800600ac706811d176a13a427188e91ace05948c08a7280af1acc001402b809a000c00b871300ae0be424b8057009a0be4080804d00ae00aa036c9fb145d015e0018017010a05a45278e8121e2292c7198b91070e165a029d20b000601bc2b68a970ffe481a026c057140e005c02980030132015c503801700da014c00181e707b6021402680d70a1236a47df82ed1cb2234c09a8ad680f3000c38980851a2a3a04771820b067a38c40d04057800601e400b8057019204b426a80ca8193000c06b88ff176a359c474852b025e482c2ae847709ca369456a80c901da03cc2b69123191903260018165024e1a7a03cc053000601e404cc01501d2035c80c40538906014a03cc06d00060ed40f3901480db000c389808501ae03d41218501063201b403c88f517562ed46238c6d11d22cc41188e2502c2113c0648c5880f301b423784770006035c042871301ea090c280831908b2231c46688631872369408384e703e101b600180d7010a1c4c07a82430a020c6422c814b00da23d446388cd18720844083812109ce01e2026c0d70006118c0698099140e281400b80850e26014c00a80e91aba2eac5da8bad18da23a47408ee302c643c42ee8f31009a16aa04cc15501a6000c04c8057035605cc001818f034a108c16584d52001015e06b80030e1a015a0d5c0d30006005407480990d7a12cc24e846301ae005c47f8bad1dc63cc45d48cff176a359c0aa818f0a52156427581ab11aa0b1c155418f80063a4c26a9001042e0b5204cc0d308c6035c0018053002a03a480c405380060214018871301ae23fc5d58bb5175a31b447480a7156a3a0477190f11e6238c45be8003010a177406b83390676014c04c85ab02c5055606980d7000603d45b6812d81ea01ae06b806a81a7118c06b80d3025e005c0968a050ae2063c47f80030e2602145da8bad02aa029c7408ee317f21fec84c418f81ae118c097812d0ae2281400b80d3100a23fc0aac0030e2602145da8bad11d2029c7408ee304160cf47188965030e245c14d81a101d229748918160825b000c06b8463025e005c042803101a6079c0aa88c7119a30e4001808501ae4064646812d0b95055600180170e26021406b88f5176a2eb40538e811dc60824105833d1c6225940e08917202a06840c78a5c825f14ac6a940d388c6035c00180f5048616745d5806d18da09c42e985fa80f310cc27781f080db090c07a800317562ed45d68c4718da23a47718b31046209c47128f311c6225944b183190932245c4a282750b42495a031cc6d0b8a0d24159404789de4f1482b831f18b1002606981548007000c6d7804700da03d40048d5901da03a403188d504c2020c00b83f90a520e441ae82c1176a18542e58079025e373a160c06d01ea00246ac804700c6098404180e9002e0fe41c8835d0a5228cc160408391aa03cc041807d06c223a40b3812f248e172c30a8bb31a3a1fdc3fa839d06ae17b2130c06d01ea00246ac80030e5e) (ReplayFast.packedGroup 6 0x261c60b4001818e0004004847f0006021c2948107026e239463d90cf06060bfc18085f301d203b40798a23152e038c2ac8afd15f62bfc6788d5109563b8c1d6833b06ba0b7408c8d590725046628b8e310a7e0d6457640e38002031c0018009026e021c294847f11ca433c18085f30b9603a417f8107005613843ff89f70f4a038c2a7851510422532083c0f51d19034e0ea81fc80531ca43cf81a7013e203c6cd8d07005103467ff9366818f031c000800908fe000c04391bd1ae21584079813115fe172c06840c789c2041c06980010012000c0438007023203a408e84eb09ca048456a85cb1a9e16ec0988a4b149e2f147198e81018e10f42ec412181e611fc0018087128a14948c08bc515fe04c42558ee30b960cec4ae8a9f05ed046623f8003010e05a47468a4d149e149428f8c6d09563b8c19d8f31082a2bcc56a8e31169a0cbc1b183590461041e08380090002000c389847f010e49ec9c48d7101da03cc57f813118b212ac7718aab06724a844b1410999de3ed2083c4e10012000c38980d3005633bc000847f107e040c08380e902123ed4071410981e603b400184e501422b54593937b0b95041e001871308fe021c6b281691fa6293c28f8d151d023a92081c645128a430457f40d380560004004847f0006021c07a81691ae62c0470191bd0006021c07a81691ae62c048c0856300563bd423f8a4f09560cec16e8e8119de13841ca838d1bfa0db41b58123002239dc58a891119462aa4194877727a9002600080070056000c00b8a0307de05ac00480370a1240b46a2853d084a0e541c681090c7a0dea01bc48300061c4c043800701ea3ad46b28a4f05fe0c0468a84ab1d02454c10491670676169c2ee82eb0db24b92004c02b07de001c501816b002e000c00080870a86165476d80f509c2142c63084f708721154229802f024a00240b0402f85b202e41e387dd04b5002600180f50486137c2418713010e2934527802f188e33c474083fd04f23c6461982328003001c01580030002001c0158118800f0c3c0034005800a013c1d34007800e00dc00b800908fe000c04381351ae1001e270802b006e005c004847f0006021c0038cef1aae293c255833b05ba3962068c4ab15562a7c19d93d5083a0bda029c0ed0006071c2ef4009806e005c295802b000e03a407a81010012157401b8017000e03b407980f5026a1f6c029852b15fa2bec6788ded1c6633fc62982b722fa034454b8a23243629fc28b83fd250e0902068c7db026a000c2dd81c903ca1982029c52b07fe11a44a2855b15f637b467f82b71b3e27ac4c18dd4801300ac01b800701ea03a400b810100a611a40044053806e005c015800701d203d408084eb09ca138407980ed1b4a0a0454b40098fb604d401b80170a56001c07a80e9005625140048a93047e3b8c60089eb134a2572004c439002e13843ed852b19de0adc1148291034a40d42044007806e005c0018009000d013618c82ea800f001c01b929d002d001e09a8003000e1c3482c8c56800f1384026800700561e944fb83df0a2a27344cf8dcd1f5e2532026c003009a1c342ab8b8111d2359c01b80528133413c4dc4053802e05940b48127000601ec029405793d626944af404d806e005c94e8037002e04d427584e5000614ac3ed804d02c229345258a4f18da37b47198cff1d02314c8be805712160264194854d0bb2148c773864f058d0266001881d007623640cc82c680af1f6c29589451b3e072c4f589a91356141a026c007006e005c27087970636000c03d806f00561f6c295813509d613941ef8dcb111a37f47da836f071a0d4c44286f3182e1cf4026916908d2242c6d2816515522a5c52688e906260d2463682d70a460ca440e404d800601ec0378135179e2f645ea8c6d15322cfc15b8dd506920a1c2e78522800f001c9018002800f00dc00b80070006002604381691ae62c044e140078056013409a8037002e0f7c0d789f7000614ac3ed8d3f00ae10e46e6800708ea00240b08a4b149e37b467f8e8118a638e415b917d045a2b546e58ee7111a2d341088e428013379424883df00d20d6c48182ef198e0f22003c037002e14ac09a800909c2001c52a4009805600dc00b83df035e015c6f288651b9607dc1b7859f0011001e0158037002e0f7c0d780030a56015c21c87db00de01ec04c855b15f62bfc6f68ee318a6456c0038a651e62074202bc60500ad0266001807b00de00dc00b852b026a1f6c01583df035e138427484e300ae10e468793d31b4a372c15b856d15762234548834906ca034202bc02b07be10241b59333071a07342be84d70bf9013601b80170a56000c12184ed09be04d43ed908f045a015c23b8469009a05845268a4b18da33fc8be803a80af13b4001821314a9013600b84690a56090c276800300de01ec68890a2806f00ac02680e901ea33bc04c80571ab2040472c8391043a15f42178291086200dc7ee4057805602b424080f500ad0266015804d19de03d4074809913ee1e9457c8d590a2a273472c83851f79026604c804d005633bc06980f5005643ac2848e59203e3b6c2128451095d026602680f501d200ac04c80d3020333bc6ac8f8a81a7034c2958aff270d034e24080f501e603b40018713010a3454740820b0796082411e81bf152e29742ef842d07ea10f40e38ffb0fa6)) (q (ReplayFast.packedGroup 6 0x22847d884a900d627cc06485b280d7001c0018019003e03a40354015800231f40038003002a006400f80e9006f001c001808502d2294c5d98d7316023b3c06080370a3e11cc05b4015800e000c00c801f0002005425488a11f6213b44f980c90b6631f2064c019000232b43998885194e1fe431d81d9261e0b4a00ac0030032000400a8113000e000c00c801f01d202140b48a53176635cc58084eb09ca00dc05bc0070c8a369443188fc80f300044f980030f4a01e2059c3a91f2d0016567840114ca2ae400281d0814703b42008ad515722d4c2e5407b8006153401d905711c50066003807b0006021c29581351aae1f6c5258d731bda2c045bd82b70032427c7348c4f1de60cd42ae8701086d00661878001003201ec05180f5016e1ccc0598d59018d02ce0038003010e355c5258ded18a606f46b98b010a56398c19a855d08c61ffc1128fd50b9600fc05940b781d2001c03d8003010e04d4187852b0002006423e8ddb09c24522051c0070a561f6c09a807b0006021c6ab8a4b1bda0adc6298a4f1d0212ac00c830f19de000405180b719a63b9c6fe80c908ca11c40638d591c7208b45678ad514ca2d340e883a900a21762063ccef19a6031c6258dfd0e660424763838d06f210c40f640c9800e000c0438ddb067613847d040c789423a6c27f8ec6816f000439980070006021c6ab8a4b1bda314c0de852b0fb604d415b8d73160238cc5268c6d0a664a74731833509ca118c3ff82251faa2a0453580b3007e08dc0e882410b6e0a1a051c00700f6000c0438d57149e12ac09a8019061e33bc295800108fa376c2708cd30676025e6fe8fa080f7006400a401b8b7247ea00cc007000614ac00c87cd04a603b407980f50036021c12685b106d201ec2328471055d01ee003812f085616ba00dc25301ea03a4187800107a601bc0f78019800e00040018019010e006c07980f5057a1e944f9807b00f31ccc03c407b800e14ac89d847d160204bc6b98d3905e20b0c15093028037055c0014019861e00041e9801b003203a407a806f9ab2108200cc001003627cc00180190e6601bc3d2807989aa2052037c019000e14ac000807902d24cbc7468a4b081a138c6f6806e80f3000400c8007000601ec0d482f1058601e494e87db15d2138c529840d0511020e1e98eeb25ae25c203cc0070a56157c8e3826d160100de1788b908037001c295800101ae006c01b812f11fe11dc5da8a991ace1574272806f9b3210fc629403781ae03fc003401b8002006439984a9003608940de80d7000e23fc5da8a9918a5006e06b80691721006600380010496000a003c0170002001c01b801913ea006c7e78aad203a235c001808501063dca00dc00705e603d400b801b019a0fbc00c850b000200dc04b401b803200dc00b800700fa000c17c87f705262dea00cc0370002006c00c89ff1f9d006606b80170032001a01bc007015a005c03e8003010a00dc07680f306d100de0038265002d006e07a8007002e028c0014007800600045008007204a0fbc00d84d52009006e07a801b0002001c111801700063ad45298bb3149e12ac68a8a01010a235c47c80d70a16159401584630af648a46a283711ba61e44513899c80570b0c1788a212012137401083750416080453586fd03a5001e1878006803700045008007061e2ab200ac00118f9001e0008a01203a0006037801b0002000c01b800708fe005401583f51d6e2c9c4748ab51ace059c19c83a10ac500ae01b800708fe000c00d800100de1c343fb8d791a4a2e041d08d08802b00dc00380b708fe000c063801b00de05a474691bd149e146c2908078800f006c000806f000e00ac0018015038a03a483740c7800201bc00180f5019100de00d80010056005c1f7832d018e00dc2848483000601bc000870d0fee28645c08e59156a2eea063c00700060054074802b003600041f7832d002e01bc50c4077a2ee27b476089ef1302064c0ed406f800e000c043801501d2006c000870d005607148f5401b800201dc001870d000e00ac677806f01d203d400d808708fe02dc6ac8e5905ba0cec5598b251a3a26fc1fa9062816f11fc001808700021c3418685571a4a2e0405b81331ace1ffc774406f800201dc001870d00de021c8de847f02d241bc7468a4f061a0bcc25a813300f312ac5798415067501be0158cef000201dc001870d000e01bc0d784cd1a7e1f243fa8b8111d201e40b081251202492203cc007005601dc67781af1d26000c00a8069010a031c03c80e509fe18141c486bd2285039667781cd0bfe37341e4406f800e000c00a802b00de0392063c02b000e4722037c00100060c348378001061a000c386855716ee311c03b84ed04fa09e45bd8b3f19e2001c042806f00f6031c173846902324b3c34489151b46171a08cc0030d0e16dc3e182871971031e00180010e1a155c5c08d670ac201de0018017010a00ac1f180010e1a001c03b80e901da03cc07a85e1201a3e6c304864105ba10942ab84af17022dec21c8ab51bfe0cdc1b385dc80ef00ac003854307c60004063860913f2142c2bc8463000600041798017010a1c34015807716ee2e045bd8b7911d2029c6ff8ee302c2454c0b89167042a169c2ee8963174e2594024844d10964ffc083c7bf0475038e5368516818f005c00180010147021405140099006) (ReplayFast.packedGroup 6 0x5400b83ed04461fa40038a030fb6234c38980d711ea2ed45d48bad153233fc740915b13de4dec19e89450c2d005600084e709de090c27083ed0a32007c06b801500322f6c111401580020fb428c801f0a6e369412180151b5a1234a2987cd0b22104c431401fa1d63b6a00cc017090614dc273824301ae1f6c46988f517562ea45d68cf119fe3b8c5d386a91282275c4da8913122a28d424492e2802b005c1218015015a06440524015800241f428c801704860fb43f485771406118c06b88d30b262eac5da8bad19e2029c7408ee3000e1c4c12f91671e624dec5a6846d25c5001e00080ab0cf23c040c240038632018a000c019003e00540018007010e04dc0b38d7316f6313c1568a4b19fe38cc6a88001050a23943e48a3f073a4b4c38c8666803f005400184cd0032000400f8cef229e00543e480070006021c18685ad1cd22e04098812b11d2359c0b485690b962a5c37c401f8006021c00a88d30e961bb48828bdd0dea1c041ab80ed01e6159a00cc0070066000c00c801f01d2000401484a9002a3cb46b98b7b006e3ec419289c0806f005400380330006006400f80e91e5a35cc5bd82f326ad00ce0008c7d000200a425480070006006400f80331f62025405e4033802a00ae17986ec8053005403e8003010a001c0158529005211f401b913b1a3e2bfc58087bf0f8a3a046b992b900a500ae015800100663564014803701d245240158029006e0054019807d0032067201bc015000e000c042834f02d100a600a8007006601f400180850032007c0148fb1149e35cc01f8d151d022c045bd86450fee1fd41ce83570f8a3b640b882030bbe11cc5994033802a01f4001808501ea0bcc836402b802a001c03e855704322e02014c019000e000c6ec801e802b006400380010006005401589fd00660134399806b01a600a477c8fff125e1dac294803b0d4a00dc02a80790ab2118c1128e8b02b60a0c8cf82d280f303cc07688e5000e14a409b8afd15f633c46a89129075e028c5118303130a145c4dd4055806e03a403584391a0e01e201bc02b000227f40268733003201ac77c80070d4a00ec01988e50a5200a47ff892f0ed63e6406980b7026e005401b8a4d149635cc6368cf11aa22c0496983ad0ab217c4231807b1a0a38ea01dc001009a1ccc01589fd003201ac77c800709ca13ac27080291f321b140198137000600540438529007603a403c80a30ffe2b2453585cb039e0c042dd805480f300cc00c8001009a2394399806b01a602dc09b8007002a000c043843908ca0bfc7058409158a05fc25584d30cda0cc201dc033003200ac000804d11ca001c294873313fa01ac77c84e509d600a47ff892f0ed604dc00a8003006e29345258c6d1aa2153496983af060600ea035c04d0032000403c8abf002a00cc0038003010e03d40b48d73160201ac9fc8a4d188e00ac09b87330a523b24472896b08c609646e78a5b04e6061c31d86b1044d01e600a8033000e000c04380f50b4901ae0198015000e138c2748003010e03d40b48a4b1aa229346368c47026e006429488e525a6096413391291b9e4f4c72b868d14b60ea41df819705660d2462c404d802a00cc09b93031ae62c040038529227500ce000802b13fa006402687330066034c01480b71ffe3a4c8c1864d2586091c9574033800201343998019005633bc00a806b157e00cc74d80c70a223a4c8ce86b10a8100ce00c885906d613fc019406b80d6005402680070006021c07a8169149a311c2f782431ae62c0400c8cb11cce10ec28f8477247a2a0403183190752495a035c001009a00ac00a800709c213b40634033a666048c019838c809b00ac00089fd003201e40268d5900d501360158079009a00044fe8015018203cc076800708fa000c043800101424e2405a8d7117ea2bfc09884ab0b96288c54b8a9f14ba023404b867105d6116c97640c1809a001c93d801480f30134003801508fa000c0438444809b00ac00089fd0032138403c804d00d73be4430806a809b1384000802b009a03a48a4404d80f200540038003010e05a46b98b01149e3a042558a4d18da1394275847d1012066c322890b1b4a2a7404680970a9a00ec2dc8671009a176204bc3b706b21a32046ce811a2a000c37e829880f313840158cef0002001c00a8003010e03d475a8a4f0956334c04b867080d71c9c38e87911ede4a24412402b80d600ac7788006806f000c0438f26805701ac0158015006e01e42ce8bb51ace23a40038019000214a411c406b800200ac3998019002a01ac06980b71d2602349618fd5023603c205bc4a11fe1023600087330032034405c81a7048e4afa035c003010e006400080f502d2294c5d9859d022500de00080190006001c27681128057001c00a800308fa00dc1d28037002a000c00c800100d603ac003847d0006021c00c80f51d6a13a42718a4d149e294c6368d1509563a045d9802b14420a7a01bc015003200040018037011a03ac003865d0b39023600c8003000203ac035c00708fa000c04380d70b3a32345c88bb5156a359c19c913b0096023201bc01501ea00dc0018007010e03d475a8a4f095619c423e83391d0234545268c6d003213a42718ea50dfa3b14100818904de168c1758ca315362a8423583071316207418f85d6802b000463e80070006006400f80150002)))) (q (q (q (ReplayFast.packedGroup 6 0x541118033016a31f463385390fb605640a280e9211e08b401f8037150637b47198cff0572199c00d89ee807f1bf49f540158002005c00683ed0cfa280c6328007002a00fc2418089029639ac47380010cfa319442988871076209c4628041006e06041e1838e80831f6c04484830e262a0c5438e3319fe34547408ec1041240ec29882a904b900fe0008017002a1c4c00683ed0cfa280c63288c50486001c69f8dcb1cbe1f6c29c8145111a1cb463d80e9208e00dc847803f15062a1c11784991bda3a0477185df00820ae200ac001002e00341f6867d140631944628243000e320c5098c150fb6120c29c8145111a229c70c804701d200dc8478a83150e00541178cff1dc605bc085404780021cb41c7821b19ce3f7201bc001048603a4823803f113100565418a8b1bda2fcc84082b8801b000400383ed002e003400f806b0e26035c12188d311ea2eac5d48bad19e23a0477182cf137a26ec94a916d22ca2614a248e71234211bc56085dd03ea340a006c0d70486001c00b8015044600cc46a8539006e022447e917f17562ed46238cf1156a26f44dd8a21130a003407780f718b22b5423b841d1eb90036006827904fa0c6409440378002005401983ed14022e4c111853911aa005c06b8243000e123463085030fb6051421c88f517562ed45d48d3919e22a647198cff021a26f415c852d06ee4e7c6f085b923f6248c38c401581ae090c003803711aa23dc5d58cf1137a26ec48b8985002900de0008017000e0fb401b8023800219e401d81050046411a01bc8d301ae090c38988f517562ea45d68c6d19e238cc7408ee3059e26ec94a916d26f60cf44c281eb15625122003c00107da005c2708007008e0c340c88037022a021405691e11f363d8403c835d05ba27fc3e488e50fda2e045bd8b7516f22ad42c28cff1dc645dc043848301120cdc5be92f520ad021e00083ed022a3e6c9c589330f510216023830d000e035c03dc8d5002e06446f84079800204541f6816b1db635142128394806f000400b804703220fb403c80ad1ec201ec8c780890aae2de47718b7b1bfe2e040538b77188e139c277830d090617745d38e3112c625940b8820b128a00da03dc001002e011c0c88079015a3d842ab8b791dc62dd467f8b7b1bfe2cfc277800709c20fb451789ff0f9201ec823803f067a0154293407b800213841f689331b923514177835080f3011c00b81911c2e001a023c00109c20fb4023811500f219f48f0886b1f3501e600084e1000e011c029811507da005c46a80c3003e01ac241806384ae3d72029c001022a0fb40878aad2096201c35b40478002001c27083ed002e011c00f806b00a619f4501904920963b6c6328853110e06cc29e882110763d92029c001008e01ac1f6801f09ce13bc003801711aa035c029808911fa342c5d682ff1d0236ac54d806280d700041f68a012049018e0448713090600c419e82eb1eb9014e00083ed008e007c06b800711aa138400b848d0e2623d45d58bad18da33c47408ee326f60cf4029805588de41fa029c4e7278a09ec0778c58808f000400384e107da011c87585811ed20e441c6811106a610947ee40478002001c29c84e709de090c27083ed002e235406b8015091a28042c08f6908c600cc04488fd1eba45fc5d58bb505ba31b455a838b14420ce4074854d04e208c418c804680670004500872f0cf2205440987551f8a130a00ac539002e090c00a84830065005606b88d50a72005c00a871311ea2ed45d68a991d020cf40a287db22b1005600080d711aa14e400b824307da02ac33c8145030a38640749047007e00cc47a846f17562ea469c8e5718da33c467f810d0d1a09c4188827a800f000427083ed002e005408a8007029e150c32081e90302123c0bd902d009a28141f2890503660e447cd8a0f06d60c8c22984be809b00041f68115029e05ec03481810c82118c2a1902d091e005c00f84b11002201c389859d05b20a6c5da81bd030e047a003c01509c2006487581ef002a001c0d84019800204541f685811db63efc29d84c1084e10941488ee52551001e0008015022a0fb4003867d11c23e6a003c00107da005408a87db002e001c01d80890e26120c01888d30b3a2ea45d68cff1dc600647188ec08077000433c9174800f000400a811509c20fb43f486eb21d6001c6d684cf0919001e00080150fd243ac06b83ed002e281400387db11a61c4c47a8ba9175a33fc771801913da27bc4c08983130a2514a24847b03b9006600a85190a6214dc6d481dd08c6477200ac00109c20fb400b80150a863b6c00c822313fe0644014c0d721b50066000801509c20fb42a185770032118c76d84e709de090c00b8029032228147b0906301122ddc5c08b7b16f239ac62380a71bfe3b8c0b8820b0bba2e9c4b18965089a00de028826b135e16840d640298002150c0a783ed002e280c06b88d311ea2ea45d68ee3003e1c4c63b896303b6223401e835d10b5007e000867920990066000814f18a21d2418d8345208e37ca00ac4ef0486138400a8019003e00a4111401f802e090c241801f006602b200fc00107da00dc875867d003e31942c08fbf078210941c64037802e120c121803381ae1f6c46988f517522eb469c8cff1dc604344f789ed155e25144c080fd251d006612180190053077c05640198002) (ReplayFast.packedGroup 6 0xb3c804802105c614fa009c001002600140a783d70486001c27680290cfa41248258181013e11fc07490471ffe156c02c887d05a500a6009800709da002c12180d711a623d45d58bb5175233c46b382df0ab611a452f4013800e001400980238002053c1eb867d2092060404f90471ffe016465b4013800e147c29284ed0016090c06b801311a623d45d58ba9175a311c6368cf11c663a04771916d22ca0b3c94a89bd137614fc52f8f311d7e468448b895913ba3c642ea8b57008a0c640cf401381ae001c2768b8a8017000400280071ec219e400a80d7209614a446a847f15b50016003852b00160c343e6802320c62ddc5c08b7519e2359c67f801300320014167855b08ea02644c281db147d0016003852b00161f34186802320c62dd467f801300322de47718b8114662a6438684eb09ca009c2408469147e051424389430009009e63b81db00ad006646d928280270004005830d000e004c01190631702359c08a852b0032156c23f857e80330064009800b061a001c011906316f23b8c5ba8cff17022a6438687cd0a56138427584e5004e11fc97a80571c62076c46c8ec0804f000408a942112520534647822913910066005830d0032001a011c52b004648bc2d640238f9a0c3429580d70f722ddc5bd8b7519e234e467f855322fa0fec275853e803314ac4404013800e452c005400d890201f4690400b8002001c295800b0cfa0fc4006811509621cb4092806900260064898824f198a02ec06e87db11ca11fc63d90cf06060c0400e84e10ab22bec57f8e3309563b8c2c384a7067638c45cf401d8002478200cc0010026003400581150e5a01a425883f1000e14ac240871300321f6c4729007226e00c40d983f709c2156c7368afd15f60ea41db8cff00ee0d1a00cc00100261c4c0038481001a002c08a872d00d212c409283f10cfa14ac30388ef0fb60044016803102960064270855b00462bec57f88d911be00746f68ee30b760adc718925a8033000408a838b05220a6c3c982a280270004006800b022a1cb403484b1024a001c29580a9002a02ac62f87db0902239488c80bb1c322bec57f8ded1aa233fc68a934125a60eb450b81e11b7633f4106400d8002002c1f8867d000e14ac276800d049e23943ed8019002605bc011846308fe331481f872d226e2214823872900be01741ee81bb19a9008e2ad8e6d15fe3b8c71840138a5605144728c7b0fb6090c276802317ea2fc45f48a991ace2cd459f8dff19fe456c24393410ab6199c8be82bb087e014423a84a30026343a011c24309da0b3c8b28a5f08d239b200cc00107e219f405487310e5a060c823811100c201742fb821f10de1afc0ca400d800e13b4121852b0902156c57e8cf1059e2bfc7718afb19fe1f6c8be8ba7151e0b8c61c800d1c2245a2006c36325c5002e003852b01ae002c46a88f5176a2ea45198e3319fe1f6c0a280d51ce645f42c3939f19da0bd44a2943f09a20c545538ab8801700040038a07001a0064011811501ae14ac3ed88d311ea2eac5d48bad19e233fc16f8e811dc627b44f78981130626144a28e71004e3b045a6928f0b821ffc19382e1059e1bcc494876b101e002c0d190ad0ec221c2013c001022a1c1c71882350afd008e0008679002a02a441b80270069006600380d70a56234c4199386802b00041eb8022801b001c006824309da035c29587db11a623d45d58ba919e233fc16f82cf22ca26ec8be83cc801b0004003824309da281c2958679001a02a441b873108ae204c46a942d0f761d542ed8afd15f6130c4c0898319e233fc34b82cf1d7e27ba006c0d7000e13b4121852b0902156c57f8ee3174e0eca003c00d061a00a40038015003227fc06b807b00020fb40a7848e800f000401481150a12005c0068191061a0fb40038019140a021c7b091e11f36120c044835d05ba00c43e487ed17022dec5ba8b79156a2cfc6ff858519fe3b8c19b833d26f63c645be80550a4e447200cc50900f1001e0148509001a0c3400380ad0f721f3406b8a0516ee2dd400c8cf119fe14e446a82cf137a245476040298002005c006819107da00540199025005227fa019c001002a003400b8191061a00cc7b0906316f62dd45bc8b3f1bfe33fc7718037067a015402087c926f6149a020c2e723b900fe6818c3303ea2e9a01bc001001a005c186801500663d848318b791dc62dec6ff8b81014e2ddc6788191000e00dc2418089174e258c2ee8171128a250402881d301c614fa01bc0010a86053c8258aad120a2e12019c015001a005c0c8830d000e035c5028c3708be2ab45bc89811306120c9514015801a07bc056400d80020fb400b800d0a12045400a804d003e01ac03c80531406120c46a8062802b0004006850907da005450191e11ed2006200ac001001a0fb400b80d70186088c01187130fb6234c47a8ba9175a33fc7718015076e0d6401982df13da3b045a68985089e31da019c001001a030c1f687db002a0d6446982230046035c47a8bad1dc6005c38985190a6214dc6d48463174e42aa00ac00107da003446982230046035c47a8bad1dc62ea467f8bab19e2001c00b82cf137a4a544dd891513063b042209448801b00041f68017001a19f45018015003e01ac824809f1ffe21e4408873b0d26130a00ac001001a0fb433e8a0318ca23141218007002e)) (q (ReplayFast.packedGroup 6 0x1c242d34011800e002c46a8593176a359c2948005007200dc23e855909c2006454c8ba91c66025c051808d002201cc049803b01ba091407e401189d614a446a8593176a28cc8948ba919fe38cc06b8125015233b496980110606242c10387fe806f001c005852911aa164c5d48019176a2a646b38e33012e28cc05180050072039c0488077006e091477d80fd85220a5c35d81b917f21014201854901f9039e0508035024a02a417a82ef06ba07cc5874097800a00e400387db028a271440493411082129c1a480e6807b023404a80288033002c46a800701ae14a44a9400b800a02740058087217d002e04e80050072001c06b801900a6005400580a3006a234c034810908fa16747ae8bab176a2ea45d68cf1156a359c740833918660bf408785590a32149428f807b078e0d746fe803d11d6210c04b89830216169c3ec810c812f26ec4db8097083a395a087c007000a00e423e88d3243e3d72086c709251d042e1088f97079904260298077004e3a4c176850f00ad0006000857e820b00046f940ff8002507a07ec0010a0903ee000860681ef000412740f5800222ba079c001125103c6000837e81df00048234039800200e2076c0010fcd03ae000872c81cb0004a1040e38002424206ec00118bd035600082a681a7000473a40d180024812066c00126750326000934c818f000437540c1800241e205ec001209102ee00090c88173000482640b7800240fa058c0012095024e0008092815700040a640a9800234a2052c00110fd028e0008114814300041f4409d80020f5a048c0010121026600080a8812b0004055408d800219e2043c0010cf902160008c2a80ff00046fd407b80023a7203cc001198901de0008cd880e700040be406b80020602032c00107d9018e00088ee80c30004258405f80020fc202bc0011dc9014e000814e809b000465b4047800242f2022c00119a901060008146807f00040b6403b8002339a01bc001013900d6000817a806700040c1403180020442014c0010309002e00080050072001c1cc8001000e001406b801909da00e44698243002a053c012806919b202ec01385191d26102c005846711ea2eac5d48bad1a72311c6788cff1d0204344dd8c33130a4644947400b800e13b40054027800233641b683d7078e0d0461740258002053c1eb8df3208e0c6c032835b079e127c74940198002035c0028039000e14ac00c80150fb6234c014847d08ce11cc012806911ea2ea45d68cff1d02009c4f6402991a6001c29591c6804b000408a83d702f623bc177802509260d6a00cc001000a00e4003852b09da005400c846708e6234c3ed824301ae23d45d58bb5175a33c454c8e811376456c4c28ad50042009e61980b3251d008603f807318b10066469800709da14ac005c0d715b500265e5881d128e29e2002c001000e0014004830d00523d84386800b0a521f2447287ed16ee2dd45bc8cf119fe0b7c7718a3f0032285c8bb894500420b3c76081db08ea38c2010c7c922fa260c1088c6d0e1a282418684eb1352009c94784a301f60d1a005c0010012001400580291ec21c3400383f1022a0c340a7817b0f921fb45ba8cff0042429c01a830d0e1a1fb45bc8ee316ea33fc2408d2709d600ca010c0010012001c01483f1061a00140058f610e1a04540a787c90fda2de47718b81014e2ddc678817b00d21464292851f0d3a12040b8820b037a061c16884bd0536138401040298012035c01488d511f62ecc68e85ac80530004002800b022a002400383d7029e05ec0148030806b1a7443f8e9306da143c00e4031861a00c406b829c80671394013403180022204054402980020f5c0058115000a053c0bd80690012035c18680070a32149428f869d090201f40ba8b7717022dec67880a71bfe082410581bd065602e46d58acf048a295c53282a518bd002e0038009061a0014005801320c62e046b3943d00020024003830d000a13b4005801320c62e046b380291a4e156c231847f198a37ec823831b016100a60008005029e0024003830d09da002c009906316f23b8c5bb8cf10e1a0fc428c85250a3e00a4864802108fe240c164402180820b3c798802112c500a600480070016147c29284ed061a0014009906316ee33c41678b791dc61c342408efd00822e9c010c37d05c6297a009c0011ec1002e1cd800980020014003800b022a004c29480090cfa0fc47b084b10e5a412c86481251a5201a423f8713002200b44728031219e31ec17f8301004213842ac8afb15fe38cc67f84ab1dc60cec5be8e3105d6149c54d87cf1a95008600081150729002600380050016004c06b80010a5204547788921168a138423184812096034c66280090449004e000800b022a00141eb814f007612c40bd806901ae234c47a8ba919fe2ed46b38bab19e2001c009802105be156c234847503fd008600080d711a623d45d68ee31d022ed40538ba9022a001400385190d3a1204389803f26f608241938e6e8027000406b88d311ea2eb47718e81175233fc5da8d67014e34e408a8005000e13ac272801305be0b1c08680210ac637ea010c4810e264dec10480551c623b62009c001022a14642aa869d1e621c4c9bd8f408017000400380130a5213b40058243000a3bc433e83f12092412c864806908fe1c4c2ad8ef702062bf457f8cf10956) (ReplayFast.packedGroup 6 0x13c4ec4023800a002c00d80210f9a00e4008800111ca0092010c03900f20fac04389f718ca02dc0758dcb01de229c451805d15ce13fc35e8d7e803700a4002800b0022000401087cd00fa1fd45c08b7b16ea2a6459f8cff004627c405a88e5028a4d042438973142e199c263801a8047004401080290002239429c87cd00fa1fd45c080a7153212046b3855b00462dd467f800524c6024c4f640238046459c04b940b09c613a486940218052001400583eb0022000404389f718ca239463e8dcb114e00846ac801c804314e43ed84810e2601244a281451c320014048807f00422f949e9855b15f637b47198cff0a5a271402089ec8053002c6414025828a14e400282f30fe62e045bd8b7515322cfc67f84870a5a38e44e28667155e498c4f6844d00a20744887808a8017002c01280790002235429c80050142028c6ac8035024a23f45da8a33075a0d7400e40258022002c00088d5004a121446a8539000a1e9406a82290fb605149a08a951bda08fc59f8d39158e2bec600858719760bd42af89ed05e2131406740258016000446a84850146028401e400b8fb601bc01c80110002235429c80050106002c778892109c613a447e846917562ea46368cff155e498c4f68029009a0bc4012402985862634014408385e6432a005c0a100021cc401e800b129e2212037c7db00020044041806f1b5a119c23988d50a7223f47788bb517522eb427193d3153228cc67f8e811b4a008c04b8a9719160cf415a87090dfa11e204bc1392269020e008848100df00044908011800a0f9c008806f13f2021c6328c7d1b96228c4538ba480ff05143898f150b76024403f8a9515262cfc6ff8d15094e0cf410a8d6280ff0adc2968499210a177c6ff8a748023000406180110f9a000446a801703221fd45ba8cff24c62dec59f8b8114662a640028145138a4e7c425834c804704fc9f74011800a27ec00083e70a163da47e14001800a00041e9802300de06bc008805323124922031c97f0e89004600280010022028c08040118046000400283d300de14ac63e807f00f200446e589031bfa020c01f86dd00c501fe179888080df02b46cb40279cae277a000c3d3000a000403f80a300dd004605b80c7015603ba000c07f01460044011807f000a35641e980a31f6a009c057852b00020fcc04b8d82815f028c07884cf0fc5025e03f80270a56008c00287c911a60fcc5ba8cff13da39f4049c4bb128a2bcc20c8b8280ff00ac011405794d6010a020c3630115009e4698023000a0be43e690df002d00964a28e5717ce076c4c883290e860382004c3490011008e0028027004a0014309802315a100a656a8401169a2f841d483bf01160afa012c00509c201fc0148041004a0bb402b8076805300a403f84e1000a184c01183d30126028c210409380721f6c469800509c613a4048817708ce249c9e98be71796008447e8bb517522eb454c8cff1d0227bc4f68c330126251c40d899080ff13840028613004638345da8d6700fe028c3d2829b270e068c079407f8052234c0118e0d17520b7c67f8bb51ace2a645d58c6d000a184c27184e9238e46049c393d3080201fc5358be10fb6456c4f789ed12ae025c092814101ca31640e880e906320ad4a1882690ca20aca04bc7db175238cc5da8a991c72022c332407f90da03bc03f402991a6001430980230052471a049c363045e1f6c04880211c720ad40a091fb18b216e418c8acd0cbd02461a4915b02760522033c021210a29d46ff937b067a3162026c4e309d2076a024cbd112c501060298250804f021c4fb8d3e8047001428c83d30046142c97d40238a320f4c066852b0046009c08280ef06360f3a01bc525015d00a62318f5707a6023439880c1110a002a00cc0e3008202a406e811b0051002e04680950065002609d8664800f01f46c24005800e001401c8009061a01f40058037003211f43e485ad16422ddc5c08b7b00a633c40538d67167e37fc026855b0a32149400980890412082c2d381bd05a21b14033832b083e064c17184611372468476c804913b6199a033c009006e001c0028039003211f42d68b811ace01342ad8519061a1f245908053014e01f40058013011208240de82d10d8a2dec6ff937b1cdd018654e8066809b00240028039000e16b45ba8cff16f637fc5c080a70f92006423e8037001601f427084ed09d6028c00980890412082c2d381bd030e0a6c14884bd04923f2c34a804d0d2e429c03088df103a29844858299089a4a32030c037000e13b427080a3000a00e4004807d003211f42d68b81014e002c00980890416061c1488249053612f434a8697041206f47e5804d09d62dd467f87c91cfa27b422686db251d00ee051806a806f001401c8009000e093400cc005001631f2008c1090209002e0f18009800a002c004808700be0044051806103f603ac803830b18f900460058009000a27f447280b500be021c0038529007213b4008847d0ab62bec57f8ded1aa238cc67f8d152252006405c9197017a022404f94511ffe130c4098cab0e7a1bcc8b38209037a0b4c09292d31db21f54293401991ca14a43ed8145090e14b44f783af109a47ea008c009000a31f2004c007001614a4002803911aa164c5da8ba9175a2ad46b38cff1d0200dc23e855909d600440448a211866402448589750012))) (q (q (ReplayFast.packedGroup 6 0x3b8c10484dd0ce23cc44b281d31062298a00ec0871072014c677803300d6027c0d980ef1ffe016421a8c18801300040048011000a00544fb808700be4652004c01519de002c2958001002200144fb808708fe03dc63280890e2623143ed814b0012024400e855b15f62bfc67f8d151d0227b41058e47131d0076271806727a50046002801513ee021c00e80110e36466200ec005002a021c4fb800b000214ac4e18afb1bda354467f800500be3b4c47287db028a456c4f683ad1c7214b406d4015803a0004005801b1c1a2ed46b38ab5175631b44698021002a11fc27c82210ac2460401282fd0672008c034807501020bc419480d118b203a41a4828a804b027402983c7059a0db401780a501a60322011c339066602046514021802a002c0af8001003f11fc70685752655007600080d900150056005800108fe248400a401b8016275400040198002002c295847f238d005e1b1827e8023021c6538c1911822052005c00500ca142c00589f9002202b40b58edb0a860a346a24011800a002c4fc850b00ca005c000808725f616041ec8c6508a2214c25788870b9a101412a400b8002005c2418005001600440c8801905f2235447e8bab176a2eb455a8e811dc613745d3896500aa258c4a0801b01120cf42d38f5d0bbe10741d493ff06ae041a00dc001002e120c002800b0022064400c82f911aa23f45d68ee312c62ed455a84dd176634745d48e3300ca1f2404787ed0ed60d5c07a8e7b024a199a00cc017000a002c0088191014600042858483267a1f3450d8d4916ee2e045bd8b79128a25044a180a7167e34e46ff8ee312ca0064044833d0b4e05c410581bf030e107c355829b27fe1dac11d4019802e001400881910146142c032800111a623d417883751f5a2c6406e9089006a122409286ab0cce082c03885c28023028c28580650195002e00b80050022064417987f716f634e40058e5305f1002e0008017090600440c882f30fee2de47718963128201544b28ba716f637fc5c080a716ee00143e6800b0112459c2d3915102e208549ff81bf0475002e00887cd0002005c241819105e61fdc5bc8ee312c6250402a8965174e2dec69c8b3f16ee311c00288d311ea0bc41ba8b1921120dcc2449187123a1624116800a80230004002850b00ca005c24189fb25f6160422884af0816004417c801f11aa02243898f5d11fa2eb47408ee30bbe0cf42d389650752513a008c065000a142c4fd8581002e000497d8451095e10a4212840b080a14642418551002a0224389800911a61f6c0488011003208b400d89ed17f64de4264401b800a259a00cc06715a9004600280650a164bec28c89fb0b02005c0008451095e10142a887db002a1c4c24180491282024404480090816002c25d89ed17f6300c5fe80a71d023b8c10a820b0412459c2d38e4712ca09bc11d8b8880172bd4279400980020154689903a8003002c0008c7c8007021c6564001800a002c004800100050036042801880070fac6cb81af014635647d580a901fe00d403b8245210e0352000c00500160fac0048d9700220bcc0d780010a5200343e4801311ca418c5bb8b8116f62dd46238c6d1ace2cfc67f8a3f142e251400d855b08ea000c25984c7081209dc0eb81870089000e72b8ad51b4a2f9c54080410cca049409e814301fe2a5c07480028037138c2748e571b4a2f9c0208665024a04f40a180ff152e03a418c82b2801b001400583eb0012365c00882f3000214a4240807d0f9200343f884e309d22ddc5c08b7518da029c67f8a3f128a250c9e98e5714d62efc021818d0ade2e0a008c00b0012021c058400b80120004002800b0022006c00e80390f9214a4002807d1e0e2b2c239846717022dd46b38cff0aba285c25d8af2803b1f24294800505e61fcc9ad8db316f62dd427180391a7233fc49385d1163e34cc50b401b800a002c4f980090036028c6ac87a501be0924393833e8037002c01c8009000a32b404680010022006c3e787d51de223549d884e909c614a446a80050abe19144938be7177e2f2c34688fd0e120efc0c683a917522ecc5708cff124a205c40c89470fa1006e00080050012002c0088ef111aa138c595803911aa4ec446a852913de285c002855f0c8a249c5f38bcb008223f45d48e33060a197a008c3e7094a3d42005c009000a0284005801b0146356400880fe803700ac000800b002e14a400480a1017601e446a80051c1a2ed45d48a331ace33fc07380ef006200fc0ea801b0f761fe47a688011ffe27b4112821f0d8225fc24886051395006e00b82d919ae331c2a4400b8002057c0508009000a142c058806d099e025400580a3006a00467d580a880170284002850b0016028400480050a1601b403e8acb16ea33fc5bd8b3f16ee311c3e480b1099e000446a89ed1cfa25044a1801105e20b0c1ba8b6b16322f8484483630116026c1b984bb230d00460508009000a142c0368acb000223546b5400b80120014036807d15962dec69c800111aa23d4004800500da01f45658b791dc62e04053805505860bc400480010a3214bc2bb8463174e258c4a081db06ea062c02b400980160fac00880010a720014014801b007200843e6870d0fea2e045bd8b75153228cc59f8cff0046356400e835d11ca051463d9341090e00242538973142e0ec42638241089a) (ReplayFast.packedGroup 5 0x2ad423e833905fa01ec28c80cd078e37f44758843175a3a0461980b31eba14945d48e33082a2c5401b8aa90d1a0c5c0258016801b001c01c800d00160934000400d800e00e400280070fb6002c2958001001a021c007814522762bec6f68d5119fe4d044728487075a0ebc4f789ed03c2131c0e1889d281e26445a78bc0801f33bc8a7400d801615ac000400b800a001c03289f51726142c2c08c1d09ae25b2004c7f51d06169a003c00100220024386800711ca1f24007800d001614a423f80050146356402f8391072a0d7416e801317022f6460187ed12ca285c3b5806280272ad4519833b075a01a40928034802300440068012801f001c0048001001611fc179854a801b002c000847f1242001e0088005001a003c0038af9014a006a003c001000e0024386800b08fe0014179906316ee2e045bd8b7918da2ad46b38dff1dc625944b18f31128a25040a882950ac6158401b8117177e2a942b78e47062e2464011400f800e0054008800900160034677870d00a6000423f80050146356401d8af9006a3ed41ca9333005a3e3c73b87c9001e241468f805b00f50056004800b00020224386847f000a0bcc8318efd16ee2e045bd8b79128a25044a180a71bfe3b8c8b38209042a454c2d385dd12ca4ffc0288106801b001c0048011001a014c04e84cf0075003600580090e1a0bcc14e906308260b0c5c08b7b1ace34e405f88fc800f0044029801519de021400380990065001e004807d001600546778011001a0bcc3fb8b791dc62e046b380a716ee31b45ba800108fe00144408007052a0544322851f14d600dc5df87c90032010c0c68263004e15bc1b1926115dd0066000800b08fe1a1c3458026802b004400a80190132006e05180d080330024000800b002211fc002807d040a0f1408180c5271100560158008802300040058009002244645818d1d15f633fc6a88ded0a561f3423f85af02f2093436783570d1a29b451f88e5090e251497040118012002c2958001003608743e6847f00221c3468f4011810a0f82004c00500121e9400889f700310046000800b08fe248400a8011000a00243d28053003a03b400f8021034e06943504021843e011c052401f911e305a00ec001003e002a00ac011000a00243d2808d0146035412482451876037440682c500e5004600280090f4a004400a40198146356402f8515053617a41ca40118022235400c4015810e27dc40a88110dbe3f1434a875f25bd0046000800b0a56001400487a508fe028c6ac829b01f605dc04340098002002c23f8005002a021c008800910720224389801d0a52158c77b810315fe06340c58d150956)) (q (ReplayFast.packedGroup 2 0xe43e4807d0fea2e046b3938909c22dec69c8529013a14940668daf274a17941478fad0146037401a4003800a0034003800311a6000400588fd001e2ed46b3913b0071003e0058001000a0034003800311a623f45da8d6700724e240058529013a0004002800d000e000c656808d0072022446988fd176a) (q (ReplayFast.packedGroup 1 0xc3e480070002001401c847d00fa1fd45c08b7b014e2ad46b38dff271200341d1808913e2002405a8af31b4a3a948b38060801b00040058003000e) (ReplayFast.packedGroup 0 0xe000400580030f92001407c8038800b002c28f85250a52))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok649810 : (runProg 6 (evenMask 217) (s649810,get4 s649810 0) p649810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  intro h16 h22 h24 h39 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u86 := (R Z3902 u22 22)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s649810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z586 u16 16),Z3309,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3885,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1879⟩,⟨⟨Z157,(R u116 Z2675 116),Z157,Z157⟩,⟨Z703,Z3447,Z703,Z703⟩,Z1413,(R Z2078 u103 103)⟩,⟨⟨(R Z273 u22 22),(R u116 Z2871 116),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z942,Z3617,Z942,Z942⟩,Z1536,Z2234⟩,⟨⟨(R Z403 u80 80),(R u63 Z3107 63),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u86 Z1124 86),Z3764,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R Z1658 u80 80),Z2344⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2507 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z614 u80 80),Z3326,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1314,Z1931⟩,⟨⟨Z181,Z2705,Z181,Z181⟩,⟨Z736,Z3496,Z736,Z736⟩,Z1436,(R u41 Z2122 41)⟩,⟨⟨(R u86 Z293 86),Z2964,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z979,Z3654,Z979,Z979⟩,Z1558,Z2258⟩,⟨⟨(R Z484 u9 9),Z3163,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1165,Z3810,Z1165,Z1165⟩,Z1750,Z2369⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2558 113),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z643 u9 9),Z3372,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1345 25),Z1968⟩,⟨⟨(R u1 Z200 1),(R Z2757 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z763,Z3536,Z763,Z763⟩,(R u25 Z1460 25),(R u105 Z2153 105)⟩,⟨⟨(R u39 Z318 39),(R u63 Z3004 63),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1018,Z3686,Z1018,Z1018⟩,Z1585,(R u41 Z2281 41)⟩,⟨⟨Z518,Z3196,Z518,Z518⟩,⟨Z1189,Z3852,Z1189,Z1189⟩,(R u39 Z1783 39),Z2386⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u116 Z2659 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3420,Z676,Z676⟩,Z1392,(R (R u39 Z1999 39) u40 40)⟩,⟨⟨(R u65 Z237 65),(R u63 Z2805 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z898,Z3577,Z898,Z898⟩,Z1500,(R u105 Z2198 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3076 u52 52),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1057,Z3729,Z1057,Z1057⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u105 Z2315 105)⟩,⟨⟨Z555,(R u63 Z3229 63),Z555,Z555⟩,⟨Z1235,Z3869,Z1235,Z1235⟩,(R u116 Z1847 116),(R (R Z2429 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2478,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z590 u16 16),(R Z3313 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3897,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R u39 Z1886 39)⟩,⟨⟨Z161,(R u116 Z2679 116),Z161,Z161⟩,⟨Z707,Z3455,Z707,Z707⟩,Z1418,(R u41 Z2086 41)⟩,⟨⟨(R u86 Z281 86),(R u116 Z2884 116),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z946,Z3632,Z946,Z946⟩,(R u86 Z1540 86),Z2238⟩,⟨⟨Z470,Z3114,Z470,Z470⟩,⟨(R u86 Z1138 86),Z3771,(R u86 Z1138 86),(R u86 Z1138 86)⟩,Z1725,Z2348⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2527 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z618,Z3331,Z618,Z618⟩,(R u89 Z1318 89),Z1942⟩,⟨⟨Z185,(R u113 Z2724 113),Z185,Z185⟩,⟨Z741,Z3503,Z741,Z741⟩,Z1440,(R u41 Z2126 41)⟩,⟨⟨Z303,(R Z2971 u57 57),Z303,Z303⟩,⟨(R Z986 u81 81),Z3665,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u63 Z1562 63),Z2262⟩,⟨⟨Z499,Z3167,Z499,Z499⟩,⟨(R Z1170 u24 24),Z3826,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1755,Z2373⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2588 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z648,Z3380,Z648,Z648⟩,(R u25 Z1355 25),(R Z1974 u118 118)⟩,⟨⟨(R u1 Z207 1),(R u39 Z2790 39),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z767,Z3542,Z767,Z767⟩,Z1471,(R u41 Z2172 41)⟩,⟨⟨Z329,Z3034,Z329,Z329⟩,⟨(R u116 Z1025 116),Z3701,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z1601 u127 127),(R u41 Z2288 41)⟩,⟨⟨Z530,(R Z3206 u118 118),Z530,Z530⟩,⟨Z1196,Z3856,Z1196,Z1196⟩,(R (R Z1812 u97 97) u103 103),(R u63 (R u39 Z2390 39) 63)⟩⟩,⟨⟨⟨Z141,(R u116 Z2663 116),Z141,Z141⟩,⟨Z681,Z3427,Z681,Z681⟩,Z1401,(R u39 Z2003 39)⟩,⟨⟨Z247,Z2820,Z247,Z247⟩,⟨(R (R Z906 u17 17) u22 22),Z3586,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,Z1512,(R u105 Z2208 105)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3084,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1067 u17 17) u22 22),Z3738,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,Z1637,Z2326⟩,⟨⟨(R Z562 u73 73),(R (R u63 Z3233 63) u64 64),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u86 Z1239 86),Z3873,(R u86 Z1239 86),(R u86 Z1239 86)⟩,(R u116 Z1856 116),Z2435⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2485 u80 80),Z35,Z35⟩,⟨Z595,Z3318,Z595,Z595⟩,⟨(R u25 Z1291 25),Z3904,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1905⟩,⟨⟨Z173,(R u49 Z2687 49),Z173,Z173⟩,⟨(R Z718 u80 80),Z3462,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1428,(R u105 Z2102 105)⟩,⟨⟨(R u86 Z285 86),Z2946,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z956,Z3641,Z956,Z956⟩,(R u86 Z1544 86),Z2242⟩,⟨⟨Z474,(R Z3130 u57 57),Z474,Z474⟩,⟨(R (R u86 Z1145 86) u118 118),Z3778,(R (R u86 Z1145 86) u118 118),(R (R u86 Z1145 86) u118 118)⟩,Z1729,Z2358⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2531 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z627,Z3337,Z627,Z627⟩,(R u89 Z1322 89),(R Z1946 u40 40)⟩,⟨⟨Z189,Z2736,Z189,Z189⟩,⟨(R Z745 u16 16),Z3512,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1446,(R u105 Z2145 105)⟩,⟨⟨(R u39 Z307 39),Z2986,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1010 u24 24),Z3671,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u63 Z1569 63),Z2267⟩,⟨⟨Z503,Z3177,Z503,Z503⟩,⟨Z1174,Z3830,Z1174,Z1174⟩,(R Z1762 u97 97),Z2377⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2600 u52 52),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z658,Z3395,Z658,Z658⟩,(R u89 Z1368 89),(R u39 Z1990 39)⟩,⟨⟨Z218,Z2794,Z218,Z218⟩,⟨(R Z771 u80 80),Z3557,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u89 Z1480 89),(R u41 Z2181 41)⟩,⟨⟨Z340,Z3052,Z340,Z340⟩,⟨Z1029,Z3707,Z1029,Z1029⟩,(R Z1605 u127 127),(R u41 Z2295 41)⟩,⟨⟨(R Z536 u9 9),(R Z3210 u118 118),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1200,Z3860,Z1200,Z1200⟩,Z1827,(R u39 Z2397 39)⟩⟩,⟨⟨⟨Z149,(R u116 Z2667 116),Z149,Z149⟩,⟨Z691,Z3433,Z691,Z691⟩,Z1405,Z2070⟩,⟨⟨Z258,(R (R Z2839 u103 103) u127 127),Z258,Z258⟩,⟨(R u86 Z922 86),Z3595,(R u86 Z922 86),(R u86 Z922 86)⟩,(R Z1521 u22 22),Z2221⟩,⟨⟨Z386,(R u116 Z3092 116),Z386,Z386⟩,⟨(R u86 Z1076 86),Z3745,(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z1645,Z2333⟩,⟨⟨Z568,Z3301,Z568,Z568⟩,⟨(R u86 Z1243 86),Z3877,(R u86 Z1243 86),(R u86 Z1243 86)⟩,(R u116 Z1860 116),(R (R Z2458 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2491 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z605,Z3322,Z605,Z605⟩,⟨(R u25 Z1295 25),Z3911,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R (R Z1923 u97 97) u103 103)⟩,⟨⟨Z177,(R u49 Z2694 49),Z177,Z177⟩,⟨Z722,Z3467,Z722,Z722⟩,Z1432,(R u41 Z2118 41)⟩,⟨⟨(R u86 Z289 86),Z2960,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z967,Z3649,Z967,Z967⟩,Z1553,Z2247⟩,⟨⟨Z478,(R (R Z3152 u121 121) u127 127),Z478,Z478⟩,⟨Z1159,Z3792,Z1159,Z1159⟩,(R Z1735 u33 33),Z2365⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u116 (R u113 Z2551 113) 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z634,Z3351,Z634,Z634⟩,Z1341,Z1952⟩,⟨⟨Z193,Z2746,Z193,Z193⟩,⟨(R Z749 u16 16),Z3521,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u25 Z1453 25),(R u105 Z2149 105)⟩,⟨⟨Z314,(R Z2994 u121 121),Z314,Z314⟩,⟨(R (R Z1014 u24 24) u52 52),Z3679,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u63 Z1573 63),Z2271⟩,⟨⟨(R Z509 u73 73),(R Z3181 u64 64),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1185,Z3843,Z1185,Z1185⟩,(R u39 Z1771 39),Z2381⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u116 (R u113 Z2605 113) 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z667 u73 73),Z3413,(R Z667 u73 73),(R Z667 u73 73)⟩,(R u89 Z1379 89),(R u39 Z1995 39)⟩,⟨⟨(R u65 Z227 65),(R u63 (R u39 Z2801 39) 63),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z775 u80 80),Z3564,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1490 89),(R u41 Z2185 41)⟩,⟨⟨(R Z352 u103 103),Z3068,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u116 Z1035 116),Z3716,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R Z1628 u24 24) u64 64),(R u105 Z2308 105)⟩,⟨⟨Z545,(R u63 Z3225 63),Z545,Z545⟩,⟨(R u86 Z1231 86),Z3864,(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R (R Z1841 u40 40) u52 52),(R u63 Z2401 63)⟩⟩,⟨⟨⟨Z153,(R u116 Z2671 116),Z153,Z153⟩,⟨(R Z695 u16 16),Z3439,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1409,Z2074⟩,⟨⟨(R Z268 u22 22),(R (R (R Z2863 u24 24) u40 40) u52 52),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z928 86),Z3613,(R u86 Z928 86),(R u86 Z928 86)⟩,Z1529,Z2230⟩,⟨⟨Z398,(R u116 Z3096 116),Z398,Z398⟩,⟨Z1084,Z3760,Z1084,Z1084⟩,Z1654,Z2340⟩,⟨⟨Z579,Z3305,Z579,Z579⟩,⟨Z1252,Z3881,Z1252,Z1252⟩,Z1871,Z2463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z587 u16 16),Z3310,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u89 Z1272 89),Z3886,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1880⟩,⟨⟨Z158,(R u116 Z2676 116),Z158,Z158⟩,⟨Z704,Z3451,Z704,Z704⟩,Z1414,(R Z2079 u103 103)⟩,⟨⟨Z275,(R u116 Z2872 116),Z275,Z275⟩,⟨Z943,Z3618,Z943,Z943⟩,(R u86 Z1537 86),Z2235⟩,⟨⟨(R Z404 u80 80),(R u63 Z3108 63),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u86 Z1126 86),Z3765,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z1712,Z2345⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2511 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z615,Z3327,Z615,Z615⟩,(R u89 Z1315 89),Z1932⟩,⟨⟨Z182,(R u113 Z2718 113),Z182,Z182⟩,⟨Z738,Z3498,Z738,Z738⟩,Z1437,(R u41 Z2123 41)⟩,⟨⟨Z295,Z2965,Z295,Z295⟩,⟨Z980,Z3656,Z980,Z980⟩,Z1559,Z2259⟩,⟨⟨Z496,Z3164,Z496,Z496⟩,⟨Z1166,Z3813,Z1166,Z1166⟩,Z1751,Z2370⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z644 u9 9),Z3375,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1352 25),(R Z1971 u118 118)⟩,⟨⟨(R u1 Z201 1),(R Z2759 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z764,Z3538,Z764,Z764⟩,(R u25 Z1464 25),Z2169⟩,⟨⟨(R u39 Z319 39),(R u63 Z3005 63),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u116 Z1019 116),Z3688,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1587,(R u41 Z2282 41)⟩,⟨⟨Z519,Z3200,Z519,Z519⟩,⟨Z1190,Z3853,Z1190,Z1190⟩,(R Z1789 u33 33),(R u39 Z2387 39)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u116 Z2660 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z677,Z3422,Z677,Z677⟩,Z1394,(R (R u39 Z2000 39) u40 40)⟩,⟨⟨(R u65 Z238 65),(R u39 Z2806 39),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z899,Z3578,Z899,Z899⟩,Z1503,(R u105 Z2199 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3077 u52 52) u64 64),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1063 u17 17) u22 22),Z3732,(R (R Z1063 u17 17) u22 22),(R (R Z1063 u17 17) u22 22)⟩,Z1633,(R u105 Z2319 105)⟩,⟨⟨Z556,(R u63 Z3230 63),Z556,Z556⟩,⟨Z1236,Z3870,Z1236,Z1236⟩,Z1849,(R (R Z2432 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2482,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),(R Z3314 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1288,Z3898,Z1288,Z1288⟩,(R u39 Z1887 39)⟩,⟨⟨Z163,(R u116 Z2680 116),Z163,Z163⟩,⟨Z714,Z3456,Z714,Z714⟩,Z1425,(R u41 Z2090 41)⟩,⟨⟨Z282,(R u116 Z2885 116),Z282,Z282⟩,⟨Z953,Z3633,Z953,Z953⟩,(R u86 Z1541 86),Z2239⟩,⟨⟨Z471,Z3115,Z471,Z471⟩,⟨(R u86 Z1142 86),Z3773,(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z1726,Z2349⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2528 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z620,Z3332,Z620,Z620⟩,(R u89 Z1319 89),Z1943⟩,⟨⟨Z186,(R u113 Z2725 113),Z186,Z186⟩,⟨Z742,Z3505,Z742,Z742⟩,Z1441,(R u41 Z2127 41)⟩,⟨⟨(R u39 Z304 39),Z2983,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z988 u81 81),Z3666,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u63 Z1563 63),Z2264⟩,⟨⟨Z500,Z3168,Z500,Z500⟩,⟨(R Z1171 u24 24),Z3827,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1756,Z2374⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2589 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z652,Z3392,Z652,Z652⟩,(R u25 Z1356 25),(R Z1975 u118 118)⟩,⟨⟨(R u1 Z211 1),Z2791,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z768,Z3543,Z768,Z768⟩,(R u89 Z1474 89),(R u41 Z2173 41)⟩,⟨⟨Z331,Z3035,Z331,Z331⟩,⟨Z1026,Z3703,Z1026,Z1026⟩,(R Z1602 u127 127),(R u41 Z2289 41)⟩,⟨⟨Z531,Z3207,Z531,Z531⟩,⟨Z1197,Z3857,Z1197,Z1197⟩,(R (R Z1817 u97 97) u103 103),(R u39 Z2391 39)⟩⟩,⟨⟨⟨Z146,(R u116 Z2664 116),Z146,Z146⟩,⟨Z688,Z3428,Z688,Z688⟩,Z1402,Z2067⟩,⟨⟨Z249,(R (R Z2834 u103 103) u127 127),Z249,Z249⟩,⟨(R (R Z908 u17 17) u22 22),Z3587,(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,Z1513,(R u105 Z2209 105)⟩,⟨⟨Z380,(R u116 Z3089 116),Z380,Z380⟩,⟨(R u86 Z1070 86),Z3739,(R u86 Z1070 86),(R u86 Z1070 86)⟩,Z1639,Z2329⟩,⟨⟨(R Z564 u73 73),(R (R u63 Z3234 63) u64 64),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u86 Z1240 86),Z3874,(R u86 Z1240 86),(R u86 Z1240 86)⟩,Z1857,Z2436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2486 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z599,Z3319,Z599,Z599⟩,⟨(R u25 Z1292 25),Z3907,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1906⟩,⟨⟨Z174,(R u49 Z2688 49),Z174,Z174⟩,⟨(R Z719 u80 80),Z3463,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1429,(R u105 Z2106 105)⟩,⟨⟨Z286,Z2957,Z286,Z286⟩,⟨(R Z957 u17 17),Z3644,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1545,Z2243⟩,⟨⟨Z475,Z3139,Z475,Z475⟩,⟨(R (R u86 Z1146 86) u118 118),Z3782,(R (R u86 Z1146 86) u118 118),(R (R u86 Z1146 86) u118 118)⟩,Z1730,Z2359⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2532 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z628,Z3339,Z628,Z628⟩,(R u89 Z1323 89),(R Z1947 u40 40)⟩,⟨⟨Z190,Z2737,Z190,Z190⟩,⟨(R Z746 u16 16),Z3514,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1447,(R u105 Z2146 105)⟩,⟨⟨Z308,Z2990,Z308,Z308⟩,⟨(R (R Z1011 u24 24) u52 52),Z3672,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1570,Z2268⟩,⟨⟨Z504,Z3178,Z504,Z504⟩,⟨Z1176,Z3831,Z1176,Z1176⟩,(R Z1763 u97 97),Z2378⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u116 (R u113 Z2602 113) 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z659,Z3397,Z659,Z659⟩,(R u89 Z1369 89),(R u39 Z1992 39)⟩,⟨⟨(R u65 Z221 65),(R u63 (R u39 Z2795 39) 63),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z772 u80 80),Z3559,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u89 Z1484 89),(R u41 Z2182 41)⟩,⟨⟨Z343,Z3055,Z343,Z343⟩,⟨(R u116 Z1030 116),Z3708,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1606,Z2300⟩,⟨⟨(R Z538 u9 9),(R u63 Z3222 63),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u86 Z1228 86),Z3861,(R u86 Z1228 86),(R u86 Z1228 86)⟩,Z1833,(R u63 Z2398 63)⟩⟩,⟨⟨⟨Z150,(R u116 Z2668 116),Z150,Z150⟩,⟨(R Z692 u16 16),Z3434,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1406,Z2071⟩,⟨⟨Z260,Z2840,Z260,Z260⟩,⟨Z923,Z3598,Z923,Z923⟩,(R Z1522 u22 22),Z2223⟩,⟨⟨Z389,(R u116 Z3093 116),Z389,Z389⟩,⟨(R u86 Z1077 86),Z3756,(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z1647,Z2337⟩,⟨⟨Z569,Z3302,Z569,Z569⟩,⟨Z1244,Z3878,Z1244,Z1244⟩,(R u116 Z1861 116),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2495 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z606,Z3323,Z606,Z606⟩,⟨(R u25 Z1296 25),Z3914,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1924⟩,⟨⟨Z178,(R u49 Z2698 49),Z178,Z178⟩,⟨(R Z723 u80 80),Z3488,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1433,(R u41 Z2119 41)⟩,⟨⟨(R u86 Z290 86),Z2961,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z968,Z3651,Z968,Z968⟩,Z1555,Z2254⟩,⟨⟨(R Z480 u9 9),(R (R Z3154 u121 121) u127 127),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1160,Z3801,Z1160,Z1160⟩,(R Z1736 u33 33),Z2366⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u116 (R u113 Z2552 113) 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z638,Z3359,Z638,Z638⟩,(R u25 Z1342 25),Z1961⟩,⟨⟨Z194,Z2748,Z194,Z194⟩,⟨Z750,Z3522,Z750,Z750⟩,(R u25 Z1454 25),(R u105 Z2150 105)⟩,⟨⟨(R u39 Z315 39),(R Z2996 u121 121),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3680,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1581,Z2273⟩,⟨⟨(R Z510 u73 73),(R Z3182 u64 64),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1186,Z3845,Z1186,Z1186⟩,(R u39 Z1772 39),Z2382⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2614 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z669 u73 73),Z3415,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1380 89),(R u39 Z1996 39)⟩,⟨⟨(R u65 Z231 65),(R u63 Z2802 63),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z776,Z3569,Z776,Z776⟩,(R u89 Z1491 89),(R u41 Z2186 41)⟩,⟨⟨Z353,(R (R Z3073 u52 52) u64 64),Z353,Z353⟩,⟨Z1036,Z3719,Z1036,Z1036⟩,(R (R Z1629 u16 16) u64 64),(R u105 Z2309 105)⟩,⟨⟨Z546,(R u63 Z3226 63),Z546,Z546⟩,⟨Z1232,Z3866,Z1232,Z1232⟩,(R Z1842 u52 52),(R u63 (R u39 Z2402 39) 63)⟩⟩,⟨⟨⟨Z154,(R u116 Z2672 116),Z154,Z154⟩,⟨Z696,Z3441,Z696,Z696⟩,Z1410,Z2075⟩,⟨⟨Z269,(R (R (R Z2864 u24 24) u40 40) u64 64),Z269,Z269⟩,⟨(R Z933 u81 81),Z3614,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1530,Z2231⟩,⟨⟨(R Z400 u80 80),(R u116 Z3098 116),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1094 u81 81),Z3761,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1655 u80 80),Z2341⟩,⟨⟨Z580,Z3306,Z580,Z580⟩,⟨(R u25 Z1256 25),Z3882,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R u39 Z1873 39),Z2464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2473,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z588 u16 16),(R Z3311 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u89 Z1273 89),Z3893,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1881⟩,⟨⟨Z159,(R u116 Z2677 116),Z159,Z159⟩,⟨Z705,Z3452,Z705,Z705⟩,Z1415,(R Z2081 u103 103)⟩,⟨⟨(R u86 Z276 86),Z2874,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z944,Z3619,Z944,Z944⟩,Z1538,Z2236⟩,⟨⟨(R Z405 u80 80),(R u63 Z3109 63),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u86 Z1127 86),Z3767,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z1723,Z2346⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z616 u80 80),Z3328,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u89 Z1316 89),Z1933⟩,⟨⟨Z183,(R u113 Z2719 113),Z183,Z183⟩,⟨Z739,Z3500,Z739,Z739⟩,Z1438,(R u41 Z2124 41)⟩,⟨⟨Z300,(R Z2968 u57 57),Z300,Z300⟩,⟨Z981,Z3658,Z981,Z981⟩,(R u63 Z1560 63),Z2260⟩,⟨⟨Z497,Z3165,Z497,Z497⟩,⟨Z1167,Z3814,Z1167,Z1167⟩,Z1752,Z2371⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2586 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z646,Z3376,Z646,Z646⟩,(R u25 Z1353 25),Z1972⟩,⟨⟨(R u1 Z205 1),Z2787,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z765,Z3539,Z765,Z765⟩,(R u25 Z1465 25),Z2170⟩,⟨⟨(R u39 Z320 39),(R u63 Z3006 63),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1023,Z3697,Z1023,Z1023⟩,Z1593,(R u41 Z2283 41)⟩,⟨⟨Z521,Z3203,Z521,Z521⟩,⟨Z1193,Z3854,Z1193,Z1193⟩,Z1799,(R u63 Z2388 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u116 Z2661 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z679,Z3424,Z679,Z679⟩,Z1399,(R (R u39 Z2001 39) u40 40)⟩,⟨⟨(R u65 Z239 65),(R u63 (R u39 Z2807 39) 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z903,Z3581,Z903,Z903⟩,Z1504,(R u105 Z2200 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z3078 u52 52) u64 64),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1064 u17 17) u22 22),Z3733,(R (R Z1064 u17 17) u22 22),(R (R Z1064 u17 17) u22 22)⟩,Z1634,(R u105 Z2320 105)⟩,⟨⟨Z557,(R u63 Z3231 63),Z557,Z557⟩,⟨Z1237,Z3871,Z1237,Z1237⟩,(R u116 Z1850 116),(R (R Z2433 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2483 u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z593,(R Z3315 u127 127),Z593,Z593⟩,⟨(R u25 Z1289 25),Z3901,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1891⟩,⟨⟨Z165,Z2681,Z165,Z165⟩,⟨Z715,Z3458,Z715,Z715⟩,Z1426,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u86 Z283 86),Z2886,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z954,Z3637,Z954,Z954⟩,Z1542,Z2240⟩,⟨⟨Z472,(R u63 Z3119 63),Z472,Z472⟩,⟨(R (R u86 Z1143 86) u118 118),Z3774,(R (R u86 Z1143 86) u118 118),(R (R u86 Z1143 86) u118 118)⟩,Z1727,Z2354⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2529 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z621,Z3333,Z621,Z621⟩,(R u89 Z1320 89),Z1944⟩,⟨⟨Z187,(R u113 Z2726 113),Z187,Z187⟩,⟨Z743,Z3506,Z743,Z743⟩,Z1442,Z2143⟩,⟨⟨Z305,Z2984,Z305,Z305⟩,⟨Z989,Z3668,Z989,Z989⟩,Z1567,Z2265⟩,⟨⟨Z501,Z3175,Z501,Z501⟩,⟨(R Z1172 u24 24),Z3828,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1759 u97 97),Z2375⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2590 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z653,Z3393,Z653,Z653⟩,(R u25 Z1357 25),(R Z1976 u118 118)⟩,⟨⟨(R u1 Z212 1),(R u63 Z2792 63),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z769,Z3553,Z769,Z769⟩,(R u89 Z1478 89),(R u41 Z2174 41)⟩,⟨⟨Z332,(R (R Z3046 u121 121) u127 127),Z332,Z332⟩,⟨Z1027,Z3704,Z1027,Z1027⟩,(R Z1603 u127 127),(R u41 Z2293 41)⟩,⟨⟨(R Z533 u9 9),(R Z3208 u118 118),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1198,Z3858,Z1198,Z1198⟩,Z1818,(R u63 Z2392 63)⟩⟩,⟨⟨⟨Z147,(R u116 Z2665 116),Z147,Z147⟩,⟨Z689,Z3430,Z689,Z689⟩,Z1403,Z2068⟩,⟨⟨Z251,(R (R Z2837 u103 103) u127 127),Z251,Z251⟩,⟨(R u86 Z920 86),Z3589,(R u86 Z920 86),(R u86 Z920 86)⟩,Z1516,(R u105 Z2211 105)⟩,⟨⟨Z383,Z3090,Z383,Z383⟩,⟨(R u86 Z1071 86),Z3741,(R u86 Z1071 86),(R u86 Z1071 86)⟩,Z1641,Z2331⟩,⟨⟨Z565,(R (R u63 Z3235 63) u64 64),Z565,Z565⟩,⟨(R u86 Z1241 86),Z3875,(R u86 Z1241 86),(R u86 Z1241 86)⟩,(R u116 Z1858 116),(R (R Z2456 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2487 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z600,Z3320,Z600,Z600⟩,⟨(R u25 Z1293 25),Z3908,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1907⟩,⟨⟨Z175,(R u49 Z2692 49),Z175,Z175⟩,⟨(R Z720 u80 80),Z3464,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1430,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u86 Z287 86),Z2958,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z960 u17 17),Z3645,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u86 Z1546 86),Z2245⟩,⟨⟨Z476,Z3140,Z476,Z476⟩,⟨(R (R u86 Z1147 86) u118 118),Z3784,(R (R u86 Z1147 86) u118 118),(R (R u86 Z1147 86) u118 118)⟩,Z1732,Z2363⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2548 u52 52),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z632,Z3341,Z632,Z632⟩,(R u89 Z1324 89),(R Z1948 u40 40)⟩,⟨⟨Z191,Z2742,Z191,Z191⟩,⟨(R Z747 u16 16),Z3515,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u25 Z1448 25),(R u105 Z2147 105)⟩,⟨⟨(R u39 Z309 39),Z2991,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3675,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R u63 Z1571 63),Z2269⟩,⟨⟨Z505,(R Z3179 u64 64),Z505,Z505⟩,⟨Z1177,Z3832,Z1177,Z1177⟩,Z1765,Z2379⟩⟩,⟨⟨⟨Z113,(R u116 (R u113 Z2603 113) 116),Z113,Z113⟩,⟨Z660,Z3399,Z660,Z660⟩,(R u89 Z1370 89),(R u39 Z1993 39)⟩,⟨⟨(R u65 Z225 65),(R u63 Z2796 63),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z773 u80 80),Z3560,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u89 Z1485 89),(R u41 Z2183 41)⟩,⟨⟨(R Z348 u103 103),Z3056,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u116 Z1031 116),Z3713,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1607,(R u105 Z2303 105)⟩,⟨⟨Z543,(R u63 Z3223 63),Z543,Z543⟩,⟨(R u86 Z1229 86),Z3862,(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R (R Z1839 u40 40) u52 52),(R u63 (R u39 Z2399 39) 63)⟩⟩,⟨⟨⟨Z151,(R u116 Z2669 116),Z151,Z151⟩,⟨(R Z693 u16 16),Z3436,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1407,Z2072⟩,⟨⟨Z262,(R (R (R Z2861 u40 40) u52 52) u64 64),Z262,Z262⟩,⟨(R u86 Z926 86),Z3601,(R u86 Z926 86),(R u86 Z926 86)⟩,(R Z1525 u22 22),Z2228⟩,⟨⟨Z392,Z3094,Z392,Z392⟩,⟨(R u86 Z1078 86),Z3758,(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z1650,Z2338⟩,⟨⟨Z573,Z3303,Z573,Z573⟩,⟨Z1245,Z3879,Z1245,Z1245⟩,(R u116 Z1863 116),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z612 u80 80),Z3324,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u25 Z1297 25),Z3915,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1929⟩,⟨⟨Z179,(R u49 Z2699 49),Z179,Z179⟩,⟨Z724,Z3493,Z724,Z724⟩,Z1434,(R u41 Z2120 41)⟩,⟨⟨Z291,Z2962,Z291,Z291⟩,⟨Z969,Z3652,Z969,Z969⟩,Z1556,Z2255⟩,⟨⟨(R Z481 u9 9),(R (R Z3157 u121 121) u127 127),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1162,Z3803,Z1162,Z1162⟩,(R Z1737 u33 33),Z2367⟩⟩,⟨⟨⟨Z87,(R u113 Z2556 113),Z87,Z87⟩,⟨(R Z639 u9 9),Z3361,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1343 25),Z1963⟩,⟨⟨(R u1 Z195 1),Z2751,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z761,Z3524,Z761,Z761⟩,(R u25 Z1458 25),(R u105 Z2151 105)⟩,⟨⟨(R u39 Z316 39),(R Z2997 u121 121),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1016,Z3682,Z1016,Z1016⟩,Z1582,Z2276⟩,⟨⟨Z512,(R Z3184 u64 64),Z512,Z512⟩,⟨Z1187,Z3848,Z1187,Z1187⟩,Z1775,(R u39 Z2384 39)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2615 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z670 u73 73),Z3417,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1381 89),(R u39 Z1997 39)⟩,⟨⟨(R u65 Z232 65),(R u39 Z2803 39),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z883,Z3570,Z883,Z883⟩,(R u89 Z1492 89),Z2195⟩,⟨⟨Z354,(R (R Z3074 u52 52) u64 64),Z354,Z354⟩,⟨Z1042,Z3725,Z1042,Z1042⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u105 Z2313 105)⟩,⟨⟨Z547,(R u63 Z3227 63),Z547,Z547⟩,⟨Z1233,Z3867,Z1233,Z1233⟩,(R (R Z1843 u40 40) u52 52),Z2412⟩⟩,⟨⟨⟨Z155,(R u116 Z2673 116),Z155,Z155⟩,⟨(R Z697 u16 16),Z3445,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1411,Z2076⟩,⟨⟨(R Z270 u22 22),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z936,Z3615,Z936,Z936⟩,(R u86 Z1534 86),Z2232⟩,⟨⟨(R Z401 u80 80),Z3101,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u86 Z1122 86),Z3762,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R Z1656 u80 80),Z2342⟩,⟨⟨Z581,Z3307,Z581,Z581⟩,⟨(R u25 Z1257 25),Z3883,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u39 Z1874 39),Z2466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2475,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z589,(R Z3312 u127 127),Z589,Z589⟩,⟨(R u89 Z1277 89),Z3896,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R u39 Z1885 39)⟩,⟨⟨Z160,(R u116 Z2678 116),Z160,Z160⟩,⟨Z706,Z3454,Z706,Z706⟩,Z1417,(R u41 Z2085 41)⟩,⟨⟨Z277,(R u116 Z2883 116),Z277,Z277⟩,⟨Z945,Z3620,Z945,Z945⟩,Z1539,Z2237⟩,⟨⟨Z459,Z3113,Z459,Z459⟩,⟨(R u86 Z1129 86),Z3769,(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z1724,Z2347⟩⟩,⟨⟨⟨Z61,Z2522,Z61,Z61⟩,⟨(R Z617 u80 80),Z3330,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u89 Z1317 89),Z1934⟩,⟨⟨Z184,(R u113 Z2720 113),Z184,Z184⟩,⟨Z740,Z3501,Z740,Z740⟩,Z1439,(R u41 Z2125 41)⟩,⟨⟨Z302,(R Z2970 u57 57),Z302,Z302⟩,⟨(R Z985 u81 81),Z3660,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1561,Z2261⟩,⟨⟨Z498,Z3166,Z498,Z498⟩,⟨(R Z1169 u24 24),Z3823,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1753,Z2372⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2587 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z647,Z3378,Z647,Z647⟩,(R u25 Z1354 25),(R Z1973 u118 118)⟩,⟨⟨(R u1 Z206 1),(R u63 Z2789 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z766,Z3540,Z766,Z766⟩,(R u25 Z1466 25),(R u41 Z2171 41)⟩,⟨⟨Z328,(R Z3023 u57 57),Z328,Z328⟩,⟨(R u116 Z1024 116),Z3699,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1596,(R u41 Z2287 41)⟩,⟨⟨Z529,(R Z3205 u118 118),Z529,Z529⟩,⟨Z1195,Z3855,Z1195,Z1195⟩,Z1800,Z2389⟩⟩,⟨⟨⟨Z139,(R u116 Z2662 116),Z139,Z139⟩,⟨Z680,Z3425,Z680,Z680⟩,Z1400,(R (R u39 Z2002 39) u40 40)⟩,⟨⟨Z244,Z2817,Z244,Z244⟩,⟨(R (R Z904 u17 17) u22 22),Z3582,(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1510,(R u105 Z2207 105)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3082,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1065 u17 17) u22 22),Z3735,(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,Z1636,(R u105 Z2321 105)⟩,⟨⟨(R Z560 u73 73),(R (R u63 Z3232 63) u64 64),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u86 Z1238 86),Z3872,(R u86 Z1238 86),(R u86 Z1238 86)⟩,Z1851,(R (R Z2434 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z2484 u80 80),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z594,Z3317,Z594,Z594⟩,⟨(R u25 Z1290 25),Z3903,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z172,(R u49 Z2682 49),Z172,Z172⟩,⟨Z716,Z3460,Z716,Z716⟩,Z1427,(R u105 Z2101 105)⟩,⟨⟨Z284,(R Z2890 u118 118),Z284,Z284⟩,⟨Z955,Z3639,Z955,Z955⟩,(R u86 Z1543 86),Z2241⟩,⟨⟨Z473,(R u63 Z3121 63),Z473,Z473⟩,⟨(R (R u86 Z1144 86) u118 118),Z3776,(R (R u86 Z1144 86) u118 118),(R (R u86 Z1144 86) u118 118)⟩,Z1728,Z2357⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2530 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z622,Z3335,Z622,Z622⟩,(R u89 Z1321 89),(R Z1945 u40 40)⟩,⟨⟨Z188,(R Z2731 u118 118),Z188,Z188⟩,⟨Z744,Z3510,Z744,Z744⟩,Z1444,(R u105 Z2144 105)⟩,⟨⟨Z306,Z2985,Z306,Z306⟩,⟨Z997,Z3670,Z997,Z997⟩,(R u63 Z1568 63),Z2266⟩,⟨⟨Z502,Z3176,Z502,Z502⟩,⟨(R Z1173 u24 24),Z3829,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1761 u97 97),Z2376⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2591 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z654,Z3394,Z654,Z654⟩,Z1366,(R u39 Z1989 39)⟩,⟨⟨(R u1 Z213 1),(R u39 Z2793 39),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z770,Z3555,Z770,Z770⟩,(R u89 Z1479 89),Z2177⟩,⟨⟨Z334,(R (R Z3051 u121 121) u127 127),Z334,Z334⟩,⟨(R u116 Z1028 116),Z3706,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z1604 u127 127),(R u41 Z2294 41)⟩,⟨⟨(R Z535 u9 9),(R Z3209 u118 118),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1199,Z3859,Z1199,Z1199⟩,Z1822,(R u63 (R u39 Z2396 39) 63)⟩⟩,⟨⟨⟨Z148,(R u116 Z2666 116),Z148,Z148⟩,⟨Z690,Z3432,Z690,Z690⟩,Z1404,Z2069⟩,⟨⟨Z256,(R (R Z2838 u103 103) u127 127),Z256,Z256⟩,⟨(R u86 Z921 86),Z3591,(R u86 Z921 86),(R u86 Z921 86)⟩,Z1519,(R u105 Z2212 105)⟩,⟨⟨Z385,Z3091,Z385,Z385⟩,⟨(R u86 Z1072 86),Z3742,(R u86 Z1072 86),(R u86 Z1072 86)⟩,Z1643,Z2332⟩,⟨⟨Z567,(R (R u63 Z3236 63) u64 64),Z567,Z567⟩,⟨(R u86 Z1242 86),Z3876,(R u86 Z1242 86),(R u86 Z1242 86)⟩,Z1859,(R (R Z2457 u16 16) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2490 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z601,Z3321,Z601,Z601⟩,⟨(R u25 Z1294 25),Z3910,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R (R Z1919 u97 97) u103 103)⟩,⟨⟨Z176,(R u49 Z2693 49),Z176,Z176⟩,⟨(R Z721 u80 80),Z3465,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1431,Z2117⟩,⟨⟨Z288,Z2959,Z288,Z288⟩,⟨(R Z962 u17 17),Z3647,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1549,Z2246⟩,⟨⟨Z477,Z3141,Z477,Z477⟩,⟨Z1148,Z3787,Z1148,Z1148⟩,(R Z1734 u33 33),Z2364⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 (R u113 Z2550 113) 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z633,Z3347,Z633,Z633⟩,Z1340,(R Z1950 u40 40)⟩,⟨⟨Z192,Z2745,Z192,Z192⟩,⟨(R Z748 u16 16),Z3519,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u25 Z1452 25),(R u105 Z2148 105)⟩,⟨⟨(R u39 Z310 39),(R Z2993 u121 121),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1013 u52 52),Z3677,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u63 Z1572 63),Z2270⟩,⟨⟨(R Z507 u73 73),(R Z3180 u64 64),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1180,Z3842,Z1180,Z1180⟩,(R u39 Z1770 39),Z2380⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u116 (R u113 Z2604 113) 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z666 u73 73),Z3412,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1378 89),(R u39 Z1994 39)⟩,⟨⟨(R u65 Z226 65),(R u39 Z2797 39),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z774 u80 80),Z3561,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1486 89),(R u41 Z2184 41)⟩,⟨⟨(R Z349 u103 103),Z3062,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u116 Z1034 116),Z3715,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R Z1627 u16 16) u24 24),(R u105 Z2307 105)⟩,⟨⟨Z544,(R u63 Z3224 63),Z544,Z544⟩,⟨(R u86 Z1230 86),Z3863,(R u86 Z1230 86),(R u86 Z1230 86)⟩,(R Z1840 u40 40),(R u39 Z2400 39)⟩⟩,⟨⟨⟨Z152,(R u116 Z2670 116),Z152,Z152⟩,⟨(R Z694 u16 16),Z3437,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1408,Z2073⟩,⟨⟨Z265,(R (R (R Z2862 u24 24) u52 52) u64 64),Z265,Z265⟩,⟨(R u86 Z927 86),Z3603,(R u86 Z927 86),(R u86 Z927 86)⟩,(R u86 Z1528 86),Z2229⟩,⟨⟨Z395,(R u116 Z3095 116),Z395,Z395⟩,⟨Z1082,Z3759,Z1082,Z1082⟩,(R Z1653 u80 80),Z2339⟩,⟨⟨Z574,Z3304,Z574,Z574⟩,⟨Z1247,Z3880,Z1247,Z1247⟩,Z1866,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2506 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z613 u80 80),Z3325,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1298 25),Z1930⟩,⟨⟨Z180,(R u49 Z2700 49),Z180,Z180⟩,⟨Z735,Z3495,Z735,Z735⟩,Z1435,(R u41 Z2121 41)⟩,⟨⟨(R u86 Z292 86),Z2963,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z970,Z3653,Z970,Z970⟩,(R u63 Z1557 63),Z2256⟩,⟨⟨(R Z483 u9 9),Z3158,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1163,Z3806,Z1163,Z1163⟩,Z1749,Z2368⟩⟩,⟨⟨⟨Z88,(R u113 Z2557 113),Z88,Z88⟩,⟨(R Z640 u9 9),Z3363,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1344 25),Z1965⟩,⟨⟨(R u1 Z199 1),(R Z2756 u22 22),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z762,Z3525,Z762,Z762⟩,(R u25 Z1459 25),(R u105 Z2152 105)⟩,⟨⟨Z317,Z2999,Z317,Z317⟩,⟨Z1017,Z3684,Z1017,Z1017⟩,Z1584,(R u41 Z2277 41)⟩,⟨⟨Z517,Z3187,Z517,Z517⟩,⟨Z1188,Z3849,Z1188,Z1188⟩,(R u39 Z1782 39),(R u63 Z2385 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2617 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3418,Z671,Z671⟩,(R u89 Z1383 89),(R (R u39 Z1998 39) u40 40)⟩,⟨⟨(R u65 Z233 65),(R u63 (R u39 Z2804 39) 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z897,Z3575,Z897,Z897⟩,Z1497,(R u105 Z2197 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3075 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1056,Z3726,Z1056,Z1056⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u105 Z2314 105)⟩,⟨⟨Z548,(R u63 Z3228 63),Z548,Z548⟩,⟨Z1234,Z3868,Z1234,Z1234⟩,(R (R Z1844 u40 40) u52 52),Z2415⟩⟩,⟨⟨⟨Z156,(R u116 Z2674 116),Z156,Z156⟩,⟨Z702,Z3446,Z702,Z702⟩,Z1412,(R Z2077 u103 103)⟩,⟨⟨(R Z272 u22 22),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z941,Z3616,Z941,Z941⟩,(R u86 Z1535 86),Z2233⟩,⟨⟨Z402,Z3105,Z402,Z402⟩,⟨(R u86 Z1123 86),Z3763,(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R Z1657 u80 80),Z2343⟩,⟨⟨Z585,Z3308,Z585,Z585⟩,⟨(R u25 Z1261 25),Z3884,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u39 Z1875 39),Z2467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p649810 ok649810)
