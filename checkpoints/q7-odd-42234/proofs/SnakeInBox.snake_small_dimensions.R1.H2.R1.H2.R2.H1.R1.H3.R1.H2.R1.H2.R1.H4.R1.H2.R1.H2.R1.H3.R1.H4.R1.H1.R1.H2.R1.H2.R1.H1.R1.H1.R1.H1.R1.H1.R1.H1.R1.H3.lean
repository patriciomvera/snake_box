import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1821655 : Store4 := (node (node (node (node (node (lf 548883) (lf 16040583343) (lf 7449862223) (lf 811091)) (node (lf 50031738724379) (lf 855785096552530070) (lf 14564384981) (lf 3211559)) (node (lf 87650737709102135901454371) (lf 12819292335) (lf 15772459235) (lf 3318163)) (node (lf 6789194545579406164104) (lf 1035941177416278210) (lf 1049465172316979368) (lf 125355600674856))) (node (node (lf 13691617436) (lf 3691405347) (lf 14027440332) (lf 208914457788476)) (node (lf 981886983818403986) (lf 11584834534455804051482) (lf 122060489179290) (lf 3424565)) (node (lf 55528357437477) (lf 6644392003) (lf 128108474425509) (lf 3506535)) (node (lf 102816082665643) (lf 119310502109321) (lf 1071986469458690218) (lf 125356540198966))) (node (node (lf 10403111059) (lf 29140480991253) (lf 12544200349672429731908) (lf 3514795)) (node (lf 14832378013) (lf 1548349) (lf 121510263619740) (lf 3522881)) (node (lf 1026919682362613922) (lf 55531042086981) (lf 13208364209366475784230) (lf 3506547)) (node (lf 4094009381) (lf 129206375243971) (lf 892973) (lf 119860995244116))) (node (node (lf 954862087519248530) (lf 846777897163456660) (lf 103366625961301253300994070) (lf 3195157)) (node (lf 12819095707) (lf 103916332548252) (lf 6376071201) (lf 3342667)) (node (lf 100617059360931) (lf 1630279) (lf 7047274569) (lf 1490998)) (node (lf 7449485359) (lf 14832738507) (lf 16040943847) (lf 7449485359)))) (node (node (node (lf 1597603) (lf 3288703017) (lf 13893198023) (lf 1859763)) (node (lf 10404368998033204142098) (lf 1515577) (lf 1794139) (lf 3522857)) (node (lf 15235063971) (lf 1441185969646010416) (lf 15504007363) (lf 3490145)) (node (lf 8560118009301034123400) (lf 1646665) (lf 13355938164705535475754) (lf 102266661453876))) (node (node (lf 1695903) (lf 92484965266054652776169490) (lf 6107603027) (lf 16040845503)) (node (lf 1946378261) (lf 105016045559963) (lf 6241869853) (lf 3359031)) (node (lf 10773348923201055662114) (lf 13624729795) (lf 128108474179749) (lf 3457387)) (node (lf 129205167038635) (lf 8560262138234951729288) (lf 1941613) (lf 116560715481146))) (node (node (lf 1220629) (lf 11363464596172608667668) (lf 119311307415701) (lf 3227913)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 6376087583) (lf 3342661)) (node (lf 56628003282983) (lf 125907571876035) (lf 131407143526567) (lf 3187075)) (node (lf 12684992683) (lf 129207314800843) (lf 130307900350637) (lf 119861129461846))) (node (node (lf 1252030385236402194) (lf 93694038668630720082395158) (lf 122610110881991) (lf 3211543)) (node (lf 14966841503) (lf 4228341815) (lf 1585318752055656480) (lf 3424597)) (node (lf 819750800968704162) (lf 12027664488512367419458) (lf 7047258153) (lf 1753174)) (node (lf 7449468967) (lf 15906513101) (lf 16040943791) (lf 7449468967)))) (node (node (node (lf 17717329929) (lf 11879694508) (lf 16040714439) (lf 1777849)) (node (lf 120407060603027) (lf 3825639465) (lf 122610379350219) (lf 3260715)) (node (lf 12013887651) (lf 1441184869865881632) (lf 8634112179769926238370) (lf 3391845)) (node (lf 58826892337187) (lf 99135754527527676485877768) (lf 131407546245291) (lf 119858847760436))) (node (node (lf 1812111379) (lf 12148170899) (lf 5839151171) (lf 3195139)) (node (lf 4093878293) (lf 105015911276699) (lf 761933) (lf 3522871)) (node (lf 125905692565667) (lf 1613893) (lf 1062975421309026468) (lf 3441009)) (node (lf 837765199746654370) (lf 58829979623499) (lf 7315742765) (lf 128655343566906))) (node (node (lf 1243022086335799314) (lf 99517816152213) (lf 118761551593620) (lf 3260685)) (node (lf 4228128799) (lf 4094074909) (lf 14967070935) (lf 3375433)) (node (lf 56628540203047) (lf 125907840344261) (lf 1071984270166999206) (lf 3416479)) (node (lf 15906250925) (lf 1679437) (lf 130307430383788) (lf 125358956118106))) (node (node (lf 118209782145171) (lf 11437260579116744491030) (lf 118761685827734) (lf 3244315)) (node (lf 1319070) (lf 4228309023) (lf 6913040483) (lf 3408215)) (node (lf 1384489) (lf 118211393167559) (lf 128108608659625) (lf 1917034)) (node (lf 11879702695) (lf 8707854109071898132676) (lf 7449976913) (lf 11879702695)))) (node (node (node (lf 147339658756124) (lf 3959857203) (lf 5436465225) (lf 25502253116)) (node (lf 120409073901723) (lf 12416622761) (lf 122060556427466) (lf 3457327)) (node (lf 29139809902627) (lf 5570601027) (lf 13134550210374361710628) (lf 3359079)) (node (lf 58827831894059) (lf 128107668906183) (lf 131407411962027) (lf 102266795671606))) (node (node (lf 5570256915) (lf 12550824099) (lf 102157552558725185994768402) (lf 3293443)) (node (lf 10537361557) (lf 855787295844221082) (lf 121510733455517) (lf 3350935)) (node (lf 125906229469349) (lf 55531042021443) (lf 13208364209916567371846) (lf 3359091)) (node (lf 3288703019) (lf 12175328513094859710530) (lf 893029) (lf 125357748158536))) (node (node (lf 117110136348821) (lf 846777897163571364) (lf 48934106587207) (lf 3211535)) (node (lf 6375596055) (lf 4094074909) (lf 14967038159) (lf 3490121)) (node (lf 127004935774371) (lf 1026932878649893058) (lf 1908841) (lf 3539325)) (node (lf 8707709976289488486564) (lf 6241755205) (lf 7449960495) (lf 8707709976289488486564))) (node (node (lf 117659959222418) (lf 101717107859607) (lf 48934106603593) (lf 3178789)) (node (lf 3422855203) (lf 105015911309471) (lf 6913024067) (lf 3359067)) (node (lf 128104447402149) (lf 127007486173379) (lf 15638241481) (lf 109962437656616)) (node (lf 12819226795) (lf 6375989323) (lf 1657385143260479536) (lf 12819226795))))) (node (node (node (node (lf 141841429446674) (lf 8781505959783715651750) (lf 14027448523) (lf 811059)) (node (lf 50031738740763) (lf 828762948696850582) (lf 14564384969) (lf 3309863)) (node (lf 11208532131) (lf 12819292319) (lf 15369789635) (lf 3375457)) (node (lf 8560118009301034123428) (lf 1035945575462789314) (lf 1925227) (lf 126455112319016))) (node (node (lf 647215) (lf 3691405331) (lf 14027440328) (lf 1958111)) (node (lf 981886983952621714) (lf 11584825526706189451290) (lf 1810525) (lf 3473717)) (node (lf 55528894308389) (lf 13356277955) (lf 130307497681093) (lf 3359083)) (node (lf 129204361732267) (lf 8560262142083443769540) (lf 1071986469458493610) (lf 126456051843126))) (node (node (lf 12013723795) (lf 11363464596172608782372) (lf 12544200349672429731860) (lf 3547567)) (node (lf 12684861589) (lf 4094124085) (lf 1826911) (lf 3547567)) (node (lf 1026919682631049378) (lf 11953868503918762827842) (lf 128108608643271) (lf 3539315)) (node (lf 90673421238059478307651620) (lf 129207314784459) (lf 7315693645) (lf 125358553464916))) (node (node (lf 1237015) (lf 1499191) (lf 12617996333166656897046) (lf 3277077)) (node (lf 14966579355) (lf 103916332482716) (lf 6376005665) (lf 3342675)) (node (lf 127005338427555) (lf 56630687899719) (lf 7047274537) (lf 1523770)) (node (lf 3154468903) (lf 15906480331) (lf 131407411994831) (lf 3154468903)))) (node (node (node (lf 13020446866) (lf 401453) (lf 14966972619) (lf 1851570)) (node (lf 102815008792731) (lf 3825655861) (lf 12765570287955625001034) (lf 3162411)) (node (lf 11476983971) (lf 1441185969646010400) (lf 15504007331) (lf 3514795)) (node (lf 8560118009301034107016) (lf 44535120453701) (lf 13355929156955920744490) (lf 109963242962996))) (node (node (lf 1695919) (lf 12282405043) (lf 5704933443) (lf 15973728446)) (node (lf 4093878299) (lf 103916399648923) (lf 6241869909) (lf 3408183)) (node (lf 99517145063587) (lf 15235342531) (lf 1062977070778040516) (lf 3285391)) (node (lf 129204361715875) (lf 8560262142083443769480) (lf 7315742821) (lf 117660227125306))) (node (node (lf 46731190509587) (lf 101716973740197) (lf 121510330671253) (lf 3178765)) (node (lf 1302559) (lf 4094124077) (lf 6376054863) (lf 3162439)) (node (lf 56628540153895) (lf 117111747289283) (lf 127008828350631) (lf 3219847)) (node (lf 15906218155) (lf 129207314768067) (lf 130307833233612) (lf 125358687682646))) (node (node (lf 1252047977422446610) (lf 11437260579666835947558) (lf 122609976533143) (lf 3277079)) (node (lf 8191210140627843104918) (lf 4228341807) (lf 1585318751787155488) (lf 3473749)) (node (lf 1035923583082487970) (lf 12027736546106405347394) (lf 7047028777) (lf 1785946)) (node (lf 7449600047) (lf 14832738501) (lf 16040911055) (lf 7449600047)))) (node (node (node (lf 1376393) (lf 11879694504) (lf 16040845519) (lf 15638143161)) (node (lf 120409073885339) (lf 101717107974313) (lf 122610379350171) (lf 3309867)) (node (lf 15235113123) (lf 1597507) (lf 1876069) (lf 3424613)) (node (lf 58827831877675) (lf 119310502125765) (lf 130307900334283) (lf 125356405981236))) (node (node (lf 3422724115) (lf 12550856883) (lf 5839151123) (lf 3219847)) (node (lf 6241361941) (lf 105015911211163) (lf 761885) (lf 3359035)) (node (lf 125906229436579) (lf 46734143692867) (lf 1062977070777794724) (lf 3457393)) (node (lf 1053937981860438178) (lf 58829979639883) (lf 7315742821) (lf 116561655005256))) (node (node (lf 1243039678521843730) (lf 103916265447573) (lf 120960574849172) (lf 3293453)) (node (lf 6375612447) (lf 499765) (lf 122610245099679) (lf 3408201)) (node (lf 10846928735012546469922) (lf 125908377215173) (lf 1044962122311188646) (lf 3441021)) (node (lf 12684992677) (lf 5167996997) (lf 1957999) (lf 126459138850916))) (node (node (lf 118209782210711) (lf 101717107957927) (lf 122060220711062) (lf 3277083)) (node (lf 1319068) (lf 34638576148527) (lf 7181475939) (lf 3424599)) (node (lf 89464347826477860678582308) (lf 127007486189767) (lf 15638257865) (lf 98967321215016)) (node (lf 12819243183) (lf 5436465227) (lf 7449976881) (lf 12819243183)))) (node (node (node (lf 1417373) (lf 3557187619) (lf 663631) (lf 25502122044)) (node (lf 120409073868947) (lf 101717040857256) (lf 122060556427418) (lf 3277107)) (node (lf 55528088969251) (lf 6644342851) (lf 13134568226422339960868) (lf 3408231)) (node (lf 58827831861283) (lf 119310502125705) (lf 131407411765419) (lf 109963377180726))) (node (node (lf 10134659219) (lf 12550824083) (lf 1744981) (lf 3326211)) (node (lf 12684861595) (lf 855787295844155546) (lf 121510666338508) (lf 3375425)) (node (lf 125906229502117) (lf 46734412161093) (lf 13208364209916567371814) (lf 3391859)) (node (lf 3020251173) (lf 120410416455883) (lf 7315693645) (lf 126457259802696))) (node (node (lf 98966516703378) (lf 846777897163571348) (lf 52232641470535) (lf 3244303)) (node (lf 6375858207) (lf 103916399665325) (lf 14967038111) (lf 3162443)) (node (lf 100617059377319) (lf 1026937276696404162) (lf 7047274597) (lf 3383707)) (node (lf 1433647) (lf 7315497029) (lf 7449927759) (lf 1433647))) (node (node (lf 117659959279767) (lf 105015642841239) (lf 5973401673) (lf 3227941)) (node (lf 2886000675) (lf 12819325111) (lf 6913024035) (lf 3391835)) (node (lf 101716168335497) (lf 127008023044291) (lf 15638241449) (lf 116559507521576)) (node (lf 16040452267) (lf 7449731147) (lf 1657385143260282928) (lf 16040452267))))) (node (node (node (node (lf 1335443) (lf 1450033) (lf 14027448519) (lf 679987)) (node (lf 50031738707987) (lf 855785096552431766) (lf 14564368585) (lf 3408169)) (node (lf 11476967587) (lf 860289795624386718) (lf 15369789603) (lf 3408225)) (node (lf 8560081976655523119240) (lf 1035945575865450695) (lf 61030076801099) (lf 128654135607336))) (node (node (lf 148439304618014) (lf 3959840803) (lf 14027423944) (lf 1958079)) (node (lf 1286173) (lf 105016045559987) (lf 6241869909) (lf 3506485)) (node (lf 55528894341157) (lf 13624713411) (lf 125909316706469) (lf 3391851)) (node (lf 102815948431523) (lf 7969930299079227113608) (lf 1062978719843958954) (lf 128655075131446))) (node (node (lf 12013756563) (lf 11363464596172608782356) (lf 121510599237829) (lf 3383707)) (node (lf 14832345237) (lf 4094124077) (lf 6376087639) (lf 3178821)) (node (lf 1368103) (lf 11953940561512800755778) (lf 128108608643239) (lf 3252619)) (node (lf 11879686315) (lf 120410416439491) (lf 7315693613) (lf 126458065109076))) (node (node (lf 47832446984211) (lf 31339772796967) (lf 12617969311018801217558) (lf 3326229)) (node (lf 12819095703) (lf 103915929829532) (lf 5973352481) (lf 3375445)) (node (lf 127005875298467) (lf 56630687883331) (lf 57731273269289) (lf 1638472)) (node (lf 4228243499) (lf 14027432133) (lf 131407411994799) (lf 4228243499)))) (node (node (node (lf 1122313) (lf 401449) (lf 16040714443) (lf 1908953)) (node (lf 120407194837147) (lf 31339772813353) (lf 12765570287955625000986) (lf 3195179)) (node (lf 12013854883) (lf 1441185969645944864) (lf 15772442819) (lf 3539297)) (node (lf 1400875) (lf 44535120437257) (lf 131407546245347) (lf 116560312827956))) (node (node (lf 13825851550) (lf 12550840499) (lf 5704933395) (lf 3162371)) (node (lf 2214830101) (lf 103916399583387) (lf 761941) (lf 3424567)) (node (lf 125905424130211) (lf 15235375299) (lf 1062977070778040484) (lf 3375473)) (node (lf 129205167055019) (lf 8560262142083443753096) (lf 893035) (lf 125356808634426))) (node (node (lf 46732801122323) (lf 101716973740181) (lf 120960776315076) (lf 3195149)) (node (lf 2214846491) (lf 4094124061) (lf 6376054815) (lf 3211591)) (node (lf 56628003266595) (lf 125908377182403) (lf 131407143297191) (lf 3375485)) (node (lf 11879686309) (lf 981897982156300482) (lf 130307833233580) (lf 126458199326806))) (node (node (lf 100615985488019) (lf 11437260579666835947542) (lf 122060287959238) (lf 3326231)) (node (lf 270367) (lf 4228341791) (lf 1585317652275527712) (lf 3490133)) (node (lf 1035927981531660455) (lf 118210990497987) (lf 15638257893) (lf 1867876)) (node (lf 91277957943850287122169894) (lf 15906480325) (lf 16040911023) (lf 91277957943850287122169894)))) (node (node (node (lf 1638537) (lf 1466419) (lf 8781650092566125297862) (lf 15571026104)) (node (lf 102815008776339) (lf 12416639157) (lf 121510733373595) (lf 3326251)) (node (lf 8338730055520019054755) (lf 4765294659) (lf 13134568226422340206660) (lf 3457381)) (node (lf 32438747488291) (lf 128106595147973) (lf 130307900137643) (lf 126455917625396))) (node (node (lf 1812127763) (lf 12282388643) (lf 6107586627) (lf 3227907)) (node (lf 6241624093) (lf 102816351084699) (lf 6241820749) (lf 3391803)) (node (lf 99517413531813) (lf 55530236715075) (lf 1892455) (lf 3482023)) (node (lf 1053944579064422562) (lf 58829979607107) (lf 59930565189709) (lf 117661166649416))) (node (node (lf 117108525670547) (lf 101716973625493) (lf 990910679573102740) (lf 3326221)) (node (lf 2080595991) (lf 499757) (lf 14967070927) (lf 3424585)) (node (lf 10847144907794660253730) (lf 125908377247941) (lf 1071984270166769830) (lf 3473789)) (node (lf 15906218149) (lf 5436448837) (lf 7449960551) (lf 128658162139236))) (node (node (lf 100066162565266) (lf 101717107957911) (lf 1777753) (lf 3490077)) (node (lf 2617548835) (lf 34638576148511) (lf 6778806307) (lf 3473751)) (node (lf 89464347826477860678582280) (lf 127008023060679) (lf 15638257833) (lf 100066832859176)) (node (lf 16040468655) (lf 5436465223) (lf 7449747505) (lf 16040468655)))) (node (node (node (lf 1679517) (lf 3557187603) (lf 663629) (lf 208914457788476)) (node (lf 837756402579759250) (lf 1531963) (lf 999920078253801626) (lf 3375413)) (node (lf 55528894275619) (lf 5033746499) (lf 130307766132963) (lf 3424615)) (node (lf 10994520702001000833058) (lf 128107132035269) (lf 129207851638955) (lf 116560447045686))) (node (node (lf 10403094675) (lf 6863008549520194945170) (lf 46734814781461) (lf 3449251)) (node (lf 14832345243) (lf 846779546229620890) (lf 121510666338460) (lf 3408193)) (node (lf 810742502202319010) (lf 55530505183301) (lf 13208337187768711561254) (lf 3424627)) (node (lf 3288703013) (lf 129206509478091) (lf 7315693613) (lf 128656283091016))) (node (node (lf 116558702747794) (lf 828761849185206420) (lf 52232641470487) (lf 3260687)) (node (lf 12819112095) (lf 103916399665309) (lf 1004422578034032798) (lf 3195211)) (node (lf 127005338443943) (lf 1026937276964839618) (lf 57731273498697) (lf 1376296)) (node (lf 3288719403) (lf 14027432139) (lf 7449927727) (lf 3288719403))) (node (node (lf 1269787) (lf 105015642742935) (lf 5973385289) (lf 3309861)) (node (lf 3422871587) (lf 12819325103) (lf 7181459491) (lf 3440987)) (node (lf 101716168319113) (lf 127008023109831) (lf 128108474212521) (lf 117659019165736)) (node (lf 12819226791) (lf 6375989319) (lf 1657385142991847472) (lf 12819226791))))) (node (node (node (node (lf 1597587) (lf 401455) (lf 14966989007) (lf 203416228479026)) (node (lf 10404224882845128286226) (lf 855784546461073558) (lf 119311374647496) (lf 3424553)) (node (lf 12013838499) (lf 4228358193) (lf 15772475619) (lf 3440993)) (node (lf 8560118005452542083208) (lf 1035945575865442498) (lf 13355938164705535475786) (lf 100067638165556))) (node (node (lf 1433759) (lf 3959840787) (lf 5839167571) (lf 1827007)) (node (lf 2214830107) (lf 105016045559979) (lf 761947) (lf 3522869)) (node (lf 10773132750418941878306) (lf 15235326147) (lf 130307766132933) (lf 3441003)) (node (lf 129204227498147) (lf 8560226109437932765320) (lf 1071985919098699946) (lf 109963645616186))) (node (node (lf 801725406134829203) (lf 11363446580124630417428) (lf 121510599237781) (lf 3178761)) (node (lf 14832607389) (lf 499771) (lf 6376087631) (lf 3227973)) (node (lf 56627600613411) (lf 117111478853827) (lf 131407277777063) (lf 3449251)) (node (lf 11611234469) (lf 129206509461699) (lf 130307900350669) (lf 128657088397396))) (node (node (lf 47832447049751) (lf 34638307680295) (lf 12617996333166656798742) (lf 3162391)) (node (lf 14966579351) (lf 1564735) (lf 1585318752055656528) (lf 3391829)) (node (lf 127005875364007) (lf 56630687948871) (lf 7047258185) (lf 1736788)) (node (lf 4228243495) (lf 14832771277) (lf 16040943823) (lf 4228243495)))) (node (node (node (lf 17717067785) (lf 97318524526761) (lf 14966972615) (lf 1908921)) (node (lf 102814874558611) (lf 3825655849) (lf 12765561280206010400794) (lf 3244331)) (node (lf 15235080355) (lf 1441185969377509408) (lf 15772442787) (lf 3375461)) (node (lf 58827026571307) (lf 99135754527527676485877828) (lf 131407546245323) (lf 117659824472116))) (node (node (lf 1543675923) (lf 12148170915) (lf 6107619411) (lf 3187075)) (node (lf 4093911069) (lf 105015911276715) (lf 6241820701) (lf 3473719)) (node (lf 99517413499043) (lf 1017924579749298371) (lf 1044961022799544484) (lf 3408241)) (node (lf 129205167022243) (lf 1663051) (lf 7315742797) (lf 126456320278586))) (node (node (lf 46732801187861) (lf 103915996995733) (lf 120960776315028) (lf 3244301)) (node (lf 2214846487) (lf 4094074925) (lf 122610245099727) (lf 3342663)) (node (lf 56628540137507) (lf 117111747322053) (lf 1071984270166999238) (lf 3391869)) (node (lf 12685025453) (lf 1053955576194228418) (lf 130307833036972) (lf 128657222615126))) (node (node (lf 118208171532435) (lf 11437233557518980268054) (lf 122060287959190) (lf 3162395)) (node (lf 270365) (lf 4228309039) (lf 1859683) (lf 3359063)) (node (lf 1035927981531652258) (lf 127007083520195) (lf 128108608659657) (lf 1884262)) (node (lf 11879702699) (lf 15906611405) (lf 1076488969238724782) (lf 11879702699)))) (node (node (node (lf 630829) (lf 3691421747) (lf 1712209) (lf 25502253148)) (node (lf 120407194820755) (lf 12416639145) (lf 122610245001371) (lf 3457325)) (node (lf 1351717) (lf 5033730115) (lf 13134568226422340206628) (lf 3539301)) (node (lf 58827026554915) (lf 110514274869385) (lf 131407411962059) (lf 128654940913716))) (node (node (lf 3422773267) (lf 12282388627) (lf 6107586579) (lf 3260675)) (node (lf 85837127663781805736280084) (lf 855787295844221098) (lf 121510733455565) (lf 3522875)) (node (lf 125905692598437) (lf 46734412128323) (lf 61029942616163) (lf 3539313)) (node (lf 1417261) (lf 12175256455500821782594) (lf 59930565189677) (lf 119860189937736))) (node (node (lf 117110136283283) (lf 103915996881045) (lf 1761367) (lf 3162383)) (node (lf 4228112407) (lf 499741) (lf 14967070879) (lf 3457353)) (node (lf 100616656707747) (lf 954875284611965122) (lf 1071983720075411622) (lf 3506557)) (node (lf 15906349229) (lf 6241787981) (lf 7449960527) (lf 128658296356966))) (node (node (lf 117658348609682) (lf 105015777091751) (lf 5973401685) (lf 3522851)) (node (lf 2885984291) (lf 105015911309487) (lf 7181492323) (lf 3490135)) (node (lf 101716168335525) (lf 118211393151171) (lf 128108608430249) (lf 102265856147496)) (node (lf 11745452199) (lf 5302214727) (lf 1657385143260479568) (lf 11745452199)))) (node (node (node (lf 1679533) (lf 3959873587) (lf 663625) (lf 208914457788476)) (node (lf 981871590655615122) (lf 11584834534455804051498) (lf 120960977551514) (lf 3391797)) (node (lf 29140078370853) (lf 6644359235) (lf 128108474425541) (lf 3457383)) (node (lf 10994736874783114616866) (lf 128107668906181) (lf 1071986469458690250) (lf 117659958689846))) (node (node (lf 12013707411) (lf 1482805) (lf 51132995510293) (lf 3482023)) (node (lf 10805813397) (lf 855786745484361882) (lf 121510666272924) (lf 3440961)) (node (lf 1026915284316102818) (lf 55531042054213) (lf 13208364209916567142438) (lf 3473779)) (node (lf 7315267629) (lf 120410282221763) (lf 893005) (lf 117661971955796))) (node (node (lf 116560313360530) (lf 846776247694688404) (lf 12617996333166656897094) (lf 3178773)) (node (lf 10671579287) (lf 103916332548268) (lf 6376071249) (lf 3260747)) (node (lf 127005875314855) (lf 1026937276964864197) (lf 57731273498665) (lf 1474612)) (node (lf 3288719399) (lf 13758980293) (lf 61030076833871) (lf 3288719399))) (node (node (lf 50029725442067) (lf 855785096552530086) (lf 119311441764553) (lf 3162407)) (node (lf 3422904355) (lf 12819325087) (lf 15504023779) (lf 3490139)) (node (lf 128105521160357) (lf 963883583378350274) (lf 15638012073) (lf 119858042454056)) (node (lf 16040452263) (lf 7449731143) (lf 1657384043480219696) (lf 16040452263))))))
set_option maxRecDepth 524288 in
private def p1821655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25f61e484148e531cd439446a18e8e1a82392c7510e4925ee2e3859f07be14aa32bc0e30571009632b802485b312cc16c861a92f307ac0f4826a8ca70064380865292ef180428a4095812a002a4bac5ad0c3125ce25387c092e32194378494f929e17da318c63100051b1e3a286c692df16ac3e34061807a02e4030496d820a050a4b5c10d02160ada4b4c4a70c2d259e0e382b692cb053c27d853a92c706bc15b4961882600b24afc5ad0f8d2576085816e92b70db4236495989a218aa4abc20512ab05140c048ed8bee1c66476871892a7039c01649518bf2253e30c880590ca1cba2e6c2bf056e02ec40245cb8b96007c2e646cb8e921b2a4a6c25d007624fa4a5c15f04fd25262b488ca928f0594143494581ca03a4423417f83f606ca0bec17f02fa0eb24a1c41f0baa15842d685f6928311dc463493f84ba0964061805c927b0b1c3d8471589e21c5249dc28f043e0ba4135473b8e76181a49cc33f0ec924de214876a926b136c26c802c919311f421488c8926702ec0104931860200b2497c219042e1e62495c12312562372496c4f109e61f5a32bc7490cad24ae42c824292530c941e748cd8c0e233422f466b8902113a32ec02500d21974395866a924f16cc30b4925841a17fa491c55b0a2924862dc833f10f7185c43d84408dd31d1c374491f8466182a48ec5670c2e246e31e85168e271d1c38949198536185248bc59d0941244610b89010516244248ac1090a211b563a386d4922711fc3f249118ea61ab413646b18d861ac2360c00700821b02487c59d057d2436022809c921713fc484c22b0c15241e27885b90ff51d3e3a8874e920b08f430548d388f6234a481c56d0aa11d3e3a7861692030b4c30d47338e6a1cca47fc41f071d23f6118860a8ddb13fc09c85710a5d1a9637686a5048923ee2d584f30a2d23e6136882504d5196e32d80248e131c2c38448f78b5a185a47ac00701361b02418c8310b1123ce160861a91e30b2430d47038dde1c0a477c84d0e9923b63ad872c91d708b415c48e989d2186c473c8650e0923962ea84f70a71238e10b824291c3015c12f48df919e182a46ec123109516662cc82be91b716a428a48d98906185246bc14b0a75235623e88d3883e139a356c7470d591c763a3871c91a3141c2cf48cf800a001c28848cd8de21d4439d480d901a2302465c20d0bf1232619f8440918f109c22048c586c20e9a461c297050523062138442917f05942ab46c1879e1282321c6430d81187e21384ad088621ec30f463d8c7a1c4a45ec2950456096245dc41f0bed22e620f85fe916f0cf428a48b585d209b2459c5b30c3116d627985b506821452318c74b0c6119363268024837b07040de83108fe30d8c20f85f70e5a1d6c3f848b1842e09b2457c0ed05e20c3a325c64b00311fee19f85148c5f18bc3fd48ad86c6117a38ac33f0a2a1c54220419b8326066c246848b010202141da83b10fed1b6e3a486da85c30c941ef835c85bf0b8400d82de9157010c03a48a982be0622453c3eb06ad2296039802c91470fac1ae48a191421de42b487b8914315ac2b38780913f1f2c2ad87cc913b13fc297489b86e6153a44cc5eb0059225e0ea80208daf1cd436b48958b5214aa449c3610aad22460a2826a8493216412446f38e8e1bca406c80d08bd1bbe3ad86ee911f0d8c29c488d8a02182a445c0570136011a444c2c905411b9e37387510e09221e1918380910b0a5430a488381360afa344c6430d111a1e3a38686910321f430d487f86a614aa43ec63d0d4121ee31e86e890f313c429c487789e214f243ac15f0aa121ce11982fb057121c61ba854e8e2307f4016469f8ea21a7a35dc7510e211aa6354875b0d7519be3a4866e90df15fc42d486d84560a54140486b858e186a34ec6070d3a1d6c39c4869899e219e1e484a090cb1d443a7486389021852353c6430d4d190632086ec8e2b1c5439a86ea90c31bb4352c70b0d49217e369885d8ea21b9a42dc2990c29216631f86a290af134423946b3894e186a322c6450d651b6632086d888030d9c22f84010a71215623f847090a708ac14a82828d2319cc395869090a308641648242909f1a74426c75b0e31212e27885169093031c25f83e107de1692423c48108dd21160ee819c90870c5c1e983b7068a210636d87490d8920fe297852d07da0d5a41ec411105d20ee2f68411005920e60d785a6906f13cc2d58588906b05642ba8552906713cc2d9858690631d34391c75b0e4520be100802c905b0aac24d482b85fe20a617e802c904f1414305482580ce0194411471f8e6a1c7a411c14f02a21f863f0800290430124221481f8192008240ec2ff09b618aa40dc0f301d5206606382b8902f026c24d463f8c7e1c5240ac14b04d5203640686ee9027135c408c4d50059203e283860a901b1914372480b8a6214ac2bd813c8feb000c09287f4901308e4403c23b001520162d085a703ae200e1f1802090030f0c01047ff8bd219662f3802c8c9b1964319c0190c6619323fec5d50a751fee31680028ff314341e585a48fef000c3fac0190c5a1d2432547f38eb61aa23f8c7190a711fbe1e487ed89aa12623f5c6090fb51fa62dc87e785a618623f2c37508d91f8e1e2832e8fc30094318874b0cb11f7e32c80248c7b18f43a947dd864e0c942cf47db82be154a3ecc0b90041) (q (ReplayFast.packedGroup 6 0x2a26544851495530f8401047f5823a1fd2553c30300ed2a9614a827e90c3091443084429547037c03a4aa18a1209be285800a83cf09b40f3826e953f057c14b81868ffb13dc3fe49b98c1226e254ec471081e221a54dc33108992a66214848c952f03dc0dd819e952b00ec02d4a938e9a1adc2454a918d361d62320c6410ced2a3e213877a951b0e541918358951715a409188fa951318fc328464786760e3a008c0250c8e0042519c4ff14652a1e23d8363150b14e4300845e947308d451c4a8385962a062e0861893a3052c4e8414789f6051c29d4a4b9496168253fc32514fb0f7c1ac4a7b946e114a53cc8e709d929de51788f094eb19243274a73883a0f6c2fb40b381de02cc2744a7188fe1132537c02f00d529b620f877894d714b4298857906ad21f643e88f094d321f41224a6786a61142532c43108bd298e47888e709cd298637f860a94bf15b430a4a5d884e117a52dc57310e12966036828094af08d400547e589061f9252aca43001527c616189f094a728dc2274a51946e19aa527c485144d29363358a37093528fe51f849894971c042964a4989de14ea521c2370c1512a62548a42948f08d4522c50f0c15290e040848c912705144494a41946e127a51fc0e3093d28f61e5800a9477059c2ab4a3982c209fa51bc0b9007a016a51ac0b908a528ce2b78870946306342d04973895a25ca36bc4a70ed5036e06d84cb0fbd1a8e35186d7071d28be3ab870909d128b6017843308c5106620c84ea945718242a84a2986a614ca513c3530899046608c87f6944b10cc01a846294470d34226442d885a01342214a218e3e194219bc0250fbe192c19b8630943f1b743ef442b885610b43184a1d89fe27ac1bd883e9437042c0d846a58d4a23020f4c37d005907860f081e902e50cde21583370881286603e849a942f141c2d04a15867e146a348c0890d22067a509c4830759284628781a70b41283e2138462941b0b0c076830a941714042e485308b7716ec20e85f69413048c28d4a07881624a2502c4290ecd280e21b8634940305240a387e093ff14bc29581d5027927f621b843501061f824fdc41f0f7927e61dc86db0c9527de373844093eb1c0c46949f388ee11ec3d949f1841a0a4418449ef8ada15e43dd49ed88220dfa4f5c4ff0ada153a4f4c34d065d279e27f852a8413182414041c382420b1410481930385279631a868f033d278e04287f693c30c0c01649db89e213cc3d785e10f611bee4ed87668717083437d436b868a000c364431f863e0fd42218441009a0e2c1ea836a93bf18bc32f80508b6f1adc391819b0b11070e2db81c28d9713c427a89d886d70d1436286cb0c5e13ec1b549dd846a05aa4edc4770ed127661fb836b13af000c36749d5868211023e0c7c1098a1efa4e9c7df0cc2014239ec2c30e79274610f826a939f068c2d149cd88a20c8c23849cb880e103c1d549c985d20b1c18445cd835e17324e3c41d083619324e2c7b105d20a824e1c7cf0f9a17542c449c18f4a16cc3d049bf83f607fc08a49bd82c6155a4ddc02b081626e62d381cb036126de3b789430ec926d6073807a8847101c21149b3924a1d724d8c40f070d26be2ea8586935b038c04e49ab925a16cc28a49a989e614524cac5010e8e26524d3c50f134b08bc30549a38a1a182a4d0c0e700ed267e284854e933b08bc305810904b1266e3ae828f0ec126662d685b90fa9265e04e849e932b14041a683cb08a6167c0e5849f0b8e1f624c9c00902220f342d34991931a12fc226498f869a002a4c6c451018a11323a3c4b70e8d262e0388280930f0c941a587508e8b00141188744925723c430b85b90f251d2e16485b90e961d6e43e86188ea3167c0e585d08e030414380474b8246214222ac59f039617441f683ef08a91d262ad87828e8f124425c81cb00411d1602b874384ba096c0e9813e8e830f2c1e1849106b2113239fc4850ae6185239ec2190522048c121473b85d20a3c18446ff846a1bfa39cc501069a1cd61e5832e8e571214385c5790c29072e2cf81cb0b4d1c060e3813c8dff08dc00546fb843e0ba4147814b04d61aa635483088df3048442546f7842e261a35cc55f1255187e23b861e80331ae400c40038d72000a34ac6b90d2919b635c866c8ccb1ae433246398e0218e231dc72b0c7518de39586368dbf1cac36f46358e8a18d233dc7450cf519263a286488dbb1d2c36e468d8e961a32330c74b0cc11a2e3a4868a8cff1d2433f46678e92199a33ac7470ce91b8e3a8873a8d871d4437d46b58ea21ad232ac75b0ca91ade3ad86f882031b0c080469b8d861ada05bc70b016d1a6638586fe8d2f1c2c37b41ed8e6a07b20e1c7350385181e3a186068cef1d0430346758e7a181a32ac7390c0d194639f860688731b8c21c42298d3608a20f6c69903d9070e34b81c2820319dc08040b78cea02da00cc6550031193e32780188c77194400c40038c76000a31cc639000518de31b80028c6b18d400148398a1e20e248ec5b912391c562ae871491bf011446f49078ac2241a4bdc50112f5251e11a894691bb157c46e48358a1620d24b6c57911b121160e3896c837306e4422492987be24a24c4c57b0c2918b627884f909f6000c094862d0e9219e24c3c6030442049c28b4985818e13044c1c01f05c926061e4849892ff0f2428385e30b3d) (ReplayFast.packedGroup 6 0x1da5fcc5ed0c552f6e06f8bda92f316b43cb497781d2038424d46f786e211b233fc67f0cf11b7616a820b061119f6325864f004a19ec37b8978824f049c31c867c80df01bc005468d81ca011a215c097128e002a166c9770e0902de2418b5c809712b449387550e5220dc419874d0d6e1ccc3a987130eae16cc2798b650b6a145c2fb85f9067203dc0dd841b03ba271c3ef868d0dba10ac31881b9076e021402584a9059a138c05b4bf78bda00b238ac42708f21c525fac789043e1e1a5f9c3e1079d2fc623b84c509cd22d614588b497df13c425685b917db109c5f5cacd0c2d2fa63d687770f5e2af43cc4be78f5a048c3bb4be585160a443ba4b2d8f120b1c5964be381ca0c125f0c4a1093202f404e4bdf803613025eec5b90f592f6e020809c91ff159c19f847d11fd2f5e2788bd697b313c44914b3196621e525ebc55b0a712f5608b8145040a060a201c3dd0942126405e83e709810f7620183dd08412f4e17084a1093202f41f584c097a328844724bcf82b609fa5e6c0c305c92f2e14b82bf021605aa5e4c1f303112f1e072883c92630c0c49846b98f961df416985b905221ae25e2c1ff00592da64b98616863f180418f4abd8b722af25b3c55d16cd2c762ae8b68943b15b450e49ab8b0626aa4c5c55b163912f611b898a897712ec00e84bc96cf13c45b34b6b8ace2daa56bc29115ad2f0e2dc8950973b159c5ce4a1d946628725c8c3271721264e3048992962b0a4458a441988f6106208fc291023d276618e89d88d970c8436549bb882626ea5c9c56115b11fee27987fa937b142c4de4b558a1e2d523fbc5e10fed2aae18b8aaa955b08cc55649e98a0627a250dc1f714352d762048b928a47148c5ae4a01820a2802551c04115452f061d4840507592efe490879a9137226c0164b1980822c625dec2c10092096a5ddc4ad12812ee60028133127d2ede16988e38516238a5dac2390c152ece11982fb04fd2ec6002805a975f08ac49f894d000a2d5a5d6c2c915d92eae163873a97530b2430c4ba7821a05a25b4c4f116d12e961638b8917472bfc39d4ba1820a04fa4bbc85d0d7625da5cfc15704fd25de4bb8440973b0cfc2568b649737001c02d4b9989e214ea5cbc22b15492e562d984f31166145c160811704b12e4e194838097230d344c34b8f896a0cec2204b29840e2ca25c6c5c1041617e24eec28113ba0a125c5c3310a55225630b833111292e261638618970f017412f4b85879612625c1c5710fb52e06106831096ff0cac1c04b7d8be60c321c3c32b070d2dee04d82bc96f30b4c1224b658b722d9243dc5ad10f52dde308818896eb2bfc1854b73895a23da5b8c32706b91fee2b387fa96df026c24f4b6d928612b4397886511ed2dae20f833f0bee2ac428a4b69895a2d9e19f8b658a2a2d8e31f87550c2d2d86193835896bf0a3435c4b5d864e2c925adc9b5008d18de021860a845318dc1144b5987562b041d64a7d8fba29f25abc283160a0a025aac1af0b492d3e12e825901862d3a5a9c22d04b20b7616d82dd00412d46117850504ba0964296852f01860fb45a7c1d700412d3617e85e90c552d2e2ba885a950b21343778a8496930a640094b47890e2d1600983a68ff716ac3fd4b4389021132501c3ef018e008221ac43514052d060ae8550916f170c45b4b3f8a0614140054b3d845e2cee118800a967315442a7836f02ca002a565c05700b2027a36fcacb093519ce1dc86df0ce52b9e10b8ae6966f085c145826a966b03bc25784e89667030c02d4b318baa1e5a597c9f10f552cb63b987950f0e0e2c3c449d18f9a27443d54b2b873e229a594c20b0c99299618a8a64964f031c05e82ba957b0a3455e4b2587da0d62591c3df07992c860e78210963f02ec04e4b1d8b72212a500c1c703611fde28385568df3096c12f8299027d0786169862082e70d0419c87f4829313c458d81bf029205ca0dfc84b0df21fda0b9ca010fbe05cc0df8632829305240f0853a963704843fbc11b0fed21f643e88509633037c03b4b17885e131422f4b158586086435c4b1380e60a1a588c42f098a118a587c4ad118d2a7e2ba8a9e961b1264209859e9617179c26a862a961307cc1084b07804e01da582c1fd02d52c0e0ff816a96030834169895095ff219435e4afd8956186a57dc4290956110a57cc20d059f107c2fe411f859e047c1214a7594ea003a57bc1ad0b4d2bd60d682fd057d2bce169830880cf085c14582f100ce09b208cc11f02312bc62ba86148833132c20c4aef8b721882576ca690c312bae0b4855695d307dc0d94ae789e22332572c3fb062e0eda571c06708c528361768a0c815f0c3c057830887af0f541eb88c692f3081c4bc85f895c313144694adf830e062c0f8821095bb052c0b94adb915600a41c0473b841a1cea56cc36311c92b5e0918569041a2abc35f83088e07109c456870311a92b562b9837e95a7234c3a7870495a315fc30a4acf86820ce43fb4acd8caa1d32565c40b093d2b2607083048b8b171416a8620958f17242e38020958b0d941b387e095870fb40104ac186460e1a55fc2b903920afa55ec21705a61ae255dc2c7071503ee0f180fb03392ae609c852c956f0b4c1488123155d2a6e2778a9b0a292ad611c800a95672524558c6bb0e5d2abe38986a10a2e180c1214aad85f60ada555c3d30685))) (q (ReplayFast.packedGroup 6 0x330468186de997f0b7412f482f905e25dc1008981197e342c66088271a2a336a689cd0b0015336e53f86de997f0bf41004cb9902e002a4c0c8271982080440b8b85001520be66d82008dbf20bc2d182b3093d08064bb8cc10402147c66288271302331436f4a7d81d226064dd802c8dbf260401642018402209c6608cbf12ee34446898007005a1b7c2098cbb197229f2689c827198232fc4bb8d131a2b0d1c0054d1394fe127c04e801d003630265b08c0a94fb29f460483589a23126424d8a7f197632e2100c827198232fc4bb82011a1e29f41cf844f1976189c24d4cbf85c232fc687802d093226ec2098b711813007c6044d0f8402273c6044d0d902e33e424c4d0b805a102c5b748e184622382684c61b095a25d43e34c7b843231ea683caa308e534161308cbb093d340e1ef832506ad33be2378cef08d927463cf89d10ef9340602b805505be07640104cff845625341414cfd8b5a1ec2660c627198133ee3ca878b0f2e2db43c64cd980560c12660ccc10a3e209c305849b0932011467c4cc19982209c66c8c8899f30c940054cf78456097267accf500152f9e5f3878899eb00ec5ab4cf39976113a678c03b001533be0388ced86ee002a675c057001533a61ca8cd699cf01c40054cd786460dfa660c62719ae32240708cbb09320f7c1928cc099cb05040ec4aeb8aea2baa671c49f19c3026c0054cdf8562182a66ec14b0ff9336e1708827093e336604d82b100160c9c3054cd785c2189c24c4cbb807a32ea66ac515151218fc6528cd38eaa2e22668c04100ed333e4cc8618932f007400f82e290530e54191835a904f265c41389771051331e1698792997b183c4ce4997904e265c4bb802d03f2080466385050b42183465e4ccd96021dda665c7990f4a1dd4163820d0baa16b44a84cc988d20dfa65ec005197a3222663ccc70a1e3312663c027132e00240028c89013a32ec00e8cc199720d624cbc827105633042bc8996998b08040fc85a0932f00241ae82e1003a265a661c21f0ec133060048357003a0f7c4cbc997197f03a4070849c932f00144cb4cbd889e32ee05c809c993b141411a860a904f32744138029000a1b7c04e80b9196932e61cf844e996f08644444cb58c1a113a659cb9319631c644a14caf8f2a1e3c3cb8b930f1532b62ab8ca1821a182a64ec009194214142948c9d077629aa655c7830f5e27c43ca4ca989ee14ea653c7c709ee1f12652c7ab084e1ea2651c39f072a11b264ecca10a52141441380290012001464e809d003a29aa650c82700520024002835d05c2007404e8c9c993f12b43e14c9d89aa127264dcbb50a3314644d5879702461e1261ec299187932663e587d317261ee264bc29904b13256285860a9923324422f4c93936e1dc2648c76f191f0d8c3b2416d82da04525dac92d0faa13dc3e94ac38a0a2ed2413c239104e135411c80050dbe0acc15480930932182c1dd810916c215fc5614c8d8f361e944a187a29917266443287e685eb039406f82be85e70bcc17a87de97a313dc5e84c898dbe24a424f4c878bc218aa642cb3d0c15320e304825c825b04b441f4a7581de29d2640c4ff0ae215424f1c08113c531fe0fe8168874f0b841d34c7d926a244a61cc4ff187131b627f856f112d31a626d84d918fa059c6368609046a31a2636c167050e31b423589bc98fb08dc016816717fd31ee1648ba918f32a4415046f788fe1bda63bc451131a016a3f5c57706de1faa63ac577185d06ee0168377037531ce181806d050d30be2f58c2e98e30dec0054c6f80e62fda636cb1317fe2fdc5508c6998d2002a589c303162531ae169830a970713fc5c14c6986f6155a633c071154120be20980e9105d3196038847298c7136c039854d08e531861e58c0a98bf0b1c2d68c5d841a2542255c22b052612aa62dc16703d211ca50cc4a3143131660168301178a18aa62bc189030e07341084c558bce18aa629c5090015314649f805d003604fa627c167060209fa5fbc5eb17ed078e09d8b4f0a6106ee49a847282ab0bec31540f581ea078c0dd8154989b08bc0054c4b884e2332323c3d70c8d12ae0af8282891f12ac2474ac3805600a4010809f0792084c2e581d8900319ac5a180c3158519fe24d8499012620020aac1550cfe04a2624c6ad0cea13e447c4c47852e004a622c48108d9310e2bf8485052e18524fbc4a5067e27dc5f84c4186022fe261fc5c70ada27ac2a88c030216169a61ec12b04b11a7639e84f10d3927b62a889ed0aa506ae0d5802c9877155c2a8856f06fd30e62b7889a87630ec43264c3789e622cc2d98830986b069415b4c338566301a618c093004130be1b98554985b12e425b8020985710bc26288ac985318c4319821b023d2d9e2d98b66984f0fb41f78452984b04e455c852f07da2d3a611c0c705c530860eb81d504c1307e57f8b88983b12b44934a2f81da13345174b458ae62d125e3c2830aa62f1c2a84c1b8272097260cc8050bed305e05e8bda982b00ec03a4c1385fa0adc0fd862a8caf03a432b4c118c12154c4cf8c0f83fe05a2606c47b1159302e2d2859f03f606c2604c59f1812168a330c6610cd130262878c0783f206c2602c22b052a096a44bc353144e14ac297898d07de225a2b2c14b0aca14f2601c40906520f32600c5750aa12ffe038828697fb04b44df4bfb800e) (q (ReplayFast.packedGroup 6 0x2e944cc8c9b0faa1e0453e8792974b273c0d3816b0dfe183c13f4a578922359431581411a76165c083860a849315fc1cf86a306620e54227804914ae1eb43bb8be70f5e1e244c582d30522092252bca570fa61e0c6b3879494af156452b8b2d1ad613c42dc8d4094d718f428a4a5794d600fc52b4a6b8c16143c678860f16ad1a8e3518a7f06b2160400e83eb132e0a646b08bf504b51a8e2bf83310ab229ac35184a308962cbc68d87d30f061e8c2dc8ba49a37346c6b5c78119b72aec3d04b2f84560a5467b860b02121d0a535c5590f5a1ddc3d78bdd09e2145435d872f129217543d8860f134e336a351c39f072a113c34fc9a719d518a6414851f0c1615e42bd852901d20cc42ac8a6b05be1a7c2518629185a35746b286a30f4e1ebc3c487ab06c6107c23d82d3071e1b4c432861a8d47357416f86ff165a23c43ab87590e12190c597823d008a128426184d709aa00b40d186a2965f04440d381d9042607d431584c30d471a8c6b58b2f0ef935ae46987649acb12443158d3b0bd2166c10981d88d3f20a428f857b0c1603a4535857906621564306869e8d471d8c35182e90f451a8e1748cca8d3f08546ae844f00921a7c3d387770f5e1e243d58363083e11ec1698d648d3f0b1c01f8049042a1a8c3c1800b0f2a0a4411a82450f461a7c35e873a989b17a401646a3858e012410a86ff165a1a8c3be838b0f3d1a8e351877906c6107c23d8be518991a8e1c582910f3609141b1841f08f61a8a6b2c291189b1a8c1224a6b91fa3132414c3310ab229ac451835d06b60b84414839f0afe32fc6b58d651adb35b43e18d1b0f8935b66af87530dd225043e58d1b0f9935ae5868d65095a1f0c3e28d698ef61e342dc8b149acf0a443a54d65932e00746b0801f0c162fd412f81090df129ae28f85290af229ac4538d03003a3584305485f93e61e9c3d787a910be1eaa4f9c9f30f6a11f43df4d63895a1f126b0c49f147e243249dc14b1275357e30d82c712021e226aeccbf12b210441c04d5b858e0b4c3c44d598c36185c2d6893c961f1f3c58787c69aaf103c1c04b818082002a586c4ad0f51127607380df093906ae1e48b0c822b06ac2d08bc502290a8e5c0878283cb0a8c15081e5033d217e20f8363161e217c1c749d18f561e7c17489d0981b1f143df8c0d0f65355625687be9aa735240164d5185d21e7228dc51b1a9f17e46a6c20d0f01352e2878cf09a93167c0fd85a4939f17a44e74d479a6a002a0d1c5e9034616826a2c0970015350e643850712fe135c31187f70b4207dc0164d418a2a18f45d44d3f8c5634ec24c4d3d826a096269dc40d12510e561ca8c89089e135c65d4d3985920a8a69bccf108e134d628781ab0b41069e28781a70b4934ce0108d3180aa002a5fac4991a62127a497c92f17e934c60718cba9a5f059c1434cdf8f421e944e089a8902329fc1ac83eb09310e5624c8d11005224a2152cd190c36249c49e4201995e23bc68540e9872a08040748981064e0c944088cde84030e5410083eb054a147c294857b14d6245461642a5854a08041f58395151a0d641ce82fd05fe34964be802c854b0e54152851f1a45245617e82131a490a9610083eb072a128c198855906ba0d64616857f0ae6266415283af0c2e2ed43a987550e261ca428a87d5135e1f4a152c2fd04260a9468b89150c15345e1168d16854b0a943058511034a20ac0ec84d505521282696c1f903e607624b0c4a1017a1302074c327064a169466287dd0566128407489609a57145435d8d298e5e17e2408c2fd1021337e66f84a09a4f06a42d24d25854a182a4c0c0e91301348e404860a9a2f08e40a0497d89aa179c4be4cbf89a211b2595c22d197d29f62ea8b00854b0abc15281d88cb3002453e8cc08c53111459543958cb20e5428f8cc50a5208041f584a30c5233042b6857b14d630b430582150dfe2cec17382df042607640c68b2d1a421d8a314c4910c52167a59dc60b134e2cea660c0070796330267ec7b50f9e2db43e646598c4e1962413cd1719fa185a32cc201104e196268bc8f11a1723dc3cb4293852633da32cc2010cb212e41ca851f13022984305890d094233644944659872a14a428f820107d629aa08ac11500151256115825e872b0e5410084950922343c0748810892b08041ca8d131a160d1c225839d1a2e0fac54686590afe15cc3128494942323f40054495985a128c1738a110c1e125407280e10016011c3a28609042a16840c68b2d17d2348616488f115220a7a24ac305198a343c005807b0c1212540234d1f808e002a32cc3030602196468ec97d0059346e2788b649a170b8468588a29a3321ac3d64d17872a080468b80e90922133c687802c9a2f08041f58a8d1a2e0e7c2364d1787d60d7c222846c9a270fac53f83591a17001c6604cdb8e8a002a1cac627072920be4cc86170e9e1d4c35e87130a2a1eb43d08bab0f010e561008395104f001c1928cc0872b209c4c08201185a11141f58359072a11b4417857f0ae60c1410986ff0c161444467810f0226042403b81d910a60b7a3a7c9990e9d330636f84a0930300a40708929094120be1008827097200ac0138929094202742b988de904f080445182e1000e1b7c31384a08dbf02f4070809c8403209c6608201105e147c66286df069a25dc6898cb88dbf20bc2bc89810402) (ReplayFast.packedGroup 6 0x15e468189608403107c3d941c591ee1dc20d2cca90a7e0d8c3de41058342024c25180e90ab212e42258c2d0c56183c2e98105034a09240038325064e0d1c250860b0b0201f404e82150052009c2f787f9002a06340e481c5038e09840c08145073a133c3ca87af05a6080457744cf97321c6c4328d5e873b1e4c3d68d1904032a4469c41a58342024c1f58105151a3114074862b0ba6183c616844b09460cc42ac82e104020e741a3857f099e026c04c862919a2266455a860b0a22069415b82c105022ed431087530e261c7464d8c348c5302645a68d2484030cc453f8b61094235f4305891f05560ad4314820503b2045c10089990e9e185c3978753191a1a845db462993322ed469587b90f961f4c44787191171134e09a825c820b024c61681a101d20d3412481050136002c11c86a285c32cac11681c705c11246278888e820b12840828abf047633e21afc56d0ae60d7a107c1c90b49068626881a084071e9c3d487030f5d068626b84d501d2024c249849107d6128c198855903421304063820316e20d7c2bf8573005a35246948bb51332145431f87551ab234a44cc8bb50a2a18fc3aa82b9045a2e1c1698d0a8407024c0d084d709aa1244198851f0ada15e40168d4913e6128c3b887670c5221ea0d0c4d519d2135c074809309260fac25183310ab2134c0d085730aea350c5b08999005a182c2f68557147607dc101876d16c635644d48cdf0eb21e143d886431755080e4cc822d05760b044b3863f0eaa18820d0c4d3012630b422584d709aa03a4249849109460cc42ac81a10492001c0048327068e00b43058581139e083c1018299026a1c5c130420393322ed4261823d0e9e056c3828d590c461d4c3aa82030e261ca40c685151386234c3dc41a1957e182469383310ab200b40d082bb0e2f0b044cc8bb50eda29ac31044d38126124c074834d185a0924267c105100e2afa24ac7a70ef21eec49d879a872b07ec0fb855686bb07dc1ae4115956e1d4a082c239034a0afa049c105064a12640828325064e04540048007066215640498c8909ae13445fa89ad163e006c2678395068e15fc2b9813f09a612545da89991a52145438b86a71ada2c342568d1b0ef62c543c644d3976a266469484d304be085466a44d393322d545964395991226b400e835f0c1a0e52267c4d71912001c58f832509a20c9c00483310a520d241a686a3099e24242ac856d10be33ec164877112ea1d5439989b6899f08f43078d0482db133c269802c81270414192849f012628fc193811501d20cc42ac84d509a200b40b68b33186215fc2ba8b0f1af233ea587c9f319161c6c5da89990fce1d4c38986e90a2a32645874c3196660c9c19889990ab2182c116875f16ab1f9c3a9871312cf259c3b64b3386620d242b686a313e608541168cfb0ece1dc467e85ad084e1f9c6538acc82db0c9c191834d068e0d2c30580210556281c107862302d92826256879c92cf259c4d48796940f06842c0860b0556345c0ec81f503e2155a4b3c9a914121e12487c4270ed120b6256886a873f0ba43d6435d83e20762170c2dd056d06ae21388ac82db06844b381d8822b28fc0d58d52820b09240828115121e0d7440b849909363434618882d12520ab464a81d3005605b4408839f05c105b628f857b02d90d76124890f022a281c24f82ab01262dbc08286a31666260c1ae4b3396aa0e7e1cf8b33089d30d66ba8cdf11ae1e025aac98306b105b648f816c921f045412480e9121e343461882391869243e5038ce304720adc089860a822b09246bd890f102e126424d867f105a02640e983c90016143c08a490f81d209245aa8ce301d209245aa890f1b07201c3054d7b849203a44b18d7b1971360615a85a49af703a412489631af6338a6bec5a5056a182a6bdc497100e0ae25aacb55092e0d6a487c609092e243a4b1c23912c50d6e11c835a9aeb326c3e94c318932126c1ef8c309adf026415f48318b5a20c44ba4ca79aea329a4dfc9bf0bdd259e0bc8202914f0b4c4ba435b835e0afa082c24901d208b4082835b07d6112c61682dd12ce2caa1adc105049208b46bd835b073e11243098a7f04ba182c5b7810900150d6e12481051af603a4227835b14fe113c02b822d0c16002c116855916aa044c15b899905821db454d863f0eaa333a1adc05700b20d6a451cc9500150d6e116834f05ba008461a800a820b04144518579114d041612480e91ade2dbc19885591afa0d741ad801d0afe15cc0058b55020a0b045c3cbb5133234a428a863f0eaa3602082c22d056e04145c34d81916618846bfc4ad0f8d34a64cc87d30f021f5464f85d5041a1d3c694463d935618f44594d7d849235ee11686a29af308b43054d778f8a1f5c6bac4ad10f535ce47789749ae3175462e4d6f845a0f7c17082dd0a520adc4758b2b01361f640d28cf8893b127403b4d6791661dc26b2cbf5089d35060b3827e996b27c43ba4be991de23da52bcbf5191224a40148cba90531e943eb838b0f091a8e28f860a8c53109c67e4249849215b42b98a7f06b21a8c1ad4249905218a41248a56974b2fa43c44a5794fe0d64351c3eb17ea32d2124c57f01d220a431486a305be0cc412484a3185a295c5d287ad17ce1ebc5ee8789131618f40f04ba59abe1d4c38986a1174a346e3e987830e7a1e525d2c5591a36)))) (q (q (ReplayFast.packedGroup 6 0x369603d80469b471404484430d861a286650c857f1b4318346c34a198b02120c1cc846d12b6305c1b8836d0c16183c6cf850f143232f26cfccf10e85366e38c88d69b33306430b4cd9951a1dea4abc103175d0c362ac830d1332255c3d887ab0f5232943d68b0d0baa012c23b8617099a1d4c3ab86f30e12118c06784e892af0c3466c857f12ae1ee43e18d9596da1f524abccd90afe27cc14c830d13322ed42ac8cdb0b8a255c58e8d9917d9336618689990ab233643ea8d9b0f0133661868999176a156465387530eaa1d5c3ac87130d5a1c74384864319b2365c6ba81df058e170c2ea81bf0739336614a8d9f1b2a1df43e78cd91519367e3e3877b1b371754546430d8ab20c342bf8d9b0f521e9c3d68d9d867e217a6cdc76d13e60a642788cdb0b8a255c21385b917121d4c3898675120e366610f879a99b71ed43df8aef8b722c724abcd950b8b1ecc20f85b906c62e243a987550e261b5438e873313160e4443b88b9022e00344ab430d8ab20c343d587770f5232943d68bdd161a363c3cc820d051e1714389898b0236336a2e2c28f041a1afc3988753115e25244928aef0b8a177416b89c699b711dc278861716ca2fb43a987550eb20ce411186f30e3a077c3218631080222bc3ef430d861a1e046c78cda861b15642788d8f1b2e16e41638b8917861d4c3ab87590e261ab438486430b8606fc4e8877d051e1e7a0dfc4f10e26145419c84270cea087c11382250eea06fc318820d08ee2cd407780db0619365e3bd8abb0f39365625684771a261d4c38986e91316230408b804919ed364e2408d868d2f1a5c33b4d918206002a547ca8f0ef9361e6c3846e9b1f0a544d3822b165e182c5ab850d19e1363638b871a9b17001c03a4d89982e0a126c3c46d16ba305a6bec6ad0e3a223c24a4a219afa11422b2ca210ac9305e24c8c17094102260178427058e186c3a68219009e195427d86350c6219c432786690112170463c806882e7013c0b9472d8e461cb25f6c4ad17d931e610f82c717120ba463c4bc3840e17745e14d858f5e1ec42ea88cb0eed35f665d84a09af710341e74d758fae1e9449d878495b31ebc3d387b115b21eaa6b6c139052524160048503120933662ea87cc95bb00a466c43c58052001c1e2809d094124ce0e989328d231ebc3bb820d15b90776184830b03ba03343484d538f2613c43ca4a19932e0f3a414c93d105122262ea85ad16011ad610c88650d6a209c50c888892c3104420689609a8b00a401385ee834f12840d38d449a9f1c9443288270d83128c6b18d7f093216b46a7404180821b0425083e109352dee280860b0dfe2ad65c2835f15692b763bb8add0f31071e55a85c91416071c3fc4ab587962e1455a8b7a9a9f0ebc4d74d4389f213ec3188ac501b6117a4d7c4f7135d34ae1e481ca94632b1c5184d2991de2e62692c3c90ea1345e68c8d138b72185a688cd1115c9341643287250c3226bc49e4cfd87de126267ac2ff11b6002a674c3e109412d7e24d845301c232ea572c49b1976114a518c501198a16845008530816b1aec4328725016919fe1e4867e9357087c1648b5e8b67344c68841c1858e219435a8b89053e16a451840b5924e26ac45985b311f60f6416080b503820adc325818d0db61624572858a8a8f124c2a34cdf899a2cd2668c35f034104be229874304ba04bc6164bdf8f661ed43c5842717bd32a65c487ac994f0a945868c9f1afe16cc5c44c9b85fa173400549178136245c41748078036201a64cc24d134530ce6aa886b0f551c7e3138c330941077e38f87330bba2e640ef85f882e701340b94c8b97ea114a4ebc9d706d13186278884b02e614524aec1f712b9073e0e981cf030119fe0e5867e98bb2e54616495b92b62cf261ac86b0ec530c60fc82b897bf086432a4ba1919e08ec3054b9f846a2e7a5cac2db026a08b412c4b7b801214346304b718a1a0f2c0e54b5590d61eba351c86b0f4d1a3611d86a30d1a00b22e6c50f0472173246dc23b0d4519fe616867e87eb0fd429c47358a1a1cd2082c5590662236c0824b4d838e2e822e1c3410b861452599c6bb10ca2e5238bc72510ca249c38b8832965701c41b6800a83c7007c0f14b1f80ae114a587c9fb0bed00d610f8cb7116a035401a8822956b128405e8ac6951b0b1c62e4a7b845614c412e85030a0a33d2535c4f90a7110e60018438873311cc1cc846e940f270c6168a7a900f016440349cf8592086414f49c58a4e04124e1cc2d093525c61e78b6e92cf25c44804961865e002a475c4ad0f65146e28d87ec905f08ec5bd4807985a114a0d0c22d0136068440b474f826e30b238bc4a3075e1262351c09b102e2afc15c84a1185a031c1f084c08c53319459f4547957e30b228dc3c50015133e1e2802c86bf007c5ef41a189420f8416e80e991d60af40fc81b28127024c1f581050ada15cc1ac8009000e06841af8c2d097215d45b08a7f094603a419885590942182c03e8215099e2f6c04e8027190e18ac0da860f0ba6151c14282131332356441787530eaa1d3438987330c8a337c28d811703b20b044e284f31a9d133e082809307d60d7c2b6857316c229fc0d084a106b200246168a8d0aea247c5038aeb0bd60926016809909410416082824903422f4a1aec35d02d50e763be87cd0f9e1e7c0a58ca8849304140d0809307d6) (q (ReplayFast.packedGroup 6 0x1dd433a8443171e1c9c45a4035801a15e42bd8da10ab236b45bd800d866a00344238481024e032c651803481970cd46c9800c806b114401d8c76801b1db4093800d0afe0cd424284f10b7200d44978ba5165a2e2416387530e260414228804917ca2bb201ac127066a00342bf85b90ab200d43bb878900732adc3a987e8806b098c2dc84f10afe12141c4843b0ab22e2435c87530eaa1c4c38e873303be262c0828515089a114425180350432237408e8675086210cc31c80030d061b240a983430a7a0f5422d845914c500d63b988cb0ba62cc4315830305da24c2006c3350b0205c40938559001a1eb43dc87930f960d8c10c847b083e00e43d0839f051600d4065888f0c020b64306819e85b31d4c3a68c4909962a120cfc7ad1a322ea425185a90126113201ac28b073e1eb410c85d30bb618ac01a84a31a322444531875308ba312201cc7b9083e1f2c1b187930b0205c42ac82970072067c065888f0a7e13bc5da81450c1617a411a823700162e141e586591b11032e20f847b0f5a156438d87210e3a219436c87090e62346416c8a83071e0e442fe8a73094618cc53a82071a22106406587de833f1eb43c982190ab218ac1738035094634646cc8d210ea616a44cc818d0e3a1684277888e8073174c2ea862b0faa0c041818035096e330421283831a39003619a85810876049c2ac848909e216e40cf892f001a1eac3c7879f059218643a987130cea31e44c58515063200e408e8438801b00343b1403592ee3442006c92f0b7213c42ac8b890ea61d543a686ad0e3a19d40ef8645086210cc00684910a7214ec3cd878b06ce0ba401a400d8ea61c4c4c585590e9a19142e985d50c56183c173800d139e047409289e4833f16e427883350b02049c2ac819f0f561ed45c4841f0ea61d543898733020a250c2fb87cf0ba618ac30683010606114401682ed9976219a0cfc29704c616e42ac819f0f4e107c17688ed09210bb62e985d50c561ec43068301060600b42d983c91441067e2dc84f102e22e243a987550e9a1c4c38e81df0c8a262c0068219023a049433a8431086618d4318868f0d02054c29e853b0ffa0ffc0cf865b05da273a006c7530e26262c08b87550e661c7436a85b909e21e2c23d841f11720d8c1c882050a7a00344aa4335824e0f1419a8da10afe0e640318521165a24bc5d285b917121d4c38986ad11ba22d43ba4335824e0f1419a857f0a4215fc5d285b9154a1ea43c6877b13561e7219ac76d078a049c2ac83350f5236743d3433589e2171416385b9125e1e343ce87b30fd20a2c63c875319aa2abc5d6803101520cd419e87f4878b049c24483c51b420e64241807100e611b41b8836d005a002c307830114710f161e2857f0c8e1f0c3d687810f261f2c64f8d19058e086423b842705221d4c3ac86750d4a1bcc321804d13e228341758d428c8f15fc2ac86470b722a9458687770f122adc3a981e0954b16e4278857f0ab22e243a987550eae1c4c384898b0a2a170c19c86b903be29ea35cc78f04321ae253dc71d09e21bcc2138675044e086411284770ee618c42008b1b19be1f7a50cc123052221f2323cd690f510f162ac8581052e27cc1e287c30f5a1ee43c987cb193e3464213836304321c0c3a984cd0dd21b5437986751182191c232872789f202221e2c9f319b60f142dc85c5163a1e9a2e2c5b909e22e243a9874d0e26241c5ef43c58b8a1ea2189c33f15110c3624d849916ba341a0f1c3ef0ba1073e1ae8d0f050d049e1868127138a073c307830d185a049c4e2813b141615e46c9849d100e15ec0f185590626015c0058503078a14c41c285a913d20ebc6d584f7135e175439389a58e3a35f41ce43bf877e002a24ec50513490c4e09d8c83184214c2093c30d093a15fc14c8a7b024e073e306844c824f0c340f1849d0afe0a6453d8aa51332134c4038a1902e208fc2ac84a3185a06dc00a899d00160c4c1e28385039e182410a832f075e1db45da861717d634143a9874d0e361cbc389864515b2323442582c705d231e414f803901ee049a0e7c99d0c1634f419681cf094205bc013809c933b08bc4ce860b021e073a552c9a7053228642bf880709a621040054a7b94fe20440498499069617442258c2089a72c7c118805709a630b2420c735078a0e1224ec1e3061a10ec2ac84890b020e242428a19093a172c0498807089a114400984a3096e015c42082c114f632f40054a7b878a10841d283870652182c25086df121a23866a2862a908326645da861d0ea61d54356871d0e661ca46c28d750a422d9447289af0baa16ec18b83f7155621041db449d934e1274049834f068e17440eb81d511c2002a24ec9a7090a113422884a300ae002c66087350c560d842e9849d0a4335ac3d6449d97ae23bc68941e3861a0a541158aa5138a15ec403851d03c630b40108b43163e0b8c12c813316ae002c1df849c8a3b148428e8a7a954b08ac1868a190c1636bc2e588cf0126201c6d88511021e214c5538aa49b6308ac30583c5065a24c460b886c9b5f08ac14a89a71b1e268c2bf881100162c7c02b8c2d026a33da186c30d0af236bc6d0857b0af215646d64cb38f8e32cc3d94daf861a140455a8b3a9b2f365c3d44dad8ee217542d68dad0f4e2a343bc4dad96da32ce65987be9b5720a43d84da98b5a1dc26d3c22f1771) (ReplayFast.packedGroup 6 0x11f4381469188ee1a42093c237024d241e2ad8bc28a3b13fc28e41df8ab6077a074c22d01d124162f68c6891b3142c65642e1803e0b8245fc44b14ad22d60048c10911312945f8485f84322eb223cc217116906ae23c81aa909f17a464d4821843234e2400ccc117091fd61178c3c8f33075c400475b8a1622fa39bc50517f91c9e23d8c2a8e43059c0f446d9881e3322360c32516451aa60eb8a02829b18cc32587df029a18ba351c219095a2b34478469b8836139a348c04f095e1a92344cb9f02ae0c0462b4683899a1a0607684e8829b17740a6853a8c8f2b346af44958fa61f143eb80a50f7511664d78770816f11bc05b8472837f120c2378b2b08d902962d58b6a8083116405281bf001a01045a4861108de11b42018d87182e284c4ad8371111a24a2020c459014a01043088d868083116414480a5037e0034241846f08da018c1b8836d182e0104280860b042a09d4021800b020e0434297852d072e16a42e4858f0c560b9c5848185165a12546b18b5515fe32aa24ac4950f321ddc169814b041a054a24acb890ea61d64356864304da32d2020c04112520f3c59f84948b6715842b1877888b316cc22c81be8b6702940df896d0b66191c6a786598e5e324a323cb7b037d16ce05281bf12da0c3425185b30c83357c31cc7550c0b1ccc64945b3801a140455a860b107e041c11e8045008621a41c08856892b0f8c295446582662d4222ec52f06922cf222dc3eb0a550f163b080d985161d7a052c76f08b6003405280d9052a121c30a40d9801a06fc22d876713e60f1458687ab0f121e9c1b1841f0ac22db442f87b106620cec280852b0b5207843a987550eae1b543998709072222e422e84ec811306ac23280d901111176492845c878b06fc2d980a58ece116c0df800d014a0f143d3879916da107c2b087b110be1404198852f0a56045c09c85a90eee0a3c49286910d121cda22ec20b14e90f16052876708b606fc006848710b612b424a850108b61d9c052800d090e216c25681bf0c2a27cc22e8331078912566ac875310521ab45b68494814b116c0df800d125e02945868ca50f121e9c3cc82d30c0a14042b0885f066214bc29581170b521d6c47146058f62240427b8acc814b02943b345fd8a56340c2e2cd491402169222ec99b10d617143a9445b8ec606fc006845d08b616ce3b38b7b058e34243aa87290d821d7c10c877109ee0bba22dc29504562ee419a8da308b511760df800d0ece117438584030b662d2405245c58dd21ab446389d0814b1bec05245b387560eb456084110a7f2b74315445d837e1d9c23a8611014a116624e84590a022ad45084459893a003421e845b066a1824118890d003a006c05e85cf08b2126222dc49b09420d7c1f084c11846173c062825b0c1208c422cccf90a5510f60148d450c5603844c0849b09420d7c1f085cf079e140c29540a5814a10e6174876087ff041c29640a587fe24bc16382a100fa02921ffc69b0eb212b46af40a5925e0b1c244849b0942128c1f084c11abe02943a9874d0eb21ba43228643053e0a843af8769085a109c33a876109ee13ec14586dd03b90f16305824b0a5d0e7e24d84a107c20f3c098890485db0d8420b83a284831f0c3c6874b0ef506fe12082ed052a0a643b7852109e20904176829505320f145a48289001a06fc5e9840314260e7a0dfc3c5095a1d8c27883c51a260b1c3a987550eae1d642dc855b0e261ab4384864303be170c0df89d0878b365c3e242ed8eda1dbc2788767001a0bb446c839f973a1d92176c767095a344c3a986e90482003430a847505da08543028319066a110c024825d03a6308c24d42ed8ece12b4689875309e20bb2120c241001a2f4c201876d0ede0f143b38289073e120c1d68c470ebe12b43b1892f09e20b1c47887530b72156c33a8aed087a2d921e2c76d0ece13c425683c50f121e3c49585b90ab60b1c3a9875717da2f0c5b287130e1224bc1a0833913160a5c53d43c5895a1d8c10c82ee84831dbc120800d11b21d9c1cfc76d095a0e7c3a98aef0d450e7e38989070ec909063b7824109e21db2120c767095a357c3a986e90e260e7c30283c50f561eb43c484771316090422143c584321d7a1cfc4ad05dd0e665ce860112410d0e0318910866b017412d825d132e24ca02ec03d0172017218cc2150c0a208412d42ef9abe1d4c176c90f0ce90b6630983a48593237c09842038f2625243b94131800e35ec250412780e22d5a065c641088100d63bc8b150f1500363b78127019600344e280350af236842bd855902620a346d582030b5a1754666428d8f1632bc6588796826300340658127138a00d4280860b0c1a11342288c2d007e282c098823c819700344e280350af215ec0938559038e032c101877711121ec2101c5591b42032c16482030ef21df43c28d731725080e16482190c1a113422884a30092357c3a986a105220912065cb310195071e28081c714c1067e4af8cd881971e243b98c5f0f2d00d600685791b4200d4093892f13e615ec2ac8b2d0196365c3d587770f321e9c42f8b0d04060a340a5833b0666083416986a5009a013c0a982e705de036c31586311852174c427896482a71aa459b40cb9b4227cc2448d97095a23c43a987570d5a1c2424a88d5083e13b406980cb12761d82065c8f10ea61ab43748a8f0efa))) (q (ReplayFast.packedGroup 6 0x68400b822d023e0f6e00b8023034203a44cc82c10eda12b4116876f05320f6c2bf83e9081717543b843e98ab618843a987550e261c74399898b17322f542fc43db8ab61c5423b87bd16661754382868300950b3e111863484af1f4c6ca87b884a720144a441ef84ae0af208fcc9704b604d408f41838136245c0c184a083a7109c40641a1802e03a4427413f969a04fc0e9882e83070f0c16e414f89ae33d2074c017004620e416783db0a06141407481830af227cc1298b3f029e320c02484ad1182181437540db8baa036a0c1c5050a06005c0118b3f030606840a7c14f003e0d7c5b7881708160f3a0d0c5050a06005c116825916a6185416d848703420d444d8853307d22d1a0c1c09b045a325c14c82db0342135426b8627005a0afc0f781f7030503a61ed8505059e005c0118839167e04ec00b822d0136068407484d704ae36921edc0171af2008a19bc01d0036173a167c017004620e4116829505f62ecc43682cf0a06141459f8cf101360b8457482be859f247c00b425399661f120a7c22d0342026c4da80e904a6011a08fc05d01d1036e2b189330e32232a06bc22d1119008e011876880cf158416740238ede008c08f8767002e174c28985d501ae019c3cb85011086204c421862b05fe1c7c01640678bb6177425684770ba60b4c10b828b0d22036c37486ad0de611dc0338bbb042e0b4c256828b0d4a0134348865b0d8e0f6c261862b05ce2cdc0a783370b821b7457f81e087b712b423b870314ca0d141ed8a7a81b70b4c2ee86bf0e0e1d4c0f085f30be217042df830909ce18cc06d40d78baa005c2e980d70f2e1e1c28089de81af12b423b84270c9a1ba4216864d0de6176c2ee85d301ae118c26181550ec1035e169865d01da1a0c06b87050e1a21943218b7d03c119362ed85dd0e0e1d4c34181e10be217042df84ed01de19324efc23305f6290c4ef4a499012223241cc5010c0620ac2f3871f9a560f2441c871f0b4d180e4218b0b14ed14ee55f81b2823f1d7c3b3811f0ea60c6e16984ad0c35051e1b28a6a823f1d7c0118767002e1ba423b8bbb0662047c2ac85630eba1bcc21381470ec208cc17d8297123e0a040318b3f141e130c46d414785a61a8410b88e3022e14bc2778674823f11dc37484ad085a109c5dd84af05a6144c29d8a750e3a0c6c350875d028e18bc1b5864b111e180c08f431b86ca0c6c29c453b866211dc374842d002e109c2bd871d0a761d8414b8bb3123e0514524453b8e3a1bcc35686a100ce238c08b852f09de14e429d840106ca208a259c9f30f66080445c8b2901da133427544b1896612c45944a7994f2078253dc41d0962139c47381e094ef295c0164a758b7e107425885f7100a0782539c233118528be55988dc941b175420f8b930ac223b2505c8cf1485081e10385f88047005c011878f0f1a1e4c42787950ab612b423b87971a162cc4517804a8047005c244876714161f2c64f842708ee0b4c42789990faa078443d87530046187a427ca1f109d008e3ea88a70eaa1d5c39987290e121a0c011484f9056295c0168843909e08ec04d8af480471bcc3e98bb5108619d401184cb04362832505c7670ede16e450587530fcd28e601384d7147233d2505c769095a1ba4389842708ee12bc2168a0a94af009c26b809911b60d6c0058a3987960922427c5e9035a213c2868a218796169a50fc4d516160f242f387ed09420d7c0f182b30b45283622f8a2d1589210e3ea89991286210c4d74a0b8b72156c630443386be078a218c71d0d5a085c0338675086210cc56286350a72176c32d49f184660a045e5828693bf17344e9c9a300151a360138099093612841f0898506be130415e80c50d1a274c1e780090365274e1e581af00152256256885d10ca22545dd48f38272119418cc18b030e07c40b742ef8b56175431f872903be287c17740178082005c18c87c50f9a130c26a84d7005a076c23b84ad16aa1d4c3ab86e90de61c244608a0f166a1a0c273802f0836274a18cc7630632010426187690ece06ae23b84fb09f213c416384ad0c361d4c3ab86e90de61c245dd88c10356283c273802f07ae0daa18cc76f0ec61d9c4f887690082135c26a84c314160a5421384ad08ee00b4180886d00c6118c378822790ba219437188f30631089623b84ad084e21ac3a987570dd21bcc33a8709177623045328227044a2cd44ef4a0b884e00b416384ad08ee076c30d86470ea61d5c11382250de61c2422f86831589280e14b89f78c4e00b40ad828504fe08dc03b49f18ed21d84213821f0caa1d3441645b58ab6366c4a442ef906616d41db401780820bbc3b7876709ae1354261876309121bec01681db0ed213ec27c84f1095a29dc53180ed01de005c4e349e58baa02924d5c79b07161de24afc5d50f8d25560038009047917ee1f4842085df1d8c10c823f0ece0bbc21386a28a6f10c41b288cc85df355417740898bfe14dc2fd401795061d4c37986e9002e109c221842d088218bc362834506c60222257c04f095e110a2dec5bd024a212a487c07318b1147e23b890e824f0014093451d8a3e1472482c301120912462ae84909267158c66e448f8852123a488c23718e51e6635487988abf08dc5ff41498abe0522346c09b0d19243e21389f6921b142c61f41a78ff2069a146c5350519054e14581528e07) (q (ReplayFast.packedGroup 6 0x1dc24dec009005a0dfc2f689bc92eb29ec00b81d30ae615d42b6855909aa00b4421800b0a1235e43b88767133225d46638a150c7e1d5460e497592ea1d4c389876d142b1fec50a877902461e2a566c5ab0ff6246e558892483a729ec26a84d10986005c48d8acd0476026c01689df0bda0bf442182c1092a06340fb8aa50aaa13bc27f83610ece266404d823b0df601ec023804914ae22cc3e78d7f03a522ce45987530eaa1ba4394858b075e2dbc25188c10ed1246e2858239005a20ac2f6891a959b29ec2688b0709aa005c01685ed001614242a88d7902ba2b32583ca7b09aa005c0168af58bda002c1b7899e94f7005c2608a7b143e2bbe00b856d09822a84260801715d22bbc01640a589e60292577c01700162f4c3f144c1802e2ba4002809b102e00b425083c907761302574c2fd17f129ee53d8ac495af24843b24acd890e2462562c01715422616005837914ea2fe401643798bd60de42a74971930626144b84ab58b562b5a29dc53b057d2ace0fa81f10aa12a960fb81fb0aa12a3e47a800a942b23ec50a48f5813623d440b4a85930a126a4c1c01d130513061af84c10366031c4174a7b8472325400b4a77881a10243ad48f599d223d253ac8e30e2220f42a84a7383fa155a52bc61f0f95206e03c881a9107126424d80991106238a522c37316891f8e1bc87e2943f08e464a4a15942a1ef2504c793042e1e8248dc55102c6042c6b7802c922f1e743cd87a50f4213cc5b548e38aa62f142a7483586fe20d400548838652002a434c40d0812153a401c5510822154a38cc7310ea6232c47b87848e2b26645da86211236055a17bc29705ed1a5620483a28d1b13dc2c445f18ac6232a29cc33707b5125611d8882887b2c840c543b78c7a1dc2186c1d502850106119891f01d2140c04d8b6f079e2afc02042f984a6200c29542ef8226043c15f82a996320a1a12bcb190501094e29781d50a55042610b828b034102de4718760808300741724017802e134402080b7090632fc237837106da100c0f7802d05fa256446d8bc500162b0c5e9810900e906263ba8a0904a618820abc9990be10426241871f1766004c3078a12816f005c2688041087a055c0f782ef143e2e840c4822d0c1601d44ab8857016e002c20884a102122564154805d04bd062600b84d10082055c0f782ef061a0d7c0158211087a287c5d082f903120edc12b84a319f61dbc48b8abd0ef50be600b84d102ae183421f41898056134421f801500ea215c05b81bb08221284005895905621844305810f03110bbe00b84d1008207bc0ab830d087a00b417e884312b226645da82570ba607ec24a8b270ab613041f082f906c214e438d871d0e621c5c58741ef8052207417f8a571a89055e00b84d1008210f41198155123e174c0ab81ef05de1a3450f840d1332095c67d8499130a1a541698aad031a30da346c4d102aa2f145bf8bb30c2232fa177c0290d19055e00b84d1008200540aa85d305f6236c21e829702ae0bbc5cf82f700e600b44cc84950a3633bc251835f0c1a08440c5811704ae156c5b1884a84af095c3e1443d802e13440208ac30e2a0c341af843d14e61c6443480b48e33005c2688041061a0d7c5398a2f0366291459f8719130a20ba434c88d16160ac44344a7389a20bf442188db145e2cfc522443d802e13440208715158615ec21f8015087a29cc015816f0c22315a539c02d05fa25645e281f516ed10f65618029147210f238acac309a20bec48f88db0e2929ae2818908948b2b0c305822d027a14b44e2880a945f0fbc2e749e589062b424efcc310579255e196832b05f11c662828719167d07be116860b052a049c5d781090016140c5978b4d00ba07ba17ccd070941060e0c1800a82db08e4522415782da0a5c1198a7308e602dc140815709420be4388809b19d905b614b82f702d9245e3b2877116ce1db2458c76508fa1d9a427c4ad0ecd0f961d583a907ca1082406c57b053223ca302c6050f191fd6429871110d91c7e14b8ad08b6716cc3c1856b0f751c6600b8cd106191c56281800a8dd706cc15d46c788da11bc1b8836d15461a962508bf3093510fe236846f16ba10fa24acbb509290ede1db879c8d2b1f5c3cb8a2f0f090bde11982f7179d1a463c185ab12911936145828f0ee50ede5da864d0f4903ee2fc85f704160fcc1db86e10d2a03ec0dc80ff04e119363d087a313ca1e6a302c28b116117ce09b852c887f2a8c250440183ea06221edc1d705c90bbe119891f052e268c287800b097a026c03882f910d21c4414141a194d2186a08fc2170ec103a659f891e816b28e40164017802e1da2011c139192d005e07481a1176a005c011822d0912266408f82ef0f8a1f0c3e3877b0ab617542da89490f3a1cbc17d80b485df0f6c213811f034203a44cc8bb509121bec20082ef0fa61e8c6bb82d505ae0d0419c864b17da088c110862e85df10fc213855b095a1dc42ea88f710f636643aa87570672106c17787090d0510fe3d087810faa24cc2568be888031dbc4cc85f10c3e2ed42ad8b87087e0ce42ad84270c421d4c3aa87570de61c7438484010ee21a0c17745f18fa61e043ea85631ae10f6e08f801700460a545d989570046005c17d886d052a2ecc08f80e9045a1d0c0b5803b160d047e0118767023e0f6c3fa43e985f62e7a08fc0230532) (ReplayFast.packedGroup 6 0x7cc3b743f1883e1c14397841909d613b445c84cd096107ce4cc81f3051a0ede3b282d30ac2107c3b885d5129d07ce0c181310eca0a64116899903e628343b841f38ac21f3c4a1872f16661f2a0c1c5b30306068c3b7875d0ebe2af43b641a38f361e1c3d08775083e16e455b87311249060e098822d0c16068c421816d1346053c01684d50305068e0988ba10ede26643b885d514f62664277862708461dc42ea83b714ae06344a1872d0d1904c60d1800d091204c424088471b262a8c60b86c70936270c25181b703e60e7e280889683e7160c2408615051207cc5a98b410ea61d343ac8b2311ba1c4c322864300921144198839f0f5e2f745ec87ac873f1d7c0ee839f05d216e43d041dd85a631ac4e78cb701de03dc01881dc83e70f7430a80130536284c4ad83310c1613bc0f987830fa60f0e2b48b6483e714842ad8b64826307cc1e1848503460034527835316a2225c25b845100522b742808b3f197604c431543c383e62cc45a3439f85d21e8c3d084f112450b260fa801f1a8a0b245f08d3b18ed07d64e18c2d14a507ce00a81a3001a0f0c200849703e618ac0fa8d450a02182c1ff84a11386163c2f941f58346003400a83c3092e07cc315840103ea2c2c62641f5802a0a340fa840d0932128c31c890083eb00341f88bc50bde0e7c30881f5197606143a7844e83e72b740f980e1138604dc32085010b9214b2320c0e113021a94281825283e72b741828711038207cc3088185026e270c6168cf2892f10040d1800d165a190414d85010c2a182c24b85e90bce00b41ff849b1386111412943ff8a02023404b8ac707fe08f224bc5010c560b9c52585a90b92270c03e8c7b0ec5100600a880d093a1904280840116160e1458a44018a0223f424e8add070a1ce400543c3802a068c0068b3113560f0c31585d3092e10040138d45103e204447c87ab0f5e1e9c3d68561163923e649782c717121d4c350875f078a2bb44288049022e11443088c570632043c650481f800e002411e89a28803068c00a84970c5600342188289080218ac40f8ac5005a128c2f48d3f15c9207e5e2801511ba045c0c281f50059125e315800d053210c40138d4518ae269c0b744318c5600341f884019616103425088df17c10fc60168bc508010f0e598800d078624bc1f880e10936128c56287530eaa1a843af876f05a60f14121876d0ec21da408e84f10ab6077c21843f195ba0c1438881c103e60a240c2811711ba2bba1e1c00d0532070401380e118ae270c4ce816e83832b7418287111791068e3b184d10986135426b862307e22c1c2808747149e182c10a899501e207042d48d350b3e0f0c24b84d709aa00b4508800b03460b7c01f881e83830b1c00a85010ede1d843b4876508720e2c23d8561083e0d8c3ae880d01b207044a786ab0da61bc42ed88f914ca0e3a583cb31160e2d1e3b18485058e1dbc3b0876d071613c43ae8b5301b2248a583cb070ec60b1c5c4876f0ec21da43b2802d0eda1d7c3a980d90ac2076c2788aaf023a10c2583c9a7070a1d8c3b087690eca2e2463c875700fa1c2458384a311a52c1e5838a7f093d26ae3b785b30a4216e43b18b89058e1d544d58733083e26ca1f8c4d509a22d1c5aa857b07e22d462428a4f06a6225c25b838708420e8a1f8c4d109aa2d446d483f0968f134426a8b5113322d1c1f884850afe18541448999176a1dbc3b1892397121d4c59187130092114419889230ed92d465a88b5516a600544064b5580262d54320c6410ec52d562428579149e2d6425b842096a326645a38b5116a712144374b518ec618e45c44b4793322ed46d5876f0a4217542ad8ccb0b6a1d725a0cd190b722b1246ec92f0ea61a8446e875e95e72bcc3af4b318b721db2595cac5164724bc3a986a116f21d7a58ec4f10fe12c5639c8a10961329fc29185a2960f1cd458f800a95df2e243b14ac5971207843c4452394fe148c2d34a8585322e5253dc5b3176a29ec3f88a5694f70e743e58d8d0f9d295e3cd87b90b6a1de250acd1b0f5d20a629180928c83190441489718baa1dba309c34d13fe184c63b48dd85a6090a320c5b30ec625c441485ad09ee2a343c143f189a21d8c1468b890c821d542518733191a0a2c63c885f00fa01244d243b78b6618242778971167e151c15b82bf0b9623743b682c105ba125c1f88331076d26966448452851b0a343ca49758fe22c043bc49718ec60b1c3b788290b6626943988943135523b62e5809290cf1354433488f91da223a46ec5b3176a1db44cc88dd0f061e143bc8a0d0ef923764b8828d12ea23745588c8c92e325c43dd497591ae0a3438d86bb11b925c63eb8795083e2a2c55885f68bcb17945a045e38bc63492459c37f11c50d5e41f89ff027a007c1ab46eb82be0a5c5e3894a898321a419488e2892b31443a141d387962f8209fc017027e135c17f8c87143e026417f84d7004e14ec116849b150a0d7c375413f802e04fc11982fb092a074c003809b09820ae426a802d189e210c14a8970892b142c0b28bf71766183c2a841d3827e08cc00b81d315de1354016860f189d074e09f8017158a135401685ed0016059c2848550827f005c53d84d109aa074c2ba856d0ae627cc4de8975000e08ec04d802d027e277c17e884305821254307860b031a25c412e84ef00921d9c4cc8a571166))))) (q (q (q (ReplayFast.packedGroup 6 0x55e11a8c94826306d4672400f801e2f82087c8a1161e17dc2fc82031a9a2a2c53640fb82be315a074c00d0c2a2634228809d18ee08ac6d888a2813b08dc521803b0a8a0a0a020c2fb123e08cc2858281189e2c6429d40358efa234c3bc400f899e29dc005400d801e00342688481108e01c403980350dee06fc6218931121e00b464e8a4712b22e5c0fd8bb51332174c1648a4d18ee2ab42518331058203ec31087530eaa1c4c39985190ee2156c3484035801a13446228481001e364c17d891f06563572006c00f006a1214621810f008202746c7800d0c1e311c0748331020a1fbc58583c909460b9c26a84a100fa04c43ca87930ab6056a098c2d30c361d343228cb70ec5041656083e481d3003c0068c470c1e00d40878c430082363c5238141090a31dc07483a9000e26c2006c00f006a043c62180411b1e291c04e84850c2a00343138131068e024c0058a4309de164c6b284a3066215640ad80930b5207843a98713020a1db2098c45118ee08dc01d8280821f1214385857906a6311c5e08b508083003c01a8c43090a043c14a804106620d1c09888bf089e128c5da80fb104e2d943a9855b0d422852098c2fb123e08cc1778510821f172c01a84850c2a024c020c00f141600d4242813118ed00360068155123e2ecc0878b02806b00d400780410a02290c52381570c46265400541578a02182c007809d038e0d3437f4035801e0104523809d006a0a2414b8611052a16cc0a082df02ae135426b86230e8235942518c2d096e1d1c304850d16c2002c228802d009200ec0e785a90ebe045642f81e10f5a04543bb4157801e0a545238297028216cc3088289013a07d40748331102229fc00389a317222e1425081d3042a174c251807d02ae056e6a98b650f25055e0db858305a6186c3a9874d0e261a84322824317ce346c65b882105d6063407b8a97034e1a3c2d4867b16022f6409440e983ea003c04e82df08a231dc51b8a430942165c2c9859d0c5607641808212806b01040078a47013a03a430a847502ae130c26a86270c4605bc1c28d8f006a29fc2228b91093e002c58c823716ad00d616f81410e6a002c11b8b5704fe018c01d8453094630b41ae85a9158a1d4c3b186f30d42346c35c846706c600d43dc4157801e010404e80e90c2a291c0ad81571b1e281c00f801b084a21041c1897d001608dc5218b57182e01b42cb802d03430c043154157801e0274074861502b6291c0ab822b09a6274a0adc811088a2e120abc00f013a03a400a8689140e007c00d842510820e0c4be893108621bfc52c800a81d316040b7800c813b0bec3014041801e02740208c9d01d208ac14a89090a06002c02b8cf704b604ec292880705c503a6007809d193a01040ab80e90c1a18440b7815b1486263c4ff415b801e02740ab804101d218440b785b30c4e32743048b3f16ae09fc58c803b028a269425188270ea61d5438e87330ee21dbc2ea815a81d30a341698c9d01d20b4c4c486150b6627140d081a585221d720abc28d001e027464e8041002a00340ab8611034a281c09b82530c122d5c60b83af0ee216b40f741a5801e0274020815708ea0cc42228d3f09320b9c1d7828d03de16b43eb87b10f9e1ef44fd86b506c61584369838e826f281c09b818b03a214ca0abc00d051a0b4c64e861501d30a2414b85b301d2290c27781a1117e113c25188270eaa1ccc3b885ad0b6606943dd841f02ad069653e85d512ea1df20d0c44d08a2128c024882703421d4c10c871d15b103a64c78c768083003c17d823301d2026c46d887309aa151c0208c89163d056e0d289430f6902760078131051a056c14b816f013a055417d82331742351403b8280813b003c098828d02b60a5c0b78999013a0ebc0f7c76f0fce1d543948458813b126425084b911be1b7c470809c82df135426b89f682b70b4c4cc80fb1ace16cc3a98755156e1ccc3bc878312861e12098c00f04560a5430588cf0262043c005832d02de056c1938807102636c462e849882df05ac0ff8b0516ae26843154131852a08ac4298aa704fd003e098800f09a212040f7816f0d8e003c2688481087d05be421816d02dd0426169810881b70c8c408400f8262003c06d84850af20d4c44b8b5109aa2cfc04d84a107ba1a5206dc131001e20e406d876e82af16cc492878281b7003c06d828d1b520eda0a7ca6903c1036e0988ac3045a182c281814f167e01ec445400f801e04c405a80da81f7331c0ab40db9742121414e848901b61dbc4cc8c77066207cc3b6877117b21aec397863f0eaa1c3c3f98723109a156c2ea88a70c7a23943fe89af0bf216ec41b878f060e0d941b3882501f507ce3c387a10f4a0b4c2ad863c81b726641168b530c161dbc24281f307221f5406d878087232ed41c843ff8e26262a1c8c75d081616d20f9c7a10eea1e942ad85d503061cbc2f841838d76219454d84a3124d02d60b680b5108605be200802d0a1a13542f3867e816b00a451c400f826200540c1817103e6210c0b6816f07fe1dbc3b2876101b2210c2b0841f0ebe1da43b6847b06c613c42dc888f0bb617740078a7909461fbc05a400f8b7213c420f856101da03bc32d8649001e0e4436986d10daa1aec3f987310b7a22dc33e44019086053c005802d0136219a1ffc22d150a0a643058c2d18ae1834414844c83e7) (q (ReplayFast.packedGroup 6 0xdf450f80b5151d00d60068041006a141c2f080b500b6135426b8055005a335c1ca89eb0a46168202dc5e10a0e321c0d3880106fe1fdc2a788d903fa2baa02ac035016a003440785e10a0e135426b8747137a114c5fa803f147900d6020800d00aa00d427f856d0c16016c049834d0132069c3528cd7116601142a98027106a2e9a04cc4d509ae22ca049c2530a5e30b4125810708a600fc11e405b801a13fc305856d143e35e411d800b069a094c2958c2d08a60cdc02d4035813200d402a8041001a183c04980db1022001c00485090c1622d414c823c8127015401a809914fe003426a84d719ae024c0da4099806a29fc02a800d0c1e026457488110a120de4124409980aa00d4307800d143e29fc26a84d719ae024c5b78c5311c5024e25b8b610b96024c4714035813a114404c80550082003401a81a702b631dc51b80070d49056e12680570c1632546294035813a1134251809900aa010400684c309aa135c01a8575053231dc3118007005a0dfc074c15d0aa900d64cc88a10069026604c809d089a30b40db84510092128c4cc80550512010400680e9053231dc51b823b11b6128430582e7075e056c0b7818d0ace060a0c6c7a1029e1e4a0c1c41f1b321764277829d124e060c5b2891d0eaa1af419e87290b16063407b819d105e1a4c1608653034703bc185416f8f4a053c3cb415b8f36053c3c540e9853635e402b8aa0813b184402a409980aa0104308844d092630b42288099053231dc313823b0a8d026614d824d05b6277c4094055801a015404c84ff0ada297c1a6860b088a3224022800b021a200c66b855281330154006804114fe02742228449191228fc03e80990932135466b815b114226f4306899911c618243a181a318f21d8a04cc05514fe003404e8445143e34343f68cd7001a287c53f844516de204c2f6800b0c1a267a02ac00d00aa026427f856d04a614ac61684530b9e0f8c5fa409980aa003402080150132069c074857515e205bc013899918ae04542e985490c16071c2518453093628dc128818b040a1db40e985670ec9074e2fc89510e5e1c5c49e41c7854a1d543998765083e17dc2b3876c822b18ac07086a509420ca44cf40e9813201540748615089a11444cc84a300920a943aa8733001a228402081a7133604543af874503a6071c0f7c0270c56038435284a1001214241948aea83a726f40168be1001617b45fc8509065229ca074c09900aa03a424c8b5f075e18ac2e989990eda1dc44198729039f334c3b140e980aa003404c816f004e01040d384a3088e1834074412f91420a943aa87330e52232c58788330f0103a64cc88a1054a1d5439980e9025e18245d38551038f174c087c5f7119629b2074c7550e661d4c38985cb1332084c074810f0012142c2e9837f0a9d05be006804102de069e2f5853e82df00b42f68bf903fa18342aa8a75028314241bf4099801a135426b815b0986015402088a1013211344cc84a3006b0a943aa87570eb21ccc3848643006a083445c879b17561e9a04cc00d09aa135c0ad89bd0986015404c88070e8a26b4409800b001a076c23a860d0a12130424f84a3185a06dc15287570e1213a427380ed01de271a04cc00d09aa135c4de804102820264003802d06fe00342f680410c1a0b7c2e5855503ee07c40ec8c2d08a601244cc899b0ee22c8c5c488a70f11026611e800b0a12182a02ac00d143e015427f856d0c1635e4129823b13fe30b450386231902146c26b815d0059015604c816f001a135426b815b143e01546bc874518a5015602089b509ae13540d3823b013600b402389df05fa015455f82e4834f003450f814109ae130c02088130bda002c3068509098215445528ab3028a069c5208452834f172c4cc88a1094630b40ec82c10c421d4c3aa87570e261a1c39987090ee21db44d4899b006a24941068a8b02ea0e343c5416f889a189c2a3823b045a31da0adc57515e2188c016815d1802155428486d88133010400a815b034e00340b7800d143e010450381c70b96006c0a0809918a6245204ccae90c5617ac04c802c834f0034574857518ae05640e3800b034e14241bc84b91105071e003823b013633d403d8817088e011a0d3c00b0a12261417f80998132206a0adc00d15e2056c0b7cd790e8a2a820adc4510092113425188a1133201040d1899b0ebe053e10b82d3029d04de45087190e26043c397886503c2342a020c00d02ae010428385e11486247c00583cb039630b45c88c8a808300340ab8041052e0a5409b84ff1486184c00541378082003409b8a7f02b605bc26a8cd7034e12dc0dac6111ac9069e5b088130bda28ea0b7c0db1022142430582730c1e154a0adca7f001a055c48f850916c212dc6714137852a0a5c09b8611001a055c0a0844d08a231dc25b8a37046e00ec0ad84d509ae00b41808d2e82b7001c352802b036a084c2e58d00826f0a5417d82330c22113463b854711b501060068157002a010427f856d1216290c005834d13fe05bc09b4041801a010453f809d088a322424c8a3f0fda2c643068cd711c6189c104409d91da1852020c00d0082005404e815b09aa135c30686270c4600b40b38a2b1a81056e0068157188218342e580fb042603a440387451b62002a074c2df0262281a04ec00d0c2a1144074809d09aa135c4d087f518ed) (ReplayFast.packedGroup 6 0x11bc03e8cbb06c218343088a75002a182427f850b03821d0c65387530e9a1b5432281dd196e1d7a0b3c047004e003400b85ed027e2fe40fe818d0056059c0fd8ad50fed059e015800d002e17b40238bf903fa009c09f818d02ce266418086a500fa1d8c0ffcc790ec107763d487ad11fe1e9a0edc4cd15c5073e1ee83a683872ca431982c50611063600385090aae0ca45f0416789fe30ea04cc56d09fe238a023c81309a2003402388430bd2005c283816303fe059c04c89f3049a15cc55285a10b522e243ac864308ee1e7c5d5877c82cf003400b85070bd2210c26b84d509a2059c51d85510ada15cc307837f1486313c1e58b7103ba35240f18d60813307fc023800d002e058c28385e91086076c26b84d509a2130c04c818d18661e7c3be819d858e2e8a0c6c00d0986134426a84d703b6011c42185e9002e141c0ff8099058e003400b8163095a21ac3a987570eb21ba437987090c862eec46984e70662026c20b8b4506c2297204cc7ab161a06341b08a5d0de21bcc42e88650e0e1a6c04c418d93d6238c3d68bdd0ab215cc3d3833f059a234a0b1c5070aea179204ccb0d166a2eec34184e7036a271c04c8a8082a70ce42b48b1b11f5036e0d58224813312b459a8683004a0b5432540478132054c023809d8eba15a43b64047801a04fc04c815309a2135426b801701b6027411d87670ec626d42f68299033a08c44cc8335008e01243b482c70c3d036e3b8809d0ece1d8c2ac84c302c61bec2f680da82c71bec139409d813a22820a9c1530133003400b85ed09aa13442b684ff13d602642a8816702ba058c4ff8cd707260a6c52f41538ee2003426886fb001a005c26884d509ae04fc0ff81530476130c11e818d0ec61da43b6899b0bda076c3b085ab09e6109c174821f051a19443ae86bf0e62070c10688af015e09ea0c6c00d002e15cc2f6813f10de0a640ce815d01d20e6c0c38231022e26640c6876d0a2e18fc0e7423d847617b40ed809d0492092c3e587b5047a1df2152cab11171092e12587810f420a3c174821f051a1afc5d5428d884e1ab4379867504d629742778892849716ac125879b0eea1fec20f891a849716ac2798427043e092c30386750ca21de432187070e62070c106828f115e2cd413dc9c71249092612487a682a71bec0a9424d88ee1eaa0a9c5ed098609342b9876304e6036e06d8167060215442aa860906c2266462782870512018c146815304f50a363c787cb0e961df213dc42708c1054e37888651711036e49780db05d2054c3c787cb0efa0b0c55a415385d2109c13d84ef09e615443c98d4d028a0b0c0a940db8f421e1c06d877484f70ba432688cd0c0e0d8435888910aa909ce2618a030bda0574600892f09de03a41b08c4b0ed1093604e824d0f161ee43d3877911d62862126c999049209343fd8793083e327c531424d8c7e334a125c4270b560c4a124c7ad0eee08f620f8acc83ff00343b34099801a005c2f6813f09ae1354268856d09fe07fc4f5809919ae130429582530c160cdc5178d6084770a541158c4e813b15d404e41ff89fe15bc471836f190903a62bb80e883f7009c0158c870a0e29d20fac15f185d07660ec84a083e706cc55641618602058411a828683bb007400d87510ba20f2c6a3403f807e002a0ecc40906521a920e9cd4501c218aa0e3c5ad0eaa1ca44d741b789fe182a0c2c397030906d61ec83d509cd06762bb815d15ea142c2a8418d89de182a0c1c4f90a6d05ee143814510ed05be5418aff0db9003e268802b06fa069c632800e82b713fc43489290a560cdc17c41418c560504180815f005a10242aa4141860a069c04e40b5933221943928ccf127a20cc654409d8bda05742a881410aa9026e3cd873b0ef1024e28487e30059011645c878a808313fc1a68ac31b0500d62848378801b003401a804109a2244a020c035090a00342b98c6d0e7e0a242448041008a160c28385e1101e153c2a8836f04e60434005803f11fa113c2518c2d0e8e06dc64382e716622cac5a0874d0eb2237432286430ebe07743b140458082003401a873f0ae6027402285eb034e30bc13b862a808b027401a800d090a31b42b9899900821cfc144809b06620d1c45f86a5089e01f42518c2d0126025c022802d0c1631045fc84ef05ce02d45a982a50e9a19140ad82c719860a820adc7ad07861dda05ac5cb05be34b4413811711b9024e24285730e7e31b44cc809b117e113c61684a30b960a240498c950222055c083822f05be076410288270eb2190c57984390ec5027601a800d090a31b42b9899900821cfc26a84d70c46026c1a3809d0016142c64a810d0aa1027624285730e7e31b44cc809b117e113c24984a3066202745218c4309de02d206dc73d10b22a2a05ac75d07861db204ec5730e7e02743048b5a813b00b42a888fd02ba0a6a04dc289090a113422884a3096e012421083ad1692311c5954041806a121400685730e7e287c05a804115d2027401485eb06e630bc44d8155133e05a43048cb9001605ec04d807b0752112c023409d91ea024e68a844d096e002c210836f0745010605a800d143e00d4242857309aa135c313802d15ea08ec04d85471912113201ac00d006a13444238c4506fa0dec0208055101e321c021894504f601d202acc17079e1a9400e8bda808300342688c4506f6))) (q (ReplayFast.packedGroup 6 0xb24236406d8ab201b443a809c80db0e0c2ac806d04de077414b801501f509be27f809c82bf185462389ca80db0e0c2ac850904de13fc304802d12220c0c036815f0a960a044508611188e0f921c1c02b004e310448280d88507136426d837501d200b20fac301060607d4016423583f208d40af8b83107a0394141837f86f61bfa1afc00d06be16842cf8c07003e300a1afc00d0b8e17246018c070b4d0d7616086990eae2bf2078c41f094e3662051c0a301e2032219fc3ed08990cf6226844f07da1f6219ac41f0a3d0c2e18588d4865b12041ba857312260cae4e583e486272d3412c430b8dce2322183c5b912d10c164b787c285f317542f842ef84321a72173c2170d2d0b6e22883eb0cd50b361158c24859311ac07388e28077059401d42c58aea08ac2558c670dd50a7e60f89c8851b303c2a9423597060dec0af857109fe200c0fc855f001608d44a3873711490a1614b898884f70ecc2ef8586841f1aa4063850d07d60c94107802084e30d3422986a90a6100060008031091e2a641fc83b884d719ac2288355097d016e47e849d1af2002c1a6805b144509364f5837b146613fc2b68a1d020605dc1ab424b803612fa124c9a3142109060cc829e80af015c4e9403b8e8600ec24a4213801a033e0678766840310bc3b541ff858e18720f7cabf179a0ae20ecc44f08a20fac1ac80070646273403a80e708d9069e0a08c148343128c5a1416789022a7442341418052039c4438c448263114463b803b000e211c6ab8470825f048c2b485b9155d045607380d881df182419740d9801a1372068c0cf12e6110a067c429084e1f2205ac1110c12264c2d083e30b4d0296311862501d5024e236847109b2136c021800b005a17a44c9408d8bce17841c0405b8a022b1c298813b02662aa4605405581a2033c13640478bd2068201ac5711571005e39984171249003e27f8c84801b00340238167002e003c2f0805513d600d4124805a806b003400b83730069016e02a800d002e15b400785e10a0e15440b3805b174e203a02dc00d002e003c2f08055027e011c643880102ce0c14283856d0aa205141738159001625dc47e84a306be286c2d085a9125e1d8406c826b0d5621945624055808e003400b800f0bc2141c643813f02ce016c5648be300aa126c237808d0c1a154202ac00d027e059c0238017001e321c2f0805b1592141c02a85730aa2023424d409184821ea2046c35f0866286c2d0405b8a0e09241e4897f19fa178a02ac00d008e005c007813f00b5003e0068017001e15b427f8167012201545218b390bd6023202ac00d002e011c007809102ce0154046c08d012502663b8833110f5025e1638bab15fe1872049c4ff0ada226c41d80988123003c0238091006b003400b84ff0ada00d44018055107e290c6c8409182ce00b4046c00d002e003c2b6815b09fe011c24c84a106be28bc046845b00410156006813f034e005a007c00d002e011c0078055049a0244125800d002e011c00780550122174c3f2813f03de003400b8047001e015404889990fca174c48b8029027e0454052814105d2087c03e86a503b212844ab885708da0ebc031860d016a154c355814504e10156049862501de003c006813f002e011c5e9840300aa213c04b4055805204bc098805508561a92098c57306de14243758b44825f1bfc3f5836f1689025e023800d17a6024c077800f005204fc00b81310d4a01f404b8aa10c1608544cc876703fe04ba098c5d306de142419783af186a1d54394877110661db2097c7ab0f5a276c5f640ef812618940078029001a04fc00b8167008e2f4c077812f0946126c51f8131026f0ca41bf412f801a011c5e985d3001e00a409f801702ce080409886a5094214241d78487133204bc2a9888502be04da097c9990aea04ba098c5cb01be025c046886d128e2a8416f800b065e0efc01081310aea1f6a100c00f0ba600344cc8017008e15340ec8b9701be0a1414b813681df024c2e9800d027e011c07781ef89462c3424d807d02810636174828b04d105064cc8c79031904563e1820104261eca049c00f008e024631583030052003400b81ef0229003e006813f002e059c048800f0059024613d800d027e005c0b38047060a02442b9802d03ea2f4c2018a448123003409f816704f60c143128017008e2f4c04980ef094612640488a77126103be4cc800d027e05043e182010f6603bc109c5671b31050600689f30ed2109c56b876c8123172c006813f0936126465d802d00160eec048802102822cbc16f81308283003409f80170aea0502098c213026103be4f989990f7e1f1c3e187b31ab213cc2eb85670eaa1d5c4328b650e661c241f8833d01de12ca13dc00d002e059c02388990c55071e0e38b72801f00a400742738c0a1e72057c0af0fbd093607280e103b2215a125cc6f18c6215c4a3855f18e102963d887ad014a1e9a0e1c5dd038509264f08c86828318ac18181dd02821fb20e0c367038108f610585b10bf107f62fc85f707ae2ca20e1c151173102be05781c283f3057c64041dd82be31d20e0c4cb14b906364e0891682cf011c0068017027e2fe42f681f902ce063428381fb198a169c2b6860d08660f8c2e8846f0936006c5ed418d808e059c00680170fca009c2f6813f17f207f40c6830105ce00ac02a86a510ae) (q (ReplayFast.packedGroup 6 0x2faa0d0c6bb10ca145430b8331034100e63dc877900721e2a1bbc3eb16c10d7e5ba861a85e711ec06f42c5920a24d213ec75b19ce09f4284855681bf10bc253896708bd027e04f80df0009027e5c080df013d050e1628142846b0a5c11a42cd88fa0e620b2c2950456059416641578456055c305850919d50b3613f885301ca01da164c56b12490a7e1a985fb084221fc299801f07a909ee1668d6d08ca09d62818cea848f059c2284241890621bc009857306ea0f6210ec21d009a091a11cca91139d08de27e85888417087c31a86310cb60bcc12041d3801a1daa0e1c3c511b9024e0068092838313c41dd41bd8ac21fc20d8c4f10b69038e07181d2833f158c53e418d967a367a096c0090259053e27b827a81f711dc0e040d58432063205bc55b0b79028e2ad81c281431784468408f8fd61bfa005c08f001500f601e800a800f001c050409f800e027a03cc00700f10016002809e80eb001403a4077800a01da044c7c50f52257c0cf407180e2136c26c8711014501c60388089014712f459f890881130c0c38840719b4e08ac014802b00e20dc43148c6507ea24fc09c816a80e300ac0148da704560224038894d001604e41bb816b17ee27aa044c015005600a46d3822b08de316c5ab813904b2183421e4069894a1a02023c02b004e0364023405f8a0216a40068243008606ec2c1805f0ece0b244b9861712e6022406786fb04c61d5c38484e708361d4c37484410eae1c240da84430e9a1adc379876b0ed203ec2468b11145a29941dc80d500d219b4370408992e6022202fc1bb0086090c0068ac70b52140405b82850906247c25d876f05be182c11b805f01460c0c26d862b0ba61d943b5856101e102de00681bb12e6010c12185a90a0208e4044c75f078a15ec0b8876f03621d4c3aa87590dd21ccc32184030ec202dc10b814f022e2fac026852f0c5a0cc40de820b0882139404442398ece06ee0218243001a171c2808073037612040988285069a059c3058adb012507862538ae08377003402180730b521da43b2876b094e1314569408d8ac22a1a039c57b073d010e0068043048616a403985790ab225cc3b2841f0ebe07843aa8733136501ce0468073048624620d8c1e112d21e42093c7cd0ac61df2046c0730086090c2d4850108ea02342d981270c161dbc3b3860d03620a7c4048239115606ea11cc5010c1600344b98ac70b5208e440e82ff011627fc2e9859106620aec16086210ea61ba438e84410eba1d8430088d6836300342e38501005617a44c9835713fe25541928af6824f06c4046c043090615e423a8073001a25cc12185a90a021da414f8ac313fe0cc43b388c70dd21dac3a9896880e7090c28080730af232744ff834914a901ce046800d008612ec1218ac70a0209d4308891f024e0b7c0394275811a06c60218486820b201445c408d808602340068973048616a40098769020a1d7c0f087570e121dac5708764820b023464e82750af2090c2e4850113fe041401585e7137606c431585a706be0f741d542758af20234121850105f62b0c4ff810502be3152046c00d008612ec1218ac70a02247c3058a4705be08dc005808d13fe183c039c05f0146009c181807313b9023629383230c2a09d42384043811a010c12185010c16291c11b800b069a18344ff408d80862b1c280860b148e263411b898e808b15e41cf40438486010c14d872a8087003456385c70a0201143058481131a059c1a680430016024c0888c03011a169a022c243001a16a40228768840318dc03c4045872a08043b2847b19221bc437a88650e661f9c0228772886f266c35686f313a222b43b74243911a08ac2808243111a08b411585a9053f1d843ae899b041a0a7c3b144338f3e1f343d58abb0ef9026e04d87a684870a6409c83c8846329fc5c88b250b3d0736440824283731b14364868b004a18bc00c81b9099210dc254409d813a21c20a1c575052e27940ab8015153e22a40e68142845f08bc118443186f6267a152c56b041a16ac1528a8a857b0af44ef81b288570a443f482d3025e1d4a096c57b0259109e45883e388820f8c3b641a5834a1d7a212c7531abd108e458844106620f8c518876c8833239c57e40b785a624043a986a1016d104e3b2840996da1dc2096c50502590e364068299071908c6115823118e20a321d8c3b30761100e502876a880313cc3b843f98532096a04ec4830ae60dd43f2841301390116106878b0ad601121fac00b005a30e41a4896087e32194361861b091a0b0403e82ba87db13ec37180fd0a790f8e49c8766851b0a342a743cb845e0f2a057c2e90d5e1ab439986bf117222bc2d780ae821b043464a403589fe0a6409c8035031607441f143e586f632121f1c13915bd0f66195846c87af147448443d58a0a04f21e7c56b15f10f2e116823119f2302a1e4c57b11e6262429783a100290f0e2078952877f002428589ec873f12141cf43bb8ab6176c1fa85f6876f120c23743a7845a0af21d1c4090b4d0e5e22f8395898a1daa1c9c9f50e4d0e4630084290f6e2e743e8438f8e0e1c14374886515f62ef457e438d93ca0052185c7bb06161f4a1c1c68309ce021c1f9867285931dac262876880c301840f740d18de61ba406789f301a23032137c22b052a2d5c01380e502d62e5a0eec4a701f72a4c4b4409d88e2) (ReplayFast.packedGroup 6 0x240c4bd8c030b3e072c2d3890d180e05540b443d58176027a1e6c50100be14b21d0c3a118090f0e16082c7180a1d8c1d0c2fb10e60f544364035827215d442d8035113a0dbc1d08186877f2fec67843ad86321df21d5cc1903fd0e563b48319801a0e520f8cc03070210442cf406d8baa26bc34685bb00da17e20f6c1a90df1069e5a1866b02ce08c45c88d4a83332d0c0d3866a832712045a1898d097d061e096801501ff04e42bd8299030e062c0f88035164222f418c408d8e3a1bcc04640d9974e3252015c0ef1011009e015802701b103f607e80ff03d9020604080830332064c1d843a999220e9623d8764834f069c0b3439f8dfe339c5ab438786a60ea41d68405070e225a0a0c14102cd0e7626c86f68497007c12540c381862e6a1cdc5e113710aa617d82a910e50e66675844e872f107c3b243918e6622ea1bbc5690e910dce2b5875c82fb0d4c1f783e702fa28a20acc159077d0dbe09c8b4b05321bb4224827086d314042e285308627266430b42078bba081a03fc6cf0d9a02dc08e801900fe18c2168c3130b4102ae361886512e623dc30b861b091a122c2e085bf01560c741fb89f883470b440d142c985921f321acc2170eca1db43ae836309e215921abc71d09221db21a8c09f08e10b7e1c68299027209ec0388cfe859f08841674269860e1db20f4c97304d1058e422830d0b41037622f86f10de6219438388d30f6e0c1c3dc40c9977e1e82039c5750bc2141c1cf854f06c215440b18159019200343b4876b0ec2131425380dd0ebe037c08482f308ea1bec024876508a201cc1b78373069e0f3422a40dd8ed610bc25384c506c215d45a58475072e1bc437988650e0e0c1c469876d0eca0e6c01a40c98a0e17842a7800d0862296c49a81e9190e207456480dd128a182c59d84bb12e600fc21282df01921d9c374893708450d2625a89d4866f15f409c82590c12117213ac2750a5d0cae1a3844c860713fc2b6852c86030eac45a42ed8e1e1d3428b8619022e0b0464b427b8af609ea164c4f10f950a96006876b094e219447841e58d1e079213cc3471736114213bc41b098e139a0fac47f14e211444c6801319d600841b681f484a714ac12985ce80d31324034420f86d20fdc1fe848a824f113c228820f06b10026004850f024d071643281c4808715e402185010a5a14ac38083510692049a126c94108ee0cc427382ed14b9084e2e2852b0d820d441a4802b1402049a0dcc1b9060d082607388aa83eb0f9c1d241b987fe1d4a0bbc34d1491057e2408c4508e2039c1fa41278b42169420683cc820b049c1ce406d83722aaa00bc00f0ed2005c0bb840b054a023c3b0801700da0a6400687710ed61d7c2d684c5020901b6152840b02ee005c007800d0e7e084c04783890a6a1bec036408f83ea0a5c047894a802f005c3ae4105842e0e6200bc017001a266c36b820d0ec200343b8876b0bb2175c2d688f7085e13140ee875907320ed43218223044222bc3f0406d8ec21dc42d681050ed5005e006817708160a942e9801302be0bec1808303005a30e41b98c2f00da266413b873f194e073c3138755002e10520afc40b02ee174c1528013001e18ac1268209022a057c23a8485005625cc0078213022a101c0bb840b07862d1404c87668413182414382090a961844195424d8ba6153c1b78a6083f3121463641c38f6a1efc49087ca82ef003c081c1030ed104162628969073207743a9822304421bcc4ec845e820700343b587650206129c0e24103801a1d5c38481e10ed5026e2d68968801f102c15285d30862003c082843d0ec6218c006897309fe154450e8103022e28cc00a8d590ee216b40bb8357167a01c404d417783f200d40e1409b8eb2190c3aa873309fe070c1638c2501361d7420f82c8820b0a9400788630c2a120c00689730ece025e3b282cd0ed9003e04b840b054a174c007810509fe09342a84105801a025c4b9840b0ba62664082817704821d9c134c391084d090637487530c2d05de14187e4820b003400789990ee2102c15285d300260a6c0368105015f0dd4241832b0fc9003e20582a50ba602bc218800e815f0a64006840b0482116204bc28908160a942e98431012e182427f850b015e15541ba815d009200f46788ceb108e189c0f787631332100a0aec4810cd60ddc22840af8a1613fc240854b08da34dc49a866b08a205741f58013065a0d6204bc2a50816174c218854f0aa2025c42384db126a182c390815d167a0a6a04bc40b054a174c2188d230ec615440a28a5b0ee2175c2ec828900c609e404b8cf102b21d943b0875d0872087c106856b015e09a204bc48108160a942e984311a461d8c52d8551001a1dc4335845109460fac25f8359066e14b40bb87610eba16b404b42a5801a111a082c75d020a00e425387d1054a1e42082c20d0072041447b4447881615b4223857508b31d744cc876d0ed61d94183841f100a0b22205c40b0edd111e3b8857312e1055e0ab8b2e846b15b44f34143846a050a21fca3703dd09c612e827104c10a7e1a98579090a0eb41d48405053d10f640481b684e318241388b3c84eb141413a442197362ec469b440390be1d7a1f2c54307c90fd660a8d8b06b211421eac0b9013d0eee06182ba833f16b40cf43ab864627fa1cfc57510e908e611c88f08733129c21781dd0b0a)))) (q (q (ReplayFast.packedGroup 6 0x1e02011c023006e0b14011803700c301c4030862a80e317ac2f68c6f005a318c589837f08e500ee11d8935007624c42f5806080770a54115814310da2e5c038803a80c324c41be827d08e500de011800d0ed612b401b8afd0c2e0b042d48061047622f41d08a011ab2178450b4061895a008c01b800d0ed6185c2d48afd0582046c6af8307052e2ab46638701060500de25687570e1210ec37d83950ed2139c20b87530046107c006876b08521ba422083310de629743b283610ae6023c5a2402384c600343b58429095a01841ca803708ea008c03f87530eaa1d343ab86e90de61adc3848443091a13a43b4827700620334507865d0ede1db42dc81de80ff008c01b861100c200343b584ad1a2e2bf408d82c10741008e01b861100c200343b5843b016208ac6d3807f15fa0b0412d802316ae09bc1df407f8a2600dc030843b090e0e2423a8395001a1dac21484ad0ea61d3437486b708861104245848d00fe00c41e9831700fa0dac27d876e8163144c01b86110c1a018421d8487071211d41ca800d0ed610a4256811b0ea603f437480b082372bf46af82c104660bec12b887281fb10a425687530e9a1ba435b844308821dbc3b8848b091a00c41e9831709ee0dac33a821b0ebd03ee256841911a901f621484ad15fa23a43a9874d0eae1ba435b870908861104245848d04ee06d446a8031062e03341a2836b0d8a19bc36d8025010e0ee42ec8195106100de01b806100f902b600683c280fb0b041ca800d0ed610a4256807f0dca1adc246807d10e6029e163876280ff0b0425682d30ed211dc4608049180a1d7a01bc061072a00343b58429095a2bf43a9874d0eae1ba437986b70e12123446a807f014e195401b80fb015a0a54385876481f7144c1ca821b0ed211dc5dd8a65036a0daa053c07f0a260184006876b15fa1d5c3848395095a23543a986f30dd2029c0568769016f11dc52e831f111102b63c7878b0af20932053c00d0ed612b4030839508522bf43a686b709160c843ab870911aa12343a986e908760a54442870b13de27cc06887b509ee23a422081b5006202b40d5838280ff12b40308395001a1dac57e87530de61ba403f80a71aa62ed4164822b110a11dc50788c11b1e018c024829302f2230a053c00d0ed601841ca8429095a2bf43a686b7091a195401b807f09161d4c3898263087602dc4428559014e11dc4f987cd0f961c7c0dc85b917b2170c3be812102360c5c4f18228814f10a42568afd0e9a1adc246803709161d5c38487530dd21d544748443088209dc0da80a7019a0c5c0288b290cbe19bc36d80250c5e021c1dc85d905d603f205bcafd0eae1c243a986f3095a1e3c3c9879508ee283c341890701f6197203fc00d0ed601841ca8429095a2bf43a686b7091a122c3ab87090ea61bcc374823f11aa02dc35186550ec6085417d82df00fd02de164847714ba222451286cb063d01fe21484ad15fa1d3435b848d09161d4c38e8713050209fc0318145016e11f423b82c90f9a1f2c44f88770b8606e418e807f041d02de21484ad15fa23a43a9874d0eae1c4c37486f30e3a1adc3848441085a12bc588848b091a09dc0da831705921f343e5889f019a02dc0a642df852e0d72120c2ef0ed901861208061001a12b421d82df0e3e0d7414a8885175e156408b83c31b1e1c521aec1a5001a1dac25683330ea61d7c169812f8eda04bc3ae433392d2186c2dc8cc685bf01840f4424180c2120c0f4cb31001a1dac21484ad0876090421341bf848207a2054c50100be17f41e640618876018414481bf05be02a20dfc43b00c20a244b688b1001a1dac21484ad034a1dbc199857b084a1d9437484090163110402f85011715018621d81bf00c211d445882850ebe1dbc3ae8043016106fe21d82df052a02a66d38a6b073d018621d80a904660bec030833305f608cc006876b095a2b0c48f81bf0a06130c49a8ce71a3e0a1c03e81f715320d74556433384661dbc184c88d082502a625687631abe1dbc3aa873301520a5c2bd89e50eca1d7c4a1887d033f1dc4096c117079902a600687630ede1dac3ae80a900861d7c058c19f0ee102a63ae8765085212b46af87530dd211045c783330ebe21f421684af0231014621487530e9a1d5c37486b70e12110c2468b3500620142043c0310152021a021c00d00850006214885d10ca1b0c5c784410c3623dc19980b10c9e192c31a86db0001013e252804f01a70a743ae819d1869013e174821f053a1294131843b116210a400a812d0eca03fc20f83c50ebe0b0c430804f084a298c152835f0dd2034c26386bd171e0c22079c0bf01e50c26594830880eb11b423880e700e90cb62428ad0862b08b4282813310560f344df862a847b156c38d872f10f225940e089d6834f156c27886e30ca22f4433b8a890e361cbc39481df062a1a644b281c1032708f403640e986ea311463e832d0c4603a4009418d85f6173203ac0751b1606320a0c481001a16a44cc81930bce17a40168935028231145a1813116ba2dfc12589a71af2302a0c9c9990b5200340d3819309020fd2118c0170ba6003424081a70496078c11883f587d60f8409884510b3e269c2868cea8463005c2e9800d0327064c5b0823087cf0f9c546877287cf0a94397810e804f009c31541cb8a0635e20b4c5010ada178464381fb13d6) (q (ReplayFast.packedGroup 6 0x13bc03e404d809e00340118031006a0e540008763047e012c026857900be140410983cc809f00343b58023006200d41ca80010ec608fc21d89f3009e061c21980db0f760b1c07d404f885212b421d830b01b6070a025c7610ede087c5f7876c800300c43b7804b0062013c2d9843b13e60e54006876b085212b402e80fb11aa0b5438387050e3a034405583ed000101760258764809f10ec02589f3006a08b40118031072a00343b58429095a0a640c3838f0616235413b80690386023c06487b906ca0c1c2dc8bef059e1d540ef865a809700d411683950062008c006876b085212b421d804f002e012c2bc86fb00fe110c2208049066201744068071038a1bc2038c43b0df610a425680870e0e1c1438e80ab162e041202ec0131692306a025c017006200343b584ad06261d5c384843b0df61dbc3b680690ab6012c3b8404f809e00d41168395001a1dac21484ad0876160c4d3805d0df601c404b844308820124198825b0df2097c5a4801f035207542d183dd18060b640e74097801a1dac374875304d1017606b8034809f00d4116804f111a013c2f485e7005a0bfc21d800d006a269c2c1822d00460e543b580710cae0adc02e81ec80e310ec37d829d085212b416082dd0c360f443a9874d0eae1ba437986b70e12110c220848b091a1da40598a2d062e0e0a02ec0f300ba03ac03c8cf0809f174c01a822d072a00c4006876b085212b421d86fb00fe110c024804f05320fe412e82c1027223a407687710ede1db42ad804a809f00343b5842908761bec256803500fe110c02484410662174c1ca80130c4a0b840278071158605fc1f886f10e0a021e21d86fb09ce1da420b88c514b901c603f843b0df60e54018800d0ed612b418989990eaa1d5c39987090eda01a413b8b350ed20ddc0fe404f80fe10ec37d8031072a00d4006876b085212b42ac85790c1e2ed44cc82270e0a1cbc0348277166a07f43b4404d895a01343a9886a809b266c3568d750ede274427b8224806b1d7c0278071006a008c006876b085212b421d88b10ec2085c18d87530dd21a8433a804d088212bc2168bb709f215ec3b2833b02321d72027c071006a008c25685790ec201343a98900809b085c018800d0ed610a43508675176e13dc0cf403580621dbc006876b004600c401a8457009e0134278811f001a1dac21484ad0b722faa026c429095a1f4c3d08a0906660a2c08487530e9a1d6402686ad0cea1adc32184f909f618c431a86690ce2025c246808700aa0bc4635408780d611e404340978cd2131c26487df00d6079a038c0310edd013e01a84570062008c006876b0f0e1e546a98793000710a42568307059a16e42ad81b90ea61d544328beb16ca03e438e873303be088c19c8341000618c40e0823d0dc21f7c2ea84c90772077201ac023006200343b584290ec21dbc3af8217006a1db427886750ea60c1a01ac0350ebe008c3b082170ed200c43b7843b0df60e54006876b095a144c2bd83c501be24041698363039a04b407e40358ebe1da4018876f00461d8421d86fb072a00343b58429095a1d745f280350eda013c27b877100861c0c3b2404f801a1dac21487610ede1d7c3ae8be5006a1db40a5821703061b8c30386750caa233406586f10dfa1b941b18c8f03b6122c21684af00860f4c1b581190ee204040cb8191076100d610b818309e22b9c09186e30ca2181c32a80cb06ce1a14378871b0c7e1a9c372834103b608742578148806301c425680310ae6025a018c071006a10ec02786fb072a008c006876b085212b404c83130ea61d343ab87130dd21adc38484430882123459a8031036a1dc43b681530eb902662f0850701b203342a84071806a013c011800d0ada13fc03885e102d2189c06c40718ada01c401a843b009e1bec1ca8023001a1dac21484ad013213fc21d86fb0a5e04cc146836101621da2038c5130876013c37d8395001a1dac256875f12020b4c3a987570ed21ba43798709016e01f201ac04f072a008c006876b085212b40388513006a1d7c48087610ed21d4c3ab82170dd21bcc38480b70ce901c6039843b009e1bec1ca800d0ed610a4256899900e208fc00b831303ba1d4c3aa874d0eae1ba439486b70e12110c220848d166a06d418b805100621dc43b6865f0cc620dc31781910c7501c6039843b009e1bec011800d0ed610a4256876d06261d4c37486a1088611043b0875f02e62eda027c07108760274039804f1332003425681be813b120c1ba846d0c460a0a027c0710aea13fc04e807109fe01cc2ba800d0ed610a4256843b1162056c027843d06f60264197407f8dd21d4c5b98770809f008c006876b0ec6013c3b04071802602bc038801701ba15b40a14071802602bc086800d0ed6178403f860f0ada10ec4588429095a01c43a986e907c501fe2f08023002602bc086811b0862153c36c807f190d050e08d8013015e043400681430bc205a4234854e8287004c0578017001a1dac090c7650ee216b41b980f08237008c00980af021a185414d822f0c15037625680dc821b12b428384ff002e03764cc88a106261d54399810e815f15cc05740d9804e15445d3860a819b043463f40b1912a1bc452e408f887627cc06e81c280ff141c0fd855101b231fa038c4ad15fa185c68b8333058216a411682d0806f043c2dc87b9079e) (ReplayFast.packedGroup 6 0x1be012808f1346024a014c0250b9a00b40d4808f0572031c01089a3000a00a403780938d3e07ba037c06f1a3d023e0168005004a1734305850712ba13bc44689a3001a1dac0d681a90ec2002c01e82ad00421be4013884501260fac1ca845108ea12140474093804a17343058507000a268c01e802d0352002c0108027111a0ab437c8845035a2574277800d0ed61d842278475090a0e54047c0150c2208440c0800f0ebe10bc1738c90805b00942e6802d00ee1824510880880ef268c67082be805b00942e6802d00ee02164d1803d057d01de0168025045a20245cd8a37077500b603b802d07de0f842d1402d804a01dc593802c80ef113c229848502ee2c22016c02d1a462e4425f8452805b140425f802c804b0094159816d0562268c01e888d01c21ffc016800b19c220ac25f83bd184e168a016c44f08a61214584402582da00944d182af0a1a00b42d382ff0ffd00b601283c7105500966918a4910120094006876b000a0bfc17e802d094e1d8403b804902121d7a03bcd1f00f60e740ae406f80f6009e24082da804b08b44d1816d1af2035c34f8d1f01ca00943ff802703520a9c37c4027874e168c61382dc804b16741d382dd07c20f7c2294005801a08cc17d8005052e0bdc1f48281004a14ec04f801b017607ca012c76b05f608cc00282970502018c01183e9134602145c08cf1072a21cc1608027089e11d42538024804f0b043b584a3018e12fc1f5845108ea009630d87530de61da42178462800b001401282fb0466092c01380c700ee2e5c436809f057e07dc0b5880f0a75009e17d8233155a21cc05e809f050e07dc0b5880f0365001601282fb0496009c50f806f00ee21cc07180bd000901de06382e480df0bec1198b9700de21b2013c9630a1e06bc424402585f608cc0138077031a258c1ad81af0ffe02ec17a886d07b6009203bc0230466009c17d860b101e22346c7843f006219ac2298485008e2d840b589830551009e17d8023046601dc305808f004e339c1938b42804f2c6415f8abf0a7605fc013408f804608cc17d886d05021844018407785f608cc50f8077050e05844b589f10176038c002407785f6008c119806f172e10fc047866b00ed023e6a280e702a901be085806f12d5021e1f08990810b08cc4d1816d19cd020e432896880672e6c22940118066004203fc47f14cd01f62f0850f101e236408883a301690176195805c80e30cac1cc406f87aa0afa034c01d06aa114c5cd8a37007e0ae202ec44d089e0d3c699405190c61204098845104aa09d2027c9af029e0ed4036404d8ea61d3432286b7091a122c0418085076a0ecc33a84fd0415012e006877e806b04f45144031887e113c22883eb097e02f440c402f86aa0d341a9800d0376140430581f1012500960d7896313060022011c0010ecd00664348136802300bc136400f8f1e1f2c215877c8007005c6948312800300040018011001e130c01a8031087607a402f850101ae02a43058b3d00321834236401996ba0c8c1b440038ee2005c0088001006a00c4011800d0ed612b42d68b730eaa1ccc64680030f760b3407887d3071a16ca001c00d0ed62dcc3a9871d0022000422b80350062008c5b6893300061ee41c68778802300d40008483001e130c4ad886f001a1dac26484c70062008c25680110c361d4c3aa871d0e6600642bc801307b20d8444680170ee21dbc2d68429095a071c1da84f705f21dd45f585410446208a00cc4ad001a1dac21480110c361d4c37480350002120c00784c312b621bc22b80310046009422180490eda12b430d87530eaa1ccc38985b906ee0064271804b0512097408b884b0f460a3c3c1404b895a186c3aa8733003216e43ac864308760c4415185f500060622012c4ad0c361d6432187550e66138426f80190f4235343c0828f062100662dc8377124a012a008c035001e130c000848312b621bc006876b0992131c018842905820b5c16a8011060e16e41bb87530eaa1d6437487330c86006426f89b2803316e42568443069201243258b2904b600942ff85f90512138c0f5830e802300c401a8001001e0b1c3b182c10986120c4ad8c130eda120c43781cb0af2004c1ec8371005a0c5403783b6801f00d4007822d0002115c0188023001a1dac3b0876f00061db41848031000200d4011800d0ed6115c3b0876f00061db41c6875d001e266c1168389002216b444687708023052c1068563085212b421d8b6903ba1d4c3aa875900321a1c399864302ea081c457801080971dd43c1800389e2000a007c0350062008c21d8763001e11d445887610ede21bc163838b0eb900661f983fb1b31003e3b18001006a08fc006876b085212b402588d509ce09dc20e804d0ea61d543a686e90e521adc220848b091a12a418b8085010600642dc8051001e160c1dc804f0dc1014621484ad0e9a1adc246808509161d4c3748441062e12a40288acf0c9613d436d85b70771014621484ad0e9a1adc24587530dd2110418b82cb009e1b841dc819b186d013e256866500a1006618b834506d61b1436486db004a00641dc85d9031e170411b404d905a1d8a025c4290e0e1c1437488650d86110430b8d591a2e122c19885a9075e0da2000c769004600c40008763009a012c01a829908761bec027800d0ed6008c01883950a260cdc09c82c10792))) (q (ReplayFast.packedGroup 6 0xc3aa874d0d7a1cbc1d983b50442099c13281510e521adc36e806c80630e24016813f0ed600cc2898335007100b600d8769006600c4005803d001a156c016876b002e10ec010892d000a006c3b0842f072a01041168b5305da1bbc1d44041885e156c4b487530eaa1d34389871d011a19d4399872903be1adc5ec814712ca085c5c681c100da1e5a016c0330a2600b201ec00b0066144c4cc802100660ddc0058017006210ec0058021006624b4002801b0ec206c41d6877d0f0a06f4025842f060e020c0ee84a7034e1d543a6872f07660ed45b282210e52077c35b8192806700843b78023001a1dac00d80210016001400b876d00661f3c2d680830e361cbc0828943007a1ed2019c00d0ed6008c3b6801b072a00840028033007a0054406876506c60bcc3af403d8af61214527872b06a605f44c84033801a1dac011876d003600840198013006b12142bc8386806300843b7401b801600c400d8021000a1d84006876b007a1f543c080350fa500f6005802100362ed4020803106ee26640d0872f001a1dac2408017000a1d8425389690ea61c4c28a83311686114412580490212014c1ce882b04060034116860b03ea044c01e405386ee266408740418016005c018801b004200143b080010f8a1dec3e18305036100c6011801b001600343b580170062266421d8021000a1d844b487530eaa1d34389871d0e661ca435b80410f2e1e4c3ca80a317b2250c2ad8b8d12ca013a020c7550e66006c01180210016005c4cc848110de216c2ac89b7161d00f615f80e3159500c600d800b001a008c0028761042e08fc4cc848105160b4c576804908a200a40118481073a0d1c4158809006100e60058305002e1f0c01087c5027e1dac3d9855d01e1006e00d8022806b026c47789328037120400d834d08a226342818d791735006e561803910121204005803519e2113c01e801b018e0af201ec03519e20034240826a806b00e440484810042211c2388d1f081e33ac69883810e5615e40068a27049612fc0be8093006900e62408021158600f45c0807f048d00b6005899880430084006876b005a00ce0058017024100b60058017001a1dac010802303f22664041872f0eda25243ae40218046002c0108b4b06de2d4c23a8481133200341ca876b0106129c012c705004d00860118021000a1d84006876b01d2287c012875f005700a402484a7021100a624081d8804f0e5c2734021801a009c00580050ec21dac4cc896900421d4a013c0230aea07e40ac802589fe15d4011800b087a01041bc823504a620ac1f7853900d100863af82170ed61db43b4801d885e100433a40118f1a0a2c13981a30022014c330806a801f0154178835e8017008c014816d003a002c04a87fe8017007401289a30a1a0ad400585a5064a003c5938a34801f00744d182b50a1a002c2d283250782003411684bf0065002e00e89a3056a00940058b2707de003425f400b934608b400e800b08a602e45cd400b8b52268c116816d06960d1c1a68323061a009c01081d100162e6c227400b934608b400580290ba6001400a86110c1a062c3af88a1116a00343b5800f160225a401c878306ae1d4a013c029003a022c3ff401d8052009404c89a3045a00742c882bb03ae1aa4013834b069a1742013c0c308a5007601280290132268c00e802d00561144013845280570d2c0378020804f1214006800b134600a422284bf078200ac2088026805b00940148099010a00760128029013214340058005003a02fc100801e804f17841c2401d804a00a404c801d064a166c5938452803b006c01280290132268c116850d001600143b085a51a9200343b5801d090a005405085e7070a27a442282110c2218340c5807a803b00940148099089e030400e801f814a1ffa00ec00b000a01e2005c029004a00140b6801f003a002c04c401d8902263400e8096803f00b40b68029004a007c010802700ee023c04cc8090b32348a047c01f0042009c042c9a3045a2e6a03bc03d134614341e08d80803f00b40b68481004a06a400f844d0cd60214037c60910120c94693401f804a00b40d4801f00de2afc40487f9097d01be0128481005a01bc0d4801f02da0aac03b84be80df06a415b82bb0c12202469387f906520d42016c481005200942c680930b221e646bc8d23057600b40108a5100de28dc228406f89020c8c2368493049500b600d8b27067900a6002802d035200a4304880900de120404780930042263404bc347069a0c8c0af409387de0cfa047c59f0fba0f044c6802080df00b40148809045a182401285cd001a06b40d4806f0b3e1f7440583c10652058c010898d090a1dac00a80050ec2184430682110316267c03dc00f0ebe10bc1ac876e80df00a4404806f064600b403d822d0c1200942e681a9000a024c229844d090a0e145cd801d00e6023c2e84093805220240378323005a01ec1168609004a173400681a9000a0174242838500e6078c047c60d060101ee012806f081e18aa037c02d0b2a00a4404860913d2261c077405d889a26441f783e10b3d00a601285cd005a06a44d1860b111a023c15c802900de0e64226805d13062d82037c0250b9a268c047806f0126347a037c481004a001403d80e70c5500a6012808f057217344d1802d0352031c010802900de347c01381150c55) (q (ReplayFast.packedGroup 6 0x443b784a702de21f431686748023003c03980030ec600243b0800d0ed610bc18c80368017000c3b1800d0ed6001c16187530d6500063b480230002115c0048761002214d40054011800e00442898457001a1dac001876300121d8414582c305d2001449782a5094e0d7c35586bd0212073411c80ed0e761b7407b80f50252035433c866714dd004600380090ec20004006802b0ed50006000800f80120072000c0030ec600343b58457000a002449787610002356c25386b30ea61d6435086ad0c86004c6a8878d0516091400780108027000c0028d5b001a1dac35987590c861d4c35686a10afe120c004892f0ec21d8c19682890ebe2144122811705d22cdc23c89c900920514031820508a2061442a40098002002400982c500c1004e3b78015002614d42b0876700120e24006876b09020a140a0823101e1005600983890a6a005a009c535001200140018763002a356c0098019052e310c431878b0f7200343b5855904320a943f484f1120e06e42dc84a70c8e1c6c39787550e9a2d9408e8125038210d439486450d6e27f402781e48033001429a80130006356c0048481001a1dac25386b30ea61c7400b839d12621db4278855b16ca0cc44c6845104f2108454a86ff06c205ea00bc009000a00a2009c009090200141428013053e00a200ac53500121ecc241871f0ef6158c002878d0ef60a44001808900860242004c023000e0024621801500061d8c006876b072a129c1528024801300143af875d0ed2004c00480030ec600343b58031085e00d4120876e801300343b5800903f2129c002875f000a000c6ad876312561d4c0d2812e801300242b6800d0006005c28380470bc2203c03e839b0c1a29fc02e40178ab2005c0018763000a26641f340098012040a00ac3a50ed1002600680030a0e011c2f0880f00fa153c00c839a800f1d7c002c007000a000c3b18009003e0054006876b00460504253863903fd005600d8299001200542bd846501fd007e00f801b053200240038005001a1dac011827b1332020c32c401f800a00243b080010ede007c00587be803f000c3b180050ec21dbc003801b001200544068765072a2ed423d8363043e233421781d2803700143b7800d0ed600140018001000e00242d9808900360024002801f00421da200fc009005d006e006876b094e1d84005831900590026004801b003a0a543958022801300143b7800d0ed600040028007176a000c24480090ece121444285591332129c056861d0ea61c4c3b685170a2a045c19888bd132e264200dcb53004500260048b530ecd00263ae876100061d8c174899b00061d8c3b0821f102a1aac43284a710d5001e011801b000a001c5a98013001200d4001800d0ed6129c00f87531a2d007e3b080030ec61ab43b7893b0eb9002600380450012006e003804516a600146c74009800e12140048b3d12b60db410488548013001c24289a700e2268c34f8009001a092a004c00318461be2003c005000600343b5800705320a5400d876508660e540f0842f08f610dc3834007800a001c00f84810011007e0018615003e160409a812b004e11442278a7f07d6078c604402784a2015a00fc00d0006090c28085290b8a021c2264009801a1dac00284750c1a00241218501026604ec29583cb049100261ca84a700060022003c00d0ed6129c0018005000e11d4240860d072a0f34004cd170eae1c240134007801a0014001803301e6016400488bd04b2006c3048b3d0402001c00f8b9100b9002602c800d0006265c12782e313462d3c0e4800919d500ce1388261132e049a002c0050ed200cc2ba856d0072055c01d40398066183c0198575004612042b683e500e900ce0008033003a0a64431876680670a54431803a803b00343b584a70ec2000c0698762800b008c00680030ec61dac00e8761000a0dbc0fc876503c21c343218bab0eb9001600e8761000a000c3b1876b094e01cc68b819d0eb90076002850708ae08ac0b28248800b1dac002847508f62d2c3b8875d0eca1cfc0fc82950eda00743b04005800a018c01c84ab006500e63b5842f0632000c3b18761006f1dc410f82c70b5a129c026861c803b000c3b1821f0b56005c4a4801d0e6100163b58b11000a1bc2019c22b036e055a018c76f0ed200343b5802f898a129c016c3930ec900a6011875f00061d8c24081310b660a943978029005e08c401b402980061d8c00b8da907cd00863ae82950ede1d94010802310c600a41eb8230805300343b5820d00ce1cbc43286b28043000c053400b84c6002c3b4801b801a000c240801b0332092c010802903c6031422584bf02620f844d3869f0a1a302a010c4810af600bc028400b8016000c3b1800d0ed6087c3b4801700421ef425385ad05d20b1c0ff87550e9a1ca432289af0d1a02041504021801a1dac253801700061d8c01080310ac200b2018c0030ec60ba4240826313320e3409889790686059a016c0030ec607fc1c8875480431e142d9841f0b5a0eaa005c17104c6000c00584330037000c240801b0a02017c017860b131a1144298810700b6207c01f401b8b02218c014829b19321a7a005c00d0ed61964002cda90105000e000801b005a1efc01087c500161f1c09f876b019e00cc4968513000a1d844cc80170ab61f044b9809b0062020c0ee81a716ca) (ReplayFast.packedGroup 1 0x80090ec2001c14580030ec6002c3568005001a1dac174800f02e224bc217826d00ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821655 : (runProg 6 (evenMask 217) (s1821655,get4 s1821655 0) p1821655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h12 h58 h59 h60 h61 h63 h64 h76 h105 h122 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have u127 := (R (R (R Z4031 u12 12) u63 63) u76 76)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R (R Z4019 u12 12) u76 76) u96 96)
  have u48 := (R (R (R Z4024 u12 12) u76 76) u112 112)
  have u56 := (R (R (R Z4028 u12 12) u76 76) u120 120)
  have u62 := (R (R (R Z4030 u12 12) u76 76) u126 126)
  have good : Claims4 f s1821655 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1156 71),(R u7 Z1978 7),(R u57 Z2926 57)⟩,⟨Z590,(R Z1371 u123 123),(R u124 Z2252 124),Z3500⟩,⟨Z814,(R u127 Z1578 127),(R u121 Z2519 121),Z3756⟩,⟨Z998,(R Z1795 u67 67),(R Z2696 u120 120),Z4041⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z1231 57),(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R Z631 u69 69),(R Z1451 u61 61),(R (R Z2328 u105 105) u125 125),Z3566⟩,⟨Z858,(R u1 Z1659 1),Z2571,Z3791⟩,⟨Z1032,Z1840,(R Z2748 u125 125),Z4070⟩⟩,⟨⟨(R u65 Z405 65),Z1277,(R Z2138 u58 58),Z3337⟩,⟨(R u70 Z674 70),Z1481,(R (R Z2381 u112 112) u126 126),Z3619⟩,⟨(R Z895 u66 66),Z1710,(R Z2620 u59 59),Z3840⟩,⟨(R u6 Z1074 6),Z1884,(R u62 (R u56 Z2768 56) 62),Z4114⟩⟩,⟨⟨(R Z472 u66 66),(R Z1321 u122 122),Z2192,Z3413⟩,⟨(R u71 Z726 71),(R (R Z1530 u96 96) u126 126),(R u48 Z2442 48),Z3670⟩,⟨Z935,Z1746,(R u56 Z2653 56),(R (R Z4017 u12 12) u76 76)⟩,⟨(R u7 Z1120 7),(R u70 Z1940 70),(R u127 Z2843 127),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1174 32),(R u71 Z1997 71),(R u121 Z2943 121)⟩,⟨(R Z602 u5 5),Z1375,Z2276,Z3515⟩,⟨(R u65 Z828 65),(R (R u32 Z1609 32) u64 64),(R u121 Z2528 121),Z3762⟩,⟨Z1002,Z1799,(R Z2722 u61 61),Z4049⟩⟩,⟨⟨(R u71 Z312 71),Z1237,(R u57 Z2070 57),(R u127 Z3257 127)⟩,⟨(R u6 Z638 6),Z1457,(R u48 Z2333 48),Z3572⟩,⟨(R Z868 u2 2),(R u65 Z1679 65),Z2583,Z3806⟩,⟨Z1039,Z1849,Z2753,Z4079⟩⟩,⟨⟨Z421,(R Z1295 u58 58),Z2158,Z3353⟩,⟨Z682,(R u62 Z1488 62),(R u48 Z2386 48),Z3641⟩,⟨Z905,Z1722,Z2633,Z3866⟩,⟨(R u70 Z1091 70),Z1892,Z2786,Z4123⟩⟩,⟨⟨(R (R Z495 u3 3) u12 12),Z1343,Z2201,Z3424⟩,⟨(R u71 Z732 71),(R u32 Z1535 32),(R (R u48 Z2458 48) u64 64),Z3710⟩,⟨(R Z945 u67 67),(R Z1768 u3 3),(R u56 Z2660 56),(R (R Z4022 u12 12) u76 76)⟩,⟨(R u7 Z1129 7),(R u70 Z1947 70),(R u127 Z2847 127),(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z2003 71),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z613,(R u32 Z1386 32),Z2304,Z3522⟩,⟨(R u65 Z835 65),(R (R u32 Z1613 32) u64 64),Z2537,Z3776⟩,⟨Z1011,Z1824,Z2730,Z4054⟩⟩,⟨⟨(R u1 Z373 1),(R u121 Z1252 121),(R u57 Z2078 57),Z3319⟩,⟨(R u6 Z650 6),Z1466,(R u62 (R u48 Z2343 48) 62),Z3579⟩,⟨Z878,Z1693,(R Z2592 u122 122),Z3828⟩,⟨(R Z1051 u69 69),Z1860,(R u56 Z2757 56),Z4085⟩⟩,⟨⟨(R (R Z442 u2 2) u12 12),Z1303,(R (R Z2167 u105 105) u122 122),Z3376⟩,⟨(R u7 Z694 7),(R u32 Z1493 32),(R u127 Z2420 127),Z3652⟩,⟨Z916,Z1731,(R Z2642 u123 123),Z3875⟩,⟨(R u70 Z1099 70),Z1905,(R (R Z2805 u120 120) u126 126),Z4133⟩⟩,⟨⟨Z516,(R Z1348 u59 59),(R (R Z2220 u105 105) u123 123),Z3445⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),(R u32 Z1540 32),(R u57 Z2490 57),Z3718⟩,⟨Z951,Z1777,Z2677,(R (R Z4027 u12 12) u76 76)⟩,⟨(R u71 Z1142 71),Z1952,(R u56 Z2862 56),(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z1223 57),(R u48 Z2016 48),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨Z622,(R u124 Z1416 124),(R (R Z2323 u105 105) u125 125),Z3540⟩,⟨Z847,(R u1 Z1649 1),(R Z2565 u58 58),Z3784⟩,⟨Z1019,Z1833,Z2739,Z4063⟩⟩,⟨⟨(R u1 Z386 1),(R u121 Z1260 121),Z2086,Z3325⟩,⟨(R u70 Z664 70),(R Z1477 u125 125),Z2362,Z3613⟩,⟨Z886,Z1701,(R Z2615 u59 59),Z3833⟩,⟨(R u6 Z1060 6),(R Z1875 u5 5),(R u62 (R u56 Z2764 56) 62),Z4106⟩⟩,⟨⟨Z466,(R Z1317 u122 122),Z2172,Z3384⟩,⟨(R u7 Z704 7),(R u62 Z1500 62),(R u127 Z2425 127),Z3658⟩,⟨Z928,(R Z1742 u66 66),Z2647,Z3879⟩,⟨Z1105,(R u6 Z1923 6),(R u56 Z2810 56),Z1105⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z1356,Z2225,Z3488⟩,⟨(R u1 Z800 1),Z1572,(R u57 Z2502 57),Z3733⟩,⟨Z981,Z1784,(R u124 Z2687 124),Z4036⟩,⟨(R u71 Z1150 71),(R u7 Z1973 7),(R (R u56 Z2881 56) u64 64),(R u71 Z1150 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1158,(R u71 Z1988 71),(R u57 Z2927 57)⟩,⟨Z596,(R Z1372 u123 123),(R u124 Z2257 124),Z3505⟩,⟨(R u65 Z821 65),(R u127 Z1579 127),(R u121 Z2522 121),Z3758⟩,⟨Z999,(R Z1796 u67 67),Z2700,Z4042⟩⟩,⟨⟨(R u7 Z297 7),(R u57 Z1232 57),(R (R (R Z2062 u72 72) u112 112) u120 120),(R u128 (R u127 Z3245 127) 128)⟩,⟨(R Z632 u69 69),(R Z1453 u61 61),Z2329,Z3568⟩,⟨Z860,(R u65 Z1670 65),Z2573,Z3801⟩,⟨Z1034,Z1846,(R Z2750 u125 125),Z4071⟩⟩,⟨⟨(R u65 Z408 65),(R Z1291 u58 58),(R Z2140 u58 58),Z3339⟩,⟨(R u70 Z676 70),(R u32 Z1482 32),Z2382,Z3620⟩,⟨(R Z896 u66 66),(R Z1715 u2 2),Z2623,Z3841⟩,⟨Z1079,Z1886,(R u62 Z2770 62),Z4116⟩⟩,⟨⟨Z474,Z1322,(R Z2193 u59 59),Z3417⟩,⟨(R u71 Z727 71),(R (R Z1531 u96 96) u126 126),(R u48 Z2444 48),Z3706⟩,⟨Z937,Z1754,(R u56 Z2654 56),(R (R Z4018 u12 12) u76 76)⟩,⟨(R u7 Z1122 7),(R u70 Z1941 70),Z2844,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u56 (R u32 Z1178 32) 56),(R u71 Z1999 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z609,(R u32 Z1376 32),(R Z2297 u61 61),Z3517⟩,⟨(R u65 Z830 65),(R (R u32 Z1610 32) u64 64),(R u121 Z2529 121),Z3763⟩,⟨Z1003,Z1800,(R Z2725 u61 61),Z4051⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1246 121),(R u57 Z2072 57),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨(R u6 Z641 6),Z1460,(R u62 Z2335 62),Z3574⟩,⟨Z873,(R u65 Z1682 65),(R Z2588 u122 122),Z3823⟩,⟨Z1043,Z1850,(R u56 Z2754 56),Z4080⟩⟩,⟨⟨Z428,Z1297,Z2161,Z3372⟩,⟨Z686,(R u62 Z1490 62),(R u48 Z2387 48),Z3642⟩,⟨Z907,Z1724,Z2636,Z3868⟩,⟨(R u70 Z1093 70),Z1895,(R (R Z2800 u120 120) u126 126),Z4125⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),(R Z1344 u59 59),Z2214,Z3427⟩,⟨Z735,(R u32 Z1536 32),(R (R u48 Z2460 48) u64 64),Z3712⟩,⟨(R Z947 u67 67),(R Z1769 u3 3),(R u56 Z2666 56),(R (R Z4023 u12 12) u76 76)⟩,⟨(R u7 Z1130 7),(R u70 Z1949 70),(R u127 Z2849 127),(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R Z1214 u72 72) u96 96) u120 120),(R u71 Z2004 71),(R u124 Z3098 124)⟩,⟨Z616,Z1403,Z2306,Z3524⟩,⟨(R u65 Z837 65),Z1640,Z2541,Z3778⟩,⟨Z1013,Z1827,Z2732,Z4056⟩⟩,⟨⟨(R u1 Z376 1),(R u121 Z1255 121),(R u57 Z2080 57),Z3320⟩,⟨(R u6 Z651 6),Z1468,(R u62 (R u48 Z2345 48) 62),Z3589⟩,⟨Z880,Z1695,(R Z2593 u122 122),Z3829⟩,⟨(R Z1053 u69 69),Z1866,(R u62 Z2758 62),Z4102⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),Z1307,(R (R Z2168 u105 105) u122 122),Z3378⟩,⟨(R u7 Z695 7),(R u62 (R u32 Z1494 32) 62),Z2421,Z3653⟩,⟨(R Z919 u3 3),Z1733,(R Z2644 u123 123),Z3876⟩,⟨(R u70 Z1100 70),(R u6 Z1912 6),Z2806,Z4147⟩⟩,⟨⟨Z519,Z1350,(R (R Z2222 u105 105) u123 123),Z3446⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),Z1545,(R u57 Z2493 57),Z3719⟩,⟨Z973,Z1778,(R u124 Z2681 124),Z4032⟩,⟨(R u71 Z1144 71),(R u7 Z1962 7),(R u56 Z2863 56),(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z1225 57),(R u56 (R u48 Z2019 48) 56),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z625,(R (R Z1422 u76 76) u96 96),(R (R Z2325 u105 105) u125 125),Z3559⟩,⟨Z849,(R u1 Z1650 1),(R Z2567 u58 58),Z3786⟩,⟨Z1022,Z1834,Z2742,Z4065⟩⟩,⟨⟨(R u65 Z396 65),(R u121 Z1261 121),Z2117,Z3327⟩,⟨(R u70 Z667 70),(R Z1478 u125 125),(R (R Z2376 u112 112) u126 126),Z3614⟩,⟨Z889,Z1704,(R Z2616 u59 59),Z3835⟩,⟨(R u6 Z1063 6),Z1880,(R u56 Z2765 56),Z4107⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R Z1318 u122 122),Z2181,Z3385⟩,⟨(R u7 Z706 7),Z1512,(R u127 Z2427 127),Z3661⟩,⟨Z929,(R Z1743 u66 66),(R u56 Z2648 56),Z3881⟩,⟨Z1110,(R u6 Z1924 6),(R u56 Z2812 56),Z1110⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z1360,(R u48 Z2228 48),Z3491⟩,⟨(R u1 Z804 1),(R u127 Z1573 127),(R u57 Z2503 57),Z3735⟩,⟨Z985,Z1786,(R u124 Z2688 124),Z4037⟩,⟨(R u71 Z1152 71),(R u7 Z1974 7),(R (R u56 Z2883 56) u64 64),(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1163,(R u71 Z1991 71),(R u57 Z2928 57)⟩,⟨Z599,(R Z1373 u123 123),(R u124 Z2263 124),Z3509⟩,⟨(R u65 Z824 65),(R Z1581 u96 96),(R u121 Z2523 121),Z3759⟩,⟨Z1000,(R Z1797 u67 67),Z2712,Z4043⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z1234 57),(R (R (R Z2063 u72 72) u112 112) u120 120),(R u128 (R u127 Z3246 127) 128)⟩,⟨Z633,Z1455,(R u48 Z2330 48),Z3569⟩,⟨Z863,(R u65 Z1673 65),Z2577,Z3803⟩,⟨Z1035,Z1847,(R Z2751 u125 125),Z4072⟩⟩,⟨⟨(R u65 Z411 65),(R Z1292 u58 58),Z2154,Z3341⟩,⟨(R u70 Z677 70),(R u32 Z1483 32),(R u48 Z2383 48),Z3632⟩,⟨Z898,(R Z1716 u2 2),Z2624,Z3854⟩,⟨(R u70 Z1086 70),Z1889,(R u62 Z2771 62),Z4117⟩⟩,⟨⟨Z490,Z1324,(R Z2194 u59 59),Z3420⟩,⟨(R u71 Z729 71),(R (R Z1533 u96 96) u126 126),(R u48 Z2453 48),Z3707⟩,⟨Z939,Z1760,Z2657,(R (R Z4020 u12 12) u76 76)⟩,⟨(R u7 Z1124 7),(R u70 Z1944 70),Z2845,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨Z141,(R u56 (R u32 Z1181 32) 56),(R u71 Z2000 71),(R u128 (R u124 Z3095 124) 128)⟩,⟨Z610,Z1377,(R Z2299 u61 61),Z3519⟩,⟨(R u65 Z832 65),(R (R u32 Z1611 32) u64 64),(R u121 Z2531 121),Z3764⟩,⟨Z1004,Z1812,Z2727,Z4052⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z1249 121),(R u57 Z2074 57),Z3317⟩,⟨(R u6 Z644 6),Z1462,(R u62 (R u48 Z2341 48) 62),Z3575⟩,⟨Z875,(R u65 Z1685 65),(R Z2589 u122 122),Z3826⟩,⟨Z1045,Z1851,(R u62 (R u56 Z2755 56) 62),Z4083⟩⟩,⟨⟨Z431,Z1298,(R (R Z2164 u105 105) u122 122),Z3373⟩,⟨(R u7 Z688 7),(R u62 Z1491 62),(R u48 Z2389 48),Z3644⟩,⟨Z911,Z1727,Z2639,Z3873⟩,⟨(R u70 Z1095 70),(R Z1900 u69 69),(R (R Z2801 u120 120) u126 126),Z4126⟩⟩,⟨⟨Z512,(R Z1345 u59 59),(R (R Z2217 u105 105) u123 123),Z3430⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1537 32),(R (R u48 Z2461 48) u64 64),Z3713⟩,⟨(R Z949 u67 67),Z1774,(R u124 Z2675 124),(R (R Z4025 u12 12) u76 76)⟩,⟨Z1132,(R u70 Z1950 70),(R u127 Z2850 127),Z1132⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1216,Z2005,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z618,(R u124 Z1405 124),Z2311,Z3525⟩,⟨Z840,(R u1 Z1644 1),(R Z2562 u58 58),Z3780⟩,⟨Z1015,Z1828,Z2736,Z4057⟩⟩,⟨⟨(R u1 Z379 1),(R u121 Z1257 121),(R u57 Z2081 57),Z3321⟩,⟨(R u6 Z653 6),Z1471,(R u62 Z2346 62),Z3591⟩,⟨Z882,Z1696,Z2594,Z3830⟩,⟨(R Z1056 u69 69),Z1869,Z2759,Z4103⟩⟩,⟨⟨Z454,Z1309,(R Z2169 u122 122),Z3380⟩,⟨(R u7 Z697 7),(R u62 (R u32 Z1496 32) 62),(R u127 Z2422 127),Z3654⟩,⟨(R Z921 u3 3),Z1736,(R Z2645 u123 123),Z3877⟩,⟨(R u70 Z1102 70),(R u6 Z1918 6),(R u56 Z2807 56),Z4148⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1351,Z2223,Z3456⟩,⟨(R u1 Z795 1),Z1546,(R u57 Z2497 57),Z3721⟩,⟨Z976,Z1780,(R u124 Z2682 124),Z4033⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),(R u56 Z2869 56),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z1226 57),(R u56 (R u48 Z2025 48) 56),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨(R Z627 u69 69),Z1428,(R Z2326 u125 125),Z3563⟩,⟨Z854,(R u1 Z1653 1),Z2568,Z3787⟩,⟨(R Z1025 u5 5),Z1837,Z2745,Z4066⟩⟩,⟨⟨(R u65 Z399 65),Z1263,Z2126,Z3333⟩,⟨(R u70 Z668 70),(R Z1479 u125 125),(R (R Z2378 u112 112) u126 126),Z3615⟩,⟨(R Z892 u66 66),Z1705,(R Z2618 u59 59),Z3837⟩,⟨(R u6 Z1069 6),Z1881,(R u56 Z2766 56),Z4108⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R Z1319 u122 122),Z2183,Z3386⟩,⟨(R u71 Z720 71),Z1513,(R Z2430 u112 112),Z3663⟩,⟨Z931,(R Z1744 u66 66),Z2650,(R (R Z4015 u12 12) u76 76)⟩,⟨(R u7 Z1113 7),(R u70 Z1935 70),(R u56 Z2813 56),(R u7 Z1113 7)⟩⟩,⟨⟨Z580,Z1365,(R u48 Z2234 48),Z3495⟩,⟨(R u1 Z806 1),(R u127 Z1575 127),(R u57 Z2506 57),Z3737⟩,⟨Z991,Z1789,Z2689,Z4038⟩,⟨(R u71 Z1153 71),(R u7 Z1976 7),(R (R u56 Z2884 56) u64 64),(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1172 32) 56),(R u71 Z1993 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z601 u5 5),(R Z1374 u123 123),(R (R Z2271 u76 76) u112 112),Z3510⟩,⟨(R u65 Z826 65),(R u32 Z1589 32),(R u121 Z2525 121),Z3760⟩,⟨Z1001,(R Z1798 u67 67),(R Z2721 u61 61),Z4048⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1235 57),(R u57 Z2067 57),(R u128 (R u127 Z3247 127) 128)⟩,⟨(R u6 Z635 6),Z1456,(R u62 (R u48 Z2332 48) 62),Z3570⟩,⟨(R Z866 u2 2),(R u65 Z1676 65),Z2579,Z3805⟩,⟨Z1037,Z1848,(R Z2752 u125 125),Z4078⟩⟩,⟨⟨(R Z417 u105 105),(R Z1293 u58 58),Z2156,Z3351⟩,⟨(R u70 Z679 70),(R u62 (R u32 Z1485 32) 62),(R u48 Z2384 48),Z3635⟩,⟨Z902,Z1721,Z2627,Z3861⟩,⟨(R u70 Z1089 70),Z1890,Z2785,Z4118⟩⟩,⟨⟨Z493,Z1333,(R Z2195 u59 59),Z3422⟩,⟨(R u71 Z730 71),Z1534,(R (R u48 Z2456 48) u64 64),Z3708⟩,⟨Z942,Z1763,(R u56 Z2659 56),(R (R Z4021 u12 12) u76 76)⟩,⟨(R u7 Z1127 7),(R u70 Z1946 70),(R u127 Z2846 127),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z1190,(R u71 Z2002 71),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z612,(R u32 Z1380 32),(R Z2301 u61 61),Z3521⟩,⟨(R u65 Z834 65),(R (R u32 Z1612 32) u64 64),(R u121 Z2532 121),Z3775⟩,⟨Z1008,Z1820,Z2729,Z4053⟩⟩,⟨⟨(R u1 Z370 1),(R u121 Z1251 121),(R u57 Z2076 57),Z3318⟩,⟨(R u6 Z647 6),Z1465,(R u48 Z2342 48),Z3577⟩,⟨Z876,(R Z1687 u105 105),(R Z2591 u122 122),Z3827⟩,⟨Z1048,Z1852,(R u56 Z2756 56),Z4084⟩⟩,⟨⟨Z440,Z1301,(R (R Z2166 u105 105) u122 122),Z3375⟩,⟨(R u7 Z691 7),(R u32 Z1492 32),Z2419,Z3651⟩,⟨Z913,Z1730,(R Z2641 u123 123),Z3874⟩,⟨(R u70 Z1097 70),(R Z1901 u69 69),(R (R Z2803 u120 120) u126 126),Z4127⟩⟩,⟨⟨Z513,(R Z1346 u59 59),(R (R Z2219 u105 105) u123 123),Z3441⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1539 32),Z2488,Z3716⟩,⟨(R Z950 u67 67),Z1775,Z2676,(R (R Z4026 u12 12) u76 76)⟩,⟨(R u71 Z1139 71),(R u70 Z1951 70),(R Z2855 u120 120),(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z1220 57),Z2011,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨Z619,(R u124 Z1410 124),Z2317,Z3531⟩,⟨Z845,(R u1 Z1647 1),(R Z2563 u58 58),Z3783⟩,⟨Z1017,Z1829,Z2738,Z4058⟩⟩,⟨⟨(R u1 Z385 1),(R u121 Z1258 121),(R u57 Z2083 57),Z3323⟩,⟨Z656,(R Z1476 u125 125),Z2360,Z3596⟩,⟨Z884,Z1698,Z2595,Z3832⟩,⟨Z1057,(R Z1874 u5 5),Z2760,Z4104⟩⟩,⟨⟨Z457,Z1312,Z2170,Z3382⟩,⟨(R u7 Z703 7),(R u62 (R u32 Z1497 32) 62),(R u127 Z2424 127),Z3656⟩,⟨Z926,(R Z1741 u66 66),(R Z2646 u123 123),Z3878⟩,⟨(R u70 Z1103 70),(R u6 Z1920 6),(R u56 Z2809 56),Z4153⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1353,(R u48 Z2224 48),Z3486⟩,⟨(R u1 Z798 1),Z1571,(R u57 Z2499 57),Z3722⟩,⟨Z979,Z1783,Z2683,Z4034⟩,⟨(R u71 Z1148 71),(R u7 Z1971 7),(R (R u56 Z2880 56) u64 64),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z1229 57),(R u56 (R u48 Z2028 48) 56),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨(R Z628 u69 69),(R Z1450 u61 61),(R (R Z2327 u105 105) u125 125),Z3564⟩,⟨Z856,(R u1 Z1656 1),Z2570,Z3789⟩,⟨(R Z1027 u5 5),Z1839,(R Z2747 u125 125),Z4067⟩⟩,⟨⟨(R u65 Z402 65),Z1269,Z2135,Z3335⟩,⟨(R u70 Z670 70),(R Z1480 u125 125),(R (R Z2379 u112 112) u126 126),Z3616⟩,⟨(R Z894 u66 66),Z1707,(R Z2619 u59 59),Z3839⟩,⟨(R u6 Z1073 6),Z1883,(R u62 (R u56 Z2767 56) 62),Z4113⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),(R Z1320 u122 122),(R Z2191 u59 59),Z3412⟩,⟨(R u71 Z723 71),(R (R Z1529 u96 96) u126 126),(R u48 Z2440 48),Z3666⟩,⟨Z933,(R Z1745 u66 66),Z2651,(R (R Z4016 u12 12) u76 76)⟩,⟨(R u7 Z1116 7),(R u70 Z1938 70),Z2818,(R u7 Z1116 7)⟩⟩,⟨⟨Z587,(R Z1370 u123 123),Z2251,Z3498⟩,⟨(R u1 Z809 1),(R u127 Z1576 127),(R u121 Z2516 121),Z3739⟩,⟨Z992,(R Z1794 u67 67),(R u124 Z2693 124),Z4039⟩,⟨(R u71 Z1155 71),(R u7 Z1977 7),(R (R u56 Z2885 56) u64 64),(R u71 Z1155 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821655 ok1821655)
