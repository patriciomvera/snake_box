import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2472424 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754200363192) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 12819341489) (lf 121510733455565)) (node (node (lf 385031) (lf 3195149) (lf 385031) (lf 385031)) (node (lf 8560118009301034107016) (lf 11275395112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12027628456416746422278) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 3244337) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 61030211084331)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (node (lf 1515689) (lf 126459138850916) (lf 1515689) (lf 1515689)) (lf 990910679573102740) (lf 7584211023))) (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248493745) (lf 9298154428528259072156)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154248) (lf 1603340847750594596)) (node (node (lf 31338296188949) (lf 3506491) (lf 31338296188949) (lf 31338296188949)) (node (lf 16174686377) (lf 119858847760436) (lf 16174686377) (lf 16174686377)) (lf 14966972615) (lf 1941613)) (node (node (lf 4228112411) (lf 3277151) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 136904298930389) (lf 131407411994799))) (node (node (node (lf 581639) (lf 7382745150) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 11274616837) (lf 11745419427) (lf 11745419427)) (lf 13356277955) (lf 1008928926708908190)) (node (node (lf 3422773267) (lf 3490077) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 589841) (lf 7315365933) (lf 7315365933)) (lf 120410416439491) (lf 1612349146651181126)) (node (node (lf 7969714099905612644488) (lf 3162439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 136351925076026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 101553901350691461298454544) (lf 68726792429613)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 12765561280206010400794) (lf 141303419363565))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (node (lf 10920724715757726105608) (lf 15435874309) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926681079912863791333380) (lf 141302345490649)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 16643981329) (lf 4228259887) (lf 4228259887)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3457357) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752191654) (lf 131955623329876) (lf 12752191654) (lf 12752191654)) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (lf 16980091037) (lf 68725718605853) (lf 9445818464106941382832)))) (node (node (node (node (lf 286727) (lf 2072811) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819308705) (lf 139103053766813)) (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 12483354682) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 1252017190627065862) (lf 3424565) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (lf 7449731147) (lf 61030076801099)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 138553766936676) (lf 16711622825) (lf 16711622825)) (lf 14966907031) (lf 61030076833839))) (node (node (node (lf 1089541) (lf 17249050813) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 3539325) (lf 25841275035683) (lf 25841275035683)) (lf 1153025970829394080) (lf 6510338127)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 16643981319) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829040083011) (lf 130307766132933)) (node (node (lf 10330428896601853558792) (lf 3309885) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 62129722712109)) (node (node (lf 6375858207) (lf 3408225) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 1117015867454554264) (lf 1080995317645164718))) (node (node (node (lf 1630343) (lf 17249050873) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 53332689952801)) (node (node (lf 10403094675) (lf 3244321) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 7969822190145161560200) (lf 3375433) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 15033172040) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353741) (lf 110016824868412175078228012)) (node (node (lf 10625756950164884652048) (lf 3424615) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658617006051033448476) (lf 14832853195) (lf 132507191877809))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 16107044869) (lf 128104984289447) (lf 128104984289447)) (lf 125907840311491) (lf 141302345474265)) (node (node (lf 99516071190675) (lf 3457321) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 92369177608216) (lf 7449468971) (lf 7449468971)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 12752044182) (lf 125358956118106) (lf 12752044182) (lf 12752044182)) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 68725987057741) (lf 679987)))) (node (node (node (node (lf 548899) (lf 1925307) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 17248542881) (lf 139103322218701)) (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 14228185172) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 44535120453701) (lf 7181459491)) (node (node (lf 10671562903) (lf 3178809) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914660876304) (lf 126455112319016) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 100949364644900102929465414) (lf 13355938164705535279146)) (node (node (lf 14832345237) (lf 3178845) (lf 14832345237) (lf 14832345237)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (lf 122060287819926) (lf 7449927727))) (node (node (node (lf 565253) (lf 141304224522429) (lf 565253) (lf 565253)) (node (lf 10846892702916925472774) (lf 1089543) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4765294659) (lf 12913153249393756454942)) (node (node (lf 1712273) (lf 3473689) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 12175256455500821782594) (lf 129757943210180)) (node (node (lf 84122774184073) (lf 3309887) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286643) (lf 12482838586) (lf 33538930286643) (lf 33538930286643)) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 14966595743) (lf 3514795) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 51133398278219) (lf 62129856946225))) (node (node (node (lf 684626317392527492) (lf 141303956250849) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061863) (lf 14227767301) (lf 31339370061863) (lf 31339370061863)) (lf 46734412128323) (lf 12986944728738600452128)) (node (node (lf 29138736029715) (lf 3391779) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 15301640209) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3490121) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442524836) (lf 16107044936) (lf 103366442524836) (lf 103366442524836)) (lf 6107603027) (lf 132507057873069)) (node (node (lf 10805813401) (lf 3359083) (lf 10805813401) (lf 10805813401)) (lf 12685107357) (lf 53332555817045) (lf 132507057660081))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 16912449541) (lf 128104984289445) (lf 128104984289445)) (lf 1026932878448541828) (lf 141302345441489)) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 15906513101) (lf 1117024664621465828)) (node (node (lf 6241361947) (lf 3162451) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 3408241) (lf 11476983971) (lf 11476983971)) (lf 1564859) (lf 105180088500219139439820828) (lf 25233924152)))) (node (node (node (node (lf 1597573) (lf 68726792364093) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 12685025441) (lf 9298167940976811344076)) (node (node (lf 1433759) (lf 3490067) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 15301640199) (lf 102815948431523) (lf 102815948431523)) (lf 1477224663142154308) (lf 59930162520101)) (node (node (lf 1302679) (lf 3359035) (lf 1302679) (lf 1302679)) (node (lf 16174686383) (lf 138549740404776) (lf 16174686383) (lf 16174686383)) (lf 16040730831) (lf 131407546245323)) (node (node (lf 2214846487) (lf 3293533) (lf 2214846487) (lf 2214846487)) (node (lf 12416524441) (lf 136355548954736) (lf 12416524441) (lf 12416524441)) (lf 14564368537) (lf 132507192090799))) (node (node (node (lf 1613957) (lf 901214) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 15101321423)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 101715631349909) (lf 3195205) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661834773) (lf 125356808634426) (lf 33538661834773) (lf 33538661834773)) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 50033349713947) (lf 13577312605488510795824))) (node (node (node (lf 630801) (lf 1157563659344281824) (lf 630801) (lf 630801)) (node (lf 31338833158153) (lf 15033171973) (lf 31338833158153) (lf 31338833158153)) (lf 55530505183301) (lf 123710025212113)) (node (node (lf 29139004497941) (lf 3195173) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 15704342545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 123159530176596) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586579) (lf 139104127639757)) (node (node (lf 8264866511433774596240) (lf 3506539) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685058221) (lf 51133398294605) (lf 9445818464107210014928))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 1187975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 3440941) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 8707854109071898132676) (lf 1117024664621449384)) (node (node (lf 4093878293) (lf 3342675) (lf 4093878293) (lf 4093878293)) (node (lf 1515701) (lf 128657893703776) (lf 1515701) (lf 1515701)) (lf 120960776315076) (lf 7584211051)) (node (node (lf 55528088969251) (lf 3506545) (lf 55528088969251) (lf 55528088969251)) (lf 1564831) (lf 123709890978005) (lf 141303956185305))))) (node (node (node (node (node (lf 286725) (lf 140754200232120) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 12819341473) (lf 139103053766869)) (node (node (lf 647175) (lf 3244301) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 12080021511) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 7181475939)) (node (node (lf 1237015) (lf 3309873) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 59930565173323)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (node (lf 1515673) (lf 128658162139236) (lf 1515673) (lf 1515673)) (lf 14967054535) (lf 7584210991))) (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855787295642878112) (lf 9298167940976408625308)) (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 15704580202) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142137864) (lf 1603336999258325028)) (node (node (lf 84626873552489231146975240) (lf 3522875) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 123157382692916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040714439) (lf 62129722712165)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 123709622493337) (lf 1080995317913796814))) (node (node (node (lf 1122439) (lf 7382745150) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 1843297)) (node (node (lf 5570256915) (lf 3522845) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 1187912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206509461699) (lf 1612349146651181094)) (node (node (lf 7969822190145161576596) (lf 3211591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 123709085573325) (lf 110016824881924623630630956)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 12765570287405265141786) (lf 132507192107217))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145800) (lf 15436128358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926681115941660810297348) (lf 123710025113761)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 16644186232) (lf 7449485359) (lf 7449485359)) (lf 100344827939109294114947140) (lf 136905372803303)) (node (node (lf 837756402579759250) (lf 3490125) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12752191638) (lf 136353669906516) (lf 12752191638) (lf 12752191638)) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 53332555767885) (lf 9445818463007429755056)))) (node (node (node (node (lf 548871) (lf 2072795) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (lf 17248542905) (lf 123709890928845)) (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 589831) (lf 58827831861283) (lf 58827831861283)) (lf 15503777987) (lf 6913024067)) (node (node (lf 10268893331) (lf 3473717) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 119858042454056) (lf 62125695672361) (lf 62125695672361)) (lf 6375989319) (lf 61030076801067)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 128658296356966) (lf 16711622809) (lf 16711622809)) (lf 14899937478) (lf 7449960527))) (node (node (node (lf 73733) (lf 16980484317) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 3383707) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970560958624) (lf 6510338079)) (node (node (lf 1187977) (lf 3375385) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 16644104312) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 10330428900450345598984) (lf 3162431) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 131953475846196) (lf 3959840803) (lf 3959840803)) (lf 62127843434573) (lf 68726792478821)) (node (node (lf 10805829787) (lf 3440993) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 1794139) (lf 1076488969238724782))) (node (node (node (lf 40134926082057) (lf 141304224686305) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 42336097181763) (lf 53332555735073)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 1269787) (lf 3408201) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 15301640264) (lf 101716973625493) (lf 101716973625493)) (lf 1008921229322190992) (lf 132507057873125)) (node (node (lf 10805829789) (lf 3457383) (lf 10805829789) (lf 10805829789)) (lf 11658900734477227884572) (lf 14967070923) (lf 141303419347177))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 16107217008) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182403) (lf 123709890961569)) (node (node (lf 117108257235091) (lf 3506473) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 98966247473176) (lf 4228243495) (lf 4228243495)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 2214830107) (lf 3244369) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 126458467762266) (lf 1515577) (lf 1515577)) (lf 1531270608053633044) (lf 9298240007368016167116)) (node (node (lf 87650737709102135901454371) (lf 3309935) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 68725987057693) (lf 203416228479026)))) (node (node (node (node (lf 9518817198302440767492) (lf 1794235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 12685090993) (lf 139103322218653)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 14630469639) (lf 96218878664867) (lf 96218878664867)) (lf 40136939708425) (lf 106993846205060452603936802)) (node (node (lf 1253527) (lf 3211577) (lf 1253527) (lf 1253527)) (node (lf 11879702701) (lf 128654135607336) (lf 11879702701) (lf 11879702701)) (lf 14027448523) (lf 13355929156955920744490)) (node (node (lf 14832607389) (lf 3195229) (lf 14832607389) (lf 14832607389)) (node (lf 101716973658265) (lf 131957099724906) (lf 101716973658265) (lf 101716973658265)) (lf 14899789974) (lf 110620845065368920025317422))) (node (node (node (lf 1122437) (lf 139104127525053) (lf 1122437) (lf 1122437)) (node (lf 10847144907794660253702) (lf 1106053) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5033730115) (lf 15101321435)) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 10201735192) (lf 4094009387) (lf 4094009387)) (lf 12175328513094859710530) (lf 129757943210148)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638579237) (lf 116560715481146) (lf 31339638579237) (lf 31339638579237)) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 10671579287) (lf 3195235) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 51133398278171) (lf 62129856716849))) (node (node (node (lf 756683911430455428) (lf 17249018097) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174537) (lf 14228168788) (lf 31338833174537) (lf 31338833174537)) (lf 55530505150531) (lf 1585320401457250336)) (node (node (lf 46730922074131) (lf 3424547) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 15302008932) (lf 12684992677) (lf 12684992677)) (lf 6241755211) (lf 130857454854342)) (node (node (lf 10404224882845128286226) (lf 3539273) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524820) (lf 16643981384) (lf 103366442524820) (lf 103366442524820)) (lf 5704933443) (lf 139104127639781)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (lf 16980091067) (lf 53332555817037) (lf 141303419314385))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 16912523388) (lf 128105521160357) (lf 128105521160357)) (lf 1026937276495052932) (lf 123709622460577)) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 14832738501) (lf 1080992019110461608)) (node (node (lf 2214830101) (lf 3195219) (lf 2214830101) (lf 2214830101)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 93469629776035) (lf 3441009) (lf 93469629776035) (lf 93469629776035)) (lf 12819325103) (lf 105181121531399715726983196) (lf 25233924152)))) (node (node (node (node (lf 1204359) (lf 208915598770268) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 17248526513) (lf 8265136760400524181660)) (node (node (lf 1695903) (lf 3178773) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 15301927012) (lf 129204227498147) (lf 129204227498147)) (lf 12101424440460528091144) (lf 55531981545509)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 102266661453876) (lf 11879686313) (lf 11879686313)) (lf 13893198023) (lf 15906726091)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 16711622825) (lf 138554572243056) (lf 16711622825) (lf 16711622825)) (lf 16711950553) (lf 132507192058063))) (node (node (node (lf 73735) (lf 901182) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 1187973) (lf 11745435815) (lf 11745435815)) (lf 5570617411) (lf 15101321375)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 129206509478091) (lf 1892455)) (node (node (lf 119307817394325) (lf 3227973) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 126456320278586) (lf 29140480991253) (lf 29140480991253)) (lf 101553310987325458780586000) (lf 68727060930637)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 12765570287955625001034) (lf 13577312605488510795824))) (node (node (node (lf 237573) (lf 3162371) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 15033475168) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 141302345490653)) (node (node (lf 46731190542357) (lf 3227941) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 15704662122) (lf 1433647) (lf 1433647)) (lf 7315529805) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 3260747) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308695) (lf 125358553464916) (lf 12819308695) (lf 12819308695)) (lf 12470404363979179180050) (lf 139104127639725)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 12685058205) (lf 68725718605909) (lf 9445818464107210014896))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 10200743943) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 43435608825923) (lf 9445746397716005126304)) (node (node (lf 6641530511650192507012) (lf 3457325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 1695823) (lf 1925227)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 12416622761) (lf 131956428636256) (lf 12416622761) (lf 12416622761)) (lf 120960776315028) (lf 7584211047)) (node (node (lf 55528894275619) (lf 3539313) (lf 55528894275619) (lf 55528894275619)) (lf 12819325103) (lf 123709890977997) (lf 141303956185273))))) (node (node (node (node (node (lf 548869) (lf 136904768684216) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17248542909) (lf 121510733455517)) (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 32438613270563) (lf 12080701492) (lf 32438613270563) (lf 32438613270563)) (lf 12027736546106338197510) (lf 6778806339)) (node (node (lf 17044108140563) (lf 3375413) (lf 17044108140563) (lf 17044108140563)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302214727) (lf 59930565173291)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (node (lf 2039993) (lf 131956697071716) (lf 2039993) (lf 2039993)) (lf 14967054487) (lf 7449960551))) (node (node (node (lf 1597603) (lf 17249050861) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3473789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153025970829459632) (lf 1826911)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 16107044871) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663051) (lf 13134568224772871192612)) (node (node (lf 10330320810210796666888) (lf 3178813) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (lf 16040845519) (lf 68727060930667)) (node (node (lf 4228112407) (lf 3342687) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 136903762026649) (lf 1080995317913796782))) (node (node (node (lf 1237127) (lf 141304224751857) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 12080021509) (lf 15503515811) (lf 15503515811)) (lf 13624729795) (lf 53332690051153)) (node (node (lf 82814444134824463330082835) (lf 3178785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 14227767313) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 1612345298024710182)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 14227767368) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 132505178595533) (lf 110016382146554406048989228)) (node (node (lf 53328528777241) (lf 3359079) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 122610379350219) (lf 132507192107185))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 10920724719606218129416) (lf 15704342533) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681115943859833552900) (lf 141302345490593)) (node (node (lf 83418980840616371454885892) (lf 3408169) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 16912449553) (lf 3154468903) (lf 3154468903)) (lf 14027432139) (lf 132506789404841)) (node (node (lf 981871590655615122) (lf 3359055) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12349390998) (lf 138552693194836) (lf 12349390998) (lf 12349390998)) (lf 51132995510293) (lf 139104396091565)) (node (node (lf 3422871587) (lf 3162479) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 68725987057749) (lf 811091)))) (node (node (node (node (lf 286739) (lf 2072763) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (lf 12819243169) (lf 139103322218709)) (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 1105992) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503843527) (lf 6913024035)) (node (node (lf 10268893331) (lf 3506485) (lf 10268893331) (lf 10268893331)) (node (lf 11215841098488869093392) (lf 123156577386536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (lf 14899937430) (lf 7449960495))) (node (node (node (lf 172037) (lf 16980484285) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 57349) (lf 56628003282983) (lf 56628003282983)) (lf 1153024871049330848) (lf 6376087631)) (node (node (lf 1319057) (lf 3408153) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 10330428900450345582600) (lf 3211583) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 136351522422836) (lf 3959840787) (lf 3959840787)) (lf 53331750412361) (lf 59930565189709)) (node (node (lf 10805829783) (lf 3473761) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 52233044189259) (lf 1974385))) (node (node (node (lf 79790579942186610048679940) (lf 17249050865) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 589829) (lf 26940786663461) (lf 26940786663461)) (lf 46734143692867) (lf 1585320401457348688)) (node (node (lf 84672462880915) (lf 3326241) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 131407277777063)) (node (node (lf 50031738724379) (lf 3424585) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 15435874376) (lf 103915996881045) (lf 103915996881045)) (lf 1080978823360118928) (lf 139104396091627)) (node (node (lf 123705863954585) (lf 3506535) (lf 123705863954585) (lf 123705863954585)) (lf 12685107381) (lf 999920078253801626) (lf 132507057856689))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 16643981317) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 1946378261) (lf 3293521) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 128657491050586) (lf 31339638497305) (lf 31339638497305)) (lf 12544200348022960848916) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 3342703) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 68725718556749) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 138554170359994) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 12685090977) (lf 139103053717709)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453641) (lf 1876069)) (node (node (lf 10671546515) (lf 3227961) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 131952670539816) (lf 11879702697) (lf 11879702697)) (lf 14027448519) (lf 13355938164155175485482)) (node (node (lf 8117414157133615939732) (lf 3244381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 136355146301546) (lf 136901614280873) (lf 136901614280873)) (lf 15101272277) (lf 132507192090855))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (node (lf 10847144907794593103878) (lf 139269) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5570601027) (lf 123710025195727)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 11274616849) (lf 7315234859) (lf 7315234859)) (lf 12175328519692063694914) (lf 127558718357668)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579221) (lf 119859250413626) (lf 31339638579221) (lf 31339638579221)) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 12819095707) (lf 3228003) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 52232909905995) (lf 1657386792662171728))) (node (node (node (lf 237585) (lf 17249018081) (lf 237585) (lf 237585)) (node (lf 31339370061861) (lf 14630469637) (lf 31339370061861) (lf 31339370061861)) (lf 55531042021443) (lf 1585320401323032608)) (node (node (lf 46731190509587) (lf 3457315) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 15435874321) (lf 15906218149) (lf 15906218149)) (lf 7315497035) (lf 130857454854310)) (node (node (lf 10404368998033204142098) (lf 3162443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101167217803412) (lf 16912449608) (lf 101167217803412) (lf 101167217803412)) (lf 5704933395) (lf 130307900350669)) (node (node (lf 15100813469) (lf 3441003) (lf 15100813469) (lf 15100813469)) (lf 103916399665325) (lf 68725987057755) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 139271) (lf 128105521225897) (lf 128105521225897)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 123155503644696) (lf 12819243183) (lf 12819243183)) (lf 15906480325) (lf 1117020816129425576)) (node (node (lf 4093911069) (lf 3227987) (lf 4093911069) (lf 4093911069)) (node (lf 1405189058262892568) (lf 125359358771296) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 119311307415701) (lf 1957999)) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (lf 12819325087) (lf 105181121517887267174711324) (lf 25233924152)))) (node (node (node (node (lf 1335431) (lf 208915598770236) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248526497) (lf 9298167940976811344028)) (node (node (lf 1695919) (lf 3195157) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 15435874311) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 31338296188951) (lf 3440955) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 12080185396) (lf 132503030833321) (lf 132503030833321)) (lf 14966972619) (lf 15906726059)) (node (node (lf 6375612447) (lf 3211615) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 138555109113976) (lf 16711622809) (lf 16711622809)) (lf 15101272217) (lf 132507192058031))) (node (node (node (lf 188423) (lf 770110) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 10200743941) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 14967070927)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 119309428007061) (lf 3293509) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638464533) (lf 128655343566906) (lf 31339638464533) (lf 31339638464533)) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 12765570287955625000986) (lf 1657386792661942320))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (node (lf 10920724719606218145828) (lf 15301640197) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 16107044881) (lf 3288719403) (lf 3288719403)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 3293515) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416508055) (lf 126458065109076) (lf 12416508055) (lf 12416508055)) (lf 1744981) (lf 139104396091621)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 16980091061) (lf 51133398294557) (lf 8892402629997261095088))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 10201653272) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 5436465227) (lf 61030211084387)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 12416622745) (lf 136354475212896) (lf 12416622745) (lf 12416622745)) (lf 118761551593620) (lf 62129856897103)) (node (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (lf 12819325087) (lf 139103322218715) (lf 136904835801273))))) (node (node (node (node (node (lf 155655) (lf 1153058409375531192) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819308721) (lf 139103053766861)) (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 12482723847) (lf 58827831877675) (lf 58827831877675)) (lf 13893165251) (lf 6778806307)) (node (node (lf 1252013892092182534) (lf 3391797) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1450033) (lf 11274879016) (lf 1450033) (lf 1450033)) (lf 6375989323) (lf 59930564976683)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 136354743648356) (lf 12416524441) (lf 12416524441)) (lf 14564253847) (lf 61030076833871))) (node (node (node (lf 873787397950718084) (lf 17249050845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 1153025970829459616) (lf 6510338139)) (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 16107233392) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 50032947060803) (lf 1603340847750348836)) (node (node (lf 10330428900450345598996) (lf 3277117) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 126455917625396) (lf 3557187619) (lf 3557187619)) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 6375596055) (lf 3375457) (lf 6375596055) (lf 6375596055)) (lf 34638576115755) (lf 136904298930329) (lf 1080995317913600174))) (node (node (node (lf 1368199) (lf 141304224751841) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 12080685108) (lf 15503581351) (lf 15503581351)) (lf 111063963566275) (lf 53332690051105)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 14228267092) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 7969822190145161576584) (lf 3342663) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 14630469704) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132506252353743) (lf 110016824881924623630434348)) (node (node (lf 10625473221738958618640) (lf 3408231) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 14967087323) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 3293443) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 15704563818) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 123709890961617)) (node (node (lf 86321931657363) (lf 3424553) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 3178833) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954029718) (lf 123159932829786) (lf 104465954029718) (lf 104465954029718)) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 6644097059) (lf 3211631) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 53332555767837) (lf 811059)))) (node (node (node (node (lf 548883) (lf 1925339) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (lf 17248542897) (lf 123709890928797)) (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 14227767303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035941177349128326) (lf 7181459523)) (node (node (lf 10671562903) (lf 3522869) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126800) (lf 125355600674856) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 3539291) (lf 12684861589) (lf 12684861589)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (lf 14497136790) (lf 7449927759))) (node (node (node (lf 303109) (lf 16980353213) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 1105925) (lf 56628003266595) (lf 56628003266595)) (lf 1597507) (lf 6376087583)) (node (node (lf 1450129) (lf 3424537) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 16912539772) (lf 3288703019) (lf 3288703019)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 88520954929301) (lf 3277119) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 62127843434569) (lf 59930565189677)) (node (node (lf 12819112095) (lf 3490145) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 52233044189211) (lf 62129856946257))) (node (node (node (lf 79791760533807327459983364) (lf 17249050849) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1089608) (lf 22542605918217) (lf 22542605918217)) (lf 55530236715075) (lf 1585320401457348640)) (node (node (lf 1220629) (lf 3359011) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 128108608413863)) (node (node (lf 50031738740763) (lf 3457353) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 15704342600) (lf 846777897163456660) (lf 846777897163456660)) (lf 1080987069898653840) (lf 132507057873101)) (node (node (lf 15100813471) (lf 3539303) (lf 15100813471) (lf 15100813471)) (lf 12685107373) (lf 1810525) (lf 141303419347153))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 16644087928) (lf 101716705222821) (lf 101716705222821)) (lf 954875284410613892) (lf 141302345474209)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 10201137176) (lf 7449600047) (lf 7449600047)) (lf 14832771277) (lf 136905372803241)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119913) (lf 131956025983066) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545656852) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3375473) (lf 11476967587) (lf 11476967587)) (lf 1432179320012783646) (lf 68725718556701) (lf 3080313)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 17248526521) (lf 139103053717661)) (node (node (lf 1695879) (lf 3391763) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 15033171975) (lf 129204361732267) (lf 129204361732267)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 1237139) (lf 3277113) (lf 1237139) (lf 1237139)) (node (lf 132503030849705) (lf 136350717116456) (lf 132503030849705) (lf 132503030849705)) (lf 14966989007) (lf 16040960235)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 138554169589866) (lf 136901614280857) (lf 136901614280857)) (lf 16711885013) (lf 132507192090831))) (node (node (node (lf 1351813) (lf 7449862207) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 1187845) (lf 11342766243) (lf 11342766243)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 113813212455107) (lf 129757741613220)) (node (node (lf 119307280507017) (lf 3178821) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661834789) (lf 123157785346106) (lf 33538661834789) (lf 33538661834789)) (lf 62128917192781) (lf 62129722662989)) (node (node (lf 14966579355) (lf 3309923) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 52232909905947) (lf 1657386792662171696))) (node (node (node (lf 368657) (lf 17248952545) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 14630821978) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 123710025212121)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 15436226662) (lf 15906349229) (lf 15906349229)) (lf 5436448837) (lf 127558852591782)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366241058964) (lf 119860995244116) (lf 103366241058964) (lf 103366241058964)) (lf 6107586627) (lf 130307900350637)) (node (node (lf 15100813465) (lf 3457387) (lf 15100813465) (lf 15100813465)) (lf 103916399665309) (lf 53332555816989) (lf 132506789224625))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964839556) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 15906611405) (lf 1117024664621465768)) (node (node (lf 6241394717) (lf 3277139) (lf 6241394717) (lf 6241394717)) (node (lf 1405189058262794264) (lf 126458870415456) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 121510330671253) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 1564847) (lf 105181121531399715324264476) (lf 25233924152)))) (node (node (node (node (lf 1597575) (lf 208915598639164) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12416589985) (lf 9298167940976811278492)) (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 15436144742) (lf 129204361715875) (lf 129204361715875)) (lf 1477220814650114056) (lf 1603340847750594628)) (node (node (lf 18143619751945) (lf 3473723) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686381) (lf 116560312827956) (lf 16174686381) (lf 16174686381)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 3244383) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 16711884953) (lf 131407411994831))) (node (node (node (lf 319495) (lf 7382745150) (lf 319495) (lf 319495)) (node (lf 15503532199) (lf 10201636888) (lf 15503532199) (lf 15503532199)) (lf 6644392003) (lf 14967070879)) (node (node (lf 5570224147) (lf 3440925) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 12483436602) (lf 7315234853) (lf 7315234853)) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 3342661) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 131953878499386) (lf 33538661720085) (lf 33538661720085)) (lf 101553901350691461298487312) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 12765570287955624935450) (lf 1657386792527724592))) (node (node (node (lf 630813) (lf 3195139) (lf 630813) (lf 630813)) (node (lf 10920688686960707141640) (lf 15301910628) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926090784102505085681668) (lf 123710025179345)) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819161239) (lf 128657088397396) (lf 12819161239) (lf 12819161239)) (lf 51132995625029) (lf 132507057823949)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 68725718605901) (lf 9445818464107209818288))) (node (node (node (lf 253959) (lf 3178765) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 11274616839) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 9445746396616225063072)) (node (node (lf 7822230218758660702340) (lf 3211569) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 136349643374616) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 61030211084363)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (lf 120960574849172) (lf 62129856897071)) (node (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (lf 12819341497) (lf 123709890977949) (lf 140754200363224))))))
set_option maxRecDepth 524288 in
private def p2472424 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xc40168c9499cb0f341a84895806200ac31286490b2611e4672486b811621ac44a4cd9877e0eba661c5390ca532064e28a2b129128be4c2890f069104760818a2f023a336468b8a4d0b3629641b58031005620046408a4506da290464c8cc299030dac4008d17149a165c528859b14b2046c018802d005634542b7897d10da252c251853914d21bbc3718c809987298437786ed14d2297429c8cff1986128a68bc36b1005336668b859b0b2e29645288cd91499347e1f48ca099b300c4016884910a629c453485e50a7233642b74d1992fa28844d44d17806200b442a884910a629645388a691a2e29442f2856f12fa21b44d4864f0c4a163268bc03100562f9c2c7862508f2293429c849f0ca6307666b894c945f040c517859b0b2e29645288d1907d2345c4c18873121a0e146758ca1183a292268bc031005a345a68ec90712fa0d1468dc7e90ad534662cd8a590b2e29445268031005a00ac68c8d150ade25f4436894b107a1894324849b08f2164a68cc031005a00ac09688ad10da25f468bc56f1a2b17942e88a7110162952517ca2f18213066220848e945f040c018802d005628bc2cd859714b22944526884910a629c468a8a68945f345c1f48103006200bc016802b10aa21244298a5914e229a45178a510bca15bc4be897f10da21bc45688e5144604b440f881b03820ee439a8a5d070a201421186ed060e09945204a2f90a629a44248a7110aa296451b8a2f006200ac5f3858f0c4a11e42908a4d0a72126c4a6886f135619342e785d50af22954220863f091e027c1238c189a2f040c018802d00562154424885314b229c45348c790b2e29445268d158bca14e42b7897d10da252c4d4849b0c9a11e4312859298f300c4016802b149a14e463c8a510bca15bc4be886d129626a424d864d08f218942c84d13949a344629c84a29a1f0dfc40248ed8ebe01da43ac87511d934363a587dc9a171e3c41c48e79422239a684c3491a0f33dc40f4d05989e2fc2681c62910813406390881c99ff00c40178c2699fb089c1304cfb8ec61d940c4807699f31d7c3f14cbf8ec632fa67bcba7121133d65d3897e99e71dec678c6810d8133be34086c499db1a043bd86c299d70fc41b14ce9847e1b52673ccc111c9339624d8a4c99c7189c670c77b1071337e017802d005604b41a48cdd998e22b266dc2ff013d33664bf865519af21bc4d54cd59306207c4398a2699a71b8c3ff4cd18c52333e3298ccd8a0620e2665c3911005332609688b310e628543f94cc79442241a662c6330b19330e4a58cc1944226ea65fc76500ed32f650a8cbb936222ca364c7850d9132e63f88cb790de283a45bca19116d32d641e850f107532ce0458155111a22e650d88b899631cd45f74c0f981e128a657c4b7088d32b61f4883c99571e0441c4ca987ba0de42134ca7864210aa652c7831075328e236807699430dfc1b148e990e223a264fc7eb120a28ac4fe4c9d88ce15e264dc76900ed32663738c978736200264ac5e50add324e3c78c918c5220e2647c1ef0549323631288389917207c644ca0d190f288450f4c858b3621543ff4c838b2e2012640c385145e00a45fd8c7305fe092401081ed06a20d541ed840501fa31fe2cb880298fb241c43688e504c131ee11f8364980700c40168c0298f331a45f34c778722200263ac627107931ce1bc836298e300bc0158c6f98020982611cc2311d131b631f859298d71634634c6251079319e190842c921f21d44874c6587360c8413f4c638b362fda630c86d18bf28343f94c5d87be01da62dc02f005a31663fa8a0d1442241c1a24c578ad63156439898298a721244014c518d46313e2b58c4d937e27dc4c04c4b868a31264c18c4793622432622c94b188728844be4c41872a201261fc3450d4630f65e2890a98771a2461cc7850d8130de3bd883a986b1b04619cbf3141530c65e887f4985f1ef4616ca0f142227ca615c5d5103d30a623f86c0984f1a043514c25929e308e4fb8a1291c328244704c219092307e1c28800983b30545224c1b875a246643b8918983328dc517838506ce0fe41fb809e982f28dc51783fd07f6027a60ac325182700bc016834498230e144014c01980223a2607c8eb12a321cc4a84c0d8eea20ea605c3911813214c400494594122512603c6890fd530161bc8bfc980715442b54c0190e2284c3fa4bff8fea2f3e5e7890697fb0f742164bfb86fe0d925fcc6e317ef21443ff48f593d223d25fac325077e0d025f9ca2b13892fc622d86a297df1a043504bed88da15d41ab83db17d70f6403b4be98aa21faa5f3c5970b192f9616e828c97c7255450c893697c31ad435984f50ec201da5efc6b50d6613d42374bd58a462f525eec6830e461c3a5edc6830e561c325ecca1d17af28ac4e84bd58606027a5e9c6830e292f464dd8bcf944228325e6caf501ba2c8a5e5c9f713952eb65d680129793033c2b44bc783ea1ada5e2c871137d2f0e42f8012976b004c1018bb48c0f181c03b4bc1911a2efe0318bbd90c222025ddc7770d852ee642e80d710b7216c0094bb780262ed6031885b143221fa5d9c88b1432259a3adc6c516ed1d663ad875900ed2ec622d8b48975f13042234bad8116217c50d888c975722340454ba990362e9e4378a22974b27f45158a0a9747044c2c74ba1847e1b5a5cfc0f70af9) (ReplayFast.packedGroup 6 0x384606e8e0f9b0e1fd2705c0ad01560dac1b88e0a9c1b196c6028e049c172acc704c113028d381e0328a3b0226045c07e4c05815e02b46024e0580d2019431186330c4120ce419842899af335c5074e038772207a700c38b156537fe10083489bfb0dcc3fa4dfb88b6159a6fcc7750fb937de1dc83409beb0e2405780ab1ac937ce43889bf17e137c669a8bf09bdf0e544004ded8386194a6f5c6831bd334d4350487f80c612c44aa887e9bcf0dac6b24ba58fd62e943fa4de58fde2b8a6f1c2450db5378612286d69bbf213c5674ddd95be376e3bc883893771fcc506886d13761a826ecc6830d41375e6c6845b189d21be43789bd0d41375667a88209a672e9c6d9487787122ada126cd3315c609341cd8391156e080455d424d95b621dc4368d3315c627c4126880110aa2b3c6ea885315bd375639187790f6a14e4561424d95b607d4341887710da271c6998ae31baa2adc1008abb0d2a02bc056806900ce1fe4216842b07ba2b9c3b9824d0dc62b7c6bfc7791b3109366998ae30ff221dc43689f1138e2b6c05880af0122023c1268d7f15bd093656b872b156e1a0c3bb86c3049a1eda6eac0af015609dc14082270dde1b9c56f8bbb15ad2e9e5d389bc9ba70dfc1a84dd18a721ed26e7c5390f7d367605780ab1b3934ce69988769b9b02bc055823f04ed372e1bc842c9b93173c2bf4dc788b21a7a6e2c4af0b85370e39588209b7f2b3c6ddc5e5103521de43b8ab7040236fc6dd4dc1909620d26dfc379157536ee43b8ab704022aec50f81f515b636ec573872b1b5e20726dec5530aaa2eda6ddc877156e080455d81f51b730f741a84db78d061cb422e869e9b6b033c1aa4db38e5620726d8ca77146e028406980db176d36be1dc83509b5b1a0c391869e9b571c8c56f487790ee2b5c0fa80af015608fc1c082769b3f0fa41b4485f9436217a5e1c53917831de43da486190c211545e149079782022a43bcadb0d06367c56f87230eee26ec0fa80af01561a7c6d58ae30fde282c507887710de27144f986c30f6e089c0ee82b704ee241c1bd8aba9b572b0c22d897d8b2e2b1a483c24b12fa241c53b8a37015e02ac05087ef1416283c43b886f138a27cc36186c10f6a1edc113843109ae124413b836b1b56218442f88811272004c031845f065203542aa834302fa15a26d5c2df14ee237c1184da98e2a1c3c26a84b09b4b0e541404da381b20d0a6cfc1f515b61a0c05780ab1b3e2b8c6d1836b04ee089c6d286c31b4f271443b8a0b0fdd36963c28ada9b472b6c34181f51b3e2b8c05780ab0fea282c43b89c5070209dc1138da18f0a1b0a6cfc0af01561bbc6cec3890501366e43f80629b330fa441d4d97815e02b41b58d9587e2108a6c9cd85103d2ea65d48a0e9b2303742b44d8f86e62ada6c6c45b0d3d21761b887f290b7217442d4d8b87d20ee42144d89975225fa6c3ca1518aa15a26c2ccb91445360e40d8d819a66287a6bfc7ab0fbd35f606e83429af7116c6bcc69f1aef2ea44de4d7588b635ce34f8d71989a159a6b7c08b0f26224c4d189ea9adb0a1c14585bd0b7605340a884af09562eda6b5cc3d0d41255650c895488eb110c27384749ad307b41ae835499f3152467c4d678702359611f827e98bb0f8462e4d6389e213b43584d618f3a090c36a4d5f87020d826aec1d50c2619e2692c48d1a49356e279846e9ab3122c36985930f3a1e6c08c809e9aaf166c5ba4d558b362d226a9c4f308e935463ce87e09a9f02b40588acf0b3619f26a6c36d1a97012c0964d499016351e3138b709a8b06b40dc84288c0f182430349d19042287443b89d113fa1c342da87ea9a870f741a94c7998f2241a6a0c5990b1d34fe31c86749a7b189469dc775107134e630585789a6f0c842124d3597a21fba699c86d1a6328343f74d2f846e0d92696ccb70fdd253e4fb894e9a571224694cc0d0db5349e4a7887114261fba692c79b0da5348e11386da9a3f09141b24d1d94ca1cac52e4d139886283260bc3971005041e5368c17020e344a68bcc430add344e02d8a3d0b3e345a1bac22706c9041e60b8a6d020e0dac0818031005e00b401588551092214c52c8a7114d233ac5248325077e0d1c483886d1296344a083cc1700b60004516810706ea228c50c89109a13167c4024c1794da305c02d8a3d0b3e347c4014c799442239260bca6d18f2291402d8a3d0206167c68f8c1710aa296260bcc1714a2347453885e51a120efc6758a489a3b305c5288d1d10da252c018802b108a344c5344d1d806200bc0168d1c982f00c40158be70b1e11e42908a4d093e252c4368907182a292460b83629a1300bc0168d089a3f016c1c58a3c98f3016c51e83970b3e200c08188551092214c52c8a7114d2347c63c4c7197e626e2630ca6119fe2972497c08b07de22444f4892e823b086437586b280b7040c08e8a6d00b60dc46308907182a292467583f107020da4520822718e122562438469195d016e08e8a6d02062914639837906ca0fa402d8373148208fc53087ef141a21b44dd883b19fe1dec3c28a5d14d2299410c86eb10e71d2c359405b823a29b40818a4518e60fa402d8a35005a00ac0008a2d0fe6284c50a887110e6253c459883d025a069c44a81090392228c50c88c4999b14046664d21871a329a633c38d18cd345618a84229a2300c40158d10992b)) (q (ReplayFast.packedGroup 6 0x28444de48339062202c41948af942222ba6c7c85319a5353e4298cca906720cc57186571b1e190c42a8d4e9d031fa42b44d8f95ce20cc571865700ca01a42e78acf0c46165c5f38d8f0b15386e3408e1a9b1f165c1c2880310a62b7c4028e31156611e408b8d8f15be11e456b8e0d15a61bb47404e0d8e6a33cc706881a9d032b7c0328a3b14f202443798c190afa3a0407d4d8f8dbe1b9c5618ad3156e14e439a804b103612844a6ca23116728444a6483390661fbc459836b15ce3a5456f8831015e02b403280690b9e28345108a1f103e0ee46c786231d4610b26c7ca0d1442287c40f83b910361c841b580b1015e02b421183e907e220ec55f87751c7a1f7455d8ea506a62b5c07b86e51b1e2aca459c7f315ce173c5068a21143e207c1dc8ea1106201940348ea30c4622cc56b8ea5157638f44098abe9d4b02bc056837908460fa441d87851d1522ce2e78a0d1442287c40f83b910361c8450a89b111663a5456f8657016202bc0568ea5157e38f455d837908460d4c1f480cf0ae603dc41d858d15661dd40818ac302521f7402586e5156d3a9640988309d473a545074ea195ce3a5456f80b1015e02b42e787f3141a288450f881b103e1c841dc87df0eea399a74fc1750c9d3a762d4858a9b17362c41d4e9b87e210a274cc6810e6a363274ac8310b9e20cc74a8ae69d2f1cd440d4e958fde28345108a1f1c963a2e4078ada9cf7012c55b4e6f88b615ba72dca211cdd20ce40588318cae02c4056806500d2396c418861b1cf61882418ce8b15c620c43068acf10662b2a749c0b1015e1dd43c287df0e9a2b6a745ce8b1cb63042720c0af015a0fa47204e8b909220c672d8657016202b403280690c3e19f4745883115a6396c03280690c3e195c05880ad0cfa215c56f8ae70b9e3a4639a8d829d1f02c405787210e561f743ca8ada9d1721545714e8384721b52507c85715bd20c672d883100ca01a430f86571d06173c32b8a0f15c602c4056867d15ce162c04780670122215c56f87a91d16009422287ef1cc6283456d8a211022287c151881b1d1b1c8438f4e8b94f202442474c8b8772322a507cae3016202b433e8ae70b1616342458a0f1d162aea507c0b1015a19f47468a231422283c70587f29d1b38f455f885715be20447258ada9d1728ec53c8379022e009c122821306c23a2620283509d0702c405688550cf93a060478a7901222b5c247877b004a0dfc40286ed1076092473ac3e906c139ce36f86d49cdf287c40d4e57909a2b7a418c8311585377e1b58148906339bc73988311596173c6ef8ae30c4e395a739ce6f15c639d472d8acb0cae02c405685cf0cfa2b3c7298adf1586189c7024e53816202bc7294e6f9cb62b2c32b80b1015a39cc56f880915b63a0436f8ad70eee3a0c7374e878f7a3a164fb89f49d07211c33e4e8190122b6c7398adf1cb62b2c3ff8847159e39fe3138dda9cfb14e424c4e758eea396c5658657016202b403280691cea186c73dc84f0cf939e62248e778fde344c2b34e758c1a39ba739c75d016202bc4228e718dd21f8a737cacf1cbb189c41c4e5b9596195c03280691cb6190c3348d4f0b2a16745638e5d0c4139b610c8c478dc21ad24c1c983188e0d0a735c3dd157539765718ab31cbe15442e78e111cb939a61f48c369ccf20ec1f484289ccb1c8c6ec4bfd815e02b41c88bfc911f223c0454c35986a1fba731cd811c95398636e86b09cbf0dc472ecc051575396e565806500d2186c72d861e9c9f393c4384e5b9cb6165c5714e5b959e20ce56186271a5a02c405780ad0b9e26ac4388839107a2b7c3ba83e9109a20ca72cc3790845395e05780ad109a2b7c43889ab1422283c3fb883d06d60fa4211483390661f7a72ac7851071394e3ae87de9ca326ac32a4e4f99ae1fda726ca150caa26be4d889ae9c971c9440d4bd997b21c3a724cc891045391e05680ab072e16944364e458e421aca720c385085538f61df881e9c5b1c843ef4ba98fe21cd45d44e0d97e628724f7ca2b13dd21b607b81488caf195c57187ef1c1a2b7c7168ae70c4a173c05880af01220234506886d143e20e440d87750e4238f43ef4e3b97521fc2706ce2d15ce195c57186250b9e383432d8e3b1c81390e1df8d929c770dac1bc8abb0fe228344368a1f103e38ec1df8abe9c8302bc056883d1c7f0fa42154e0d8cae2b8c31285cf1c1a2b3a32bc657012202342cb8385100638f632d85c70c8138ee6ed8e3990222b6a71bc64f103e38d664389a89c670e144024e31815a02ac0898e2f8716051a716c65701220234301860d0c8138ae3bb86890d8138a60678e229c4f04a4081858e9c4b044c6a04e23889215f2710c20117dd195e03480650cae171c30d4e1f8b3e2aca70ecd3b0fbd386e10086a2982f167c60b4e178e421a7a706cac31c0b21c4700ccd70fdd26fe0fa887781ba0d12438c5390c99195e7028ac70c4a173c32b865b0c662b2c2a88e0d15c6200c3ff8e1715ae332c55d8e1b10ee2b5c569868104022b0c22d8bf1137e21c44c0856d01ba380270dc6e919c22b7a4e4ca111391385e3ff85510dc61b9c36f8ac315be2adc5698e170e46202456d4e1984020d0461e8bf09c2f385c1008ccb1575385e22d8d710d4d38363198acb158e154432b8e0d1576173c7058e151c222aca70ac0ad0156384e0898383028d) (ReplayFast.packedGroup 6 0x24e0498026809301240134047808e009a04bc097004d0116022802680c724cc03140139266004a466c9331199022e4d1808a90cf268c4334989934626624b6c9a312d925764d1895c910b27a4442486993d221a2432c9e910c9256e4f4895a91f7282447d48cf9412233a431ca0910c52456504891491b7282446d48a79412229a44fca09113d21f6504887c8d27286c34948d5943623524c3ca1b13b925e650d899292af286c4ab48f1943623c246cca1b11b1227650d889c91a72864469492b943224aa477ca1911dd228e50c88a292cb28444b24899942222624bbca211d8122fe51088be818b288406249759442262248dca211235258e51589628a2328ac28848979456225a49aca2b130d05fe49a817e924724d449148b5926a22d2461c9b11185224e4d88892911326c4444497393622632271c9f709c50b0e4fb82c283d727dc0f547eb940e1faa4b8ca050fd5259650087ea92c727f43f5496194061faa349c9b30d2523ee4da869291f326dc349455b92ee156a46ac9730ab5234e4b8855a91a325e42ad48cf92ea156a288c9650a21138e4b084e29187258c27142c391f60b0a460c8f9058507ae46a81ea917f23440f5489991a607aa44bc8cf03d505fe461817e912723040bf4891917e05fa062c8970189222644c80c48117224c04548859122022a031c88900c5220e441806290d32214031401390d2004a433c86700252196432801290c7218c0094f538d062fa25f6c03917d931c63408c709ab3007c6ac4f518fe62df27a7c3711c213b363408ecc8d931a243644ed780923b5a7a6c6ed192d3c2e1c18ec89abb213c6ae430f814e0c3a188c0a70621071e05281c6839302940e440e3805a038a072c02d01c90c36053830c841300bc1044205805e0812103c02f040d042601e8108846300fc1184233807e08ca11ac03f046912060208480890b010424244838082120a230c03108c1117e018845e88cb00c423244638062118a29dc0a90a75013e015804e809b00ac026453f815214fa29ec0a90a791506054854081c300b40704f01858e3c2a762c39119c938c61c68f0097fb21245fe4df581623b126adc59f1c61343636e8d0c9833012460c4d538072356a5f2c6e71be9123e01c8d5288e701242474053807211ca021c04300a5153e058854e8a9702c42a5454d8162153207dc03501f503fe01a80fe81fb00d407e4101806a0402191c0af064501460218050855f0abc5f241d9815a07625eac04917a911be01c846e844b00dc1124249808e0922238c03908e111de01c8476844700dc111421f806e087a110c0370441087601b821c9dff02b477f4ead89ce3ab223ac03908e93d2e37688049e9331d45ac4f478ef220ea7a2c8711689301e24686da93ff28844ff8c069e8707542164f4183a210b279fc5250a2e1f8279ec7db0a321f8a4e5c3f11395275e4fb89d6943f287c3f94f2d842e0a02484ca111211274e506888d9442274a440cf310f16022c4468a1b11023cb4399873100c5287e50f8a0c9e77152433d4f3981a2049a79bc74f0ea201da445c88b01153cd616582a49e671284251843108c93cc62f58f2f878e207a796c81d10360f1c1e285e900c53cae315883c9e5303641e383429e4f05ec1a1488780c6268c4434f258fca1a7a791cd2d13e53c8639086b69e3f1c9440e4f1d8baa2d5a78dc6730fc53c663ed84f10fc127d64fa89f713593c5e2cd88029e2b11e42c54eed9dda1ed2789c1d508513c463408b5a90bf217c009493d934624f2787c30d177b018c5de88fe9277282449d4939943624e2786c72316bd3c2e0f782229e1311e43694f078baa206a50fca21143e2072782c4eb0ee13c0e3138e54976714f45d9808a9e0308646724eff835606040ec4efd9b4e1b1277dc6ef100127be1dc881c93972a445638a53070233ac0898361044e08fc5ae89cb16c608ec11b8119013e045c0138b45090e3bec2cd8b591dfa2004429884916c22d943bd881116be1a2476886c3138b27bc4e24efd8ff209a421584250316076277dc58b0c4a20143778ef999c22d8277bc26908553bce243858a93971fbc50989f713960e041b08227047e2d7477986c30d123bc277ac4c3088d3bce1c08361047e2d743c28ef190222d7a777c7b71ddb2074775cc8713e13ba61e6842291db1c843df476d8ec223b23b5c76b00ea1db2773c30d0116222c47e494194322502772c6a10d4e1a1422f4ee3847e0d82770cb651dbf20245af4edd848a0da276dc07300e21dba74fca23135617ac74f881e9db3148c3ee4ed787fa2f5276ac6170c2a01da769c6110c2601da20bc417080a0d82768c5390eee3b3e39287b49d9b1fc461986c49d970d541a8818f01f93b261fc810f06c52f7e5ef8ec780721ad2762c4f10a9535d63408d749d871bbc6f74d738aa235ca760c9ff0fd53afe22d8b469d7b08343594c45988a127a66dc04719b53aee01a80390af93ae62a88dfa9d6f33741a14eb58b2e15ea5f4c45b17d21a7c5e28a029d5f08047578e209d672aac04f4eb18d021a0c5c5488b9432222a757cc3d06813ab622184c898e31b04638869e9d5700d401c857e93cb28644f24ea9864a0d02753c567189a1a8a752c72b1035343605880af0f2a3432751c7351d4525fe508897e9d47116c750cd890acd396e3da8e5b13e13a56626869e937b))) (q (q (ReplayFast.packedGroup 6 0x20f441c8d0b1f860fa41f683eb0eea1e147d98fc50fde28345098a15198e23a44a78cbb135e3f747f6c80916253f761b78c151ca60c947ee8ebb1fda173c76a882f0c9e0c7c0e084289fbb3e2c3ae86950aba16644048f9516da2a84025888f11162eac49d8ff90a5214cc3ef8f91060e193c1328fb9838a3ee27e0ca9f0eba34943588ffd08da1f8c62e831f1daa20d2705ce0b10723ecc3ba8fdd0da62a7c36a8479091a122c7fe900320023f047e28539048a1fbc509894f09321124806c6b50d62401e16a821ca00320e43ba883d07d21de45b78b15048a286c80083831509400e3ae87d89ffb358c2a54fdd90721dd45318ad71f861d743ec87db063e3f6e76a8d6320053efe29081b10c81382e7ed8fdd1f7e1b747e08ebb064a3ecc3f78a0d198e3ff42bc8fed08da1aa4705900398ba20d27fec5cf1c0a3f127f6cfed0af53f767fe8fdd16d53ff67ed8ffd0dba401c801500b8af220d4804c46d18b9401e41e83e902260e0c2c786cf06cd3ff62ae883d07d23ff4802c3831fef044c1b14fdb8b3215747fb8ffd0dba3f6c801d0011cfe2c52800c3250d2a157441e88391f66376c1f683eb0f160dbc3f78a6915ba2a945a88afd1756222c5068a13142a012c49c8cc7129e32ec4d78ff90a663e4432781c5177e3ffe1dd81fd06813e4644e85d70c962efc09581fd1f213ff634a8b8f16d62c4456a8a9d14c22be437b8b4d06de1fbc72e804b0eba284c50a87750f1a1e2c474894f135e20f41f68bab011624e44718ff90a521f7c1838ffb84ca098c0ee82349ff319342e98f329fef1a542ae8fbf0dba3f044048b9514ca2db45898b4f1fde2bec3f78e5d1c0a012c50987810ba6253c25084a31e6610c42428941126d3fd65b98b7f1736338c5c84ff38b2e30427f8c5590aae053c5d64fef972614e45a74fed8af2033c35483431fd70ee441a4fc390723f0c6ed878517193f9641c8ddb0eea1e145958fe5164d3fa668c85669fcf2d847f2c75d0fb61b54359831f048a08727f1c9af0c993f864048b289fbf1b746ed8b7a9fbb1b747edcddb16dd3f665af8ddb16c13f5e6708b6a9fab03742e885689fa733845a84fd1973633845c84fcf8dd21aca7e6cfc716ed3f2e36f8b4c9f930e744034fc78dbe307a7e2c809169d3f0e7df877b1f8320245c94fbf90122e2a7dec6df0da53eee72e87790f0a2cac36e8b269f7307f46cd4fb788d6111a7dac9771a613ece41c87751f46376c3c28b99171e1d7436e86b10fb21b4c23685150a953ebe7d78b869f630c243de4faf90720e1440488011706376c3c28b850dc62e027d6c6a117561cb45df4fab907a20e43c5872d0e5e0ef47d4c3ed1f4f0fac4834fa586de1fca7d1c80917293e8641c8ddb0f0a2dbc1c28b6b1f3f1b8c4004f9d9072376c3c28b2b0dc62c9a7cdc151176d3e666ed8b149f2f16947c14f9590122bea7c9c89f11053e4619285d70ba6366c1dd83471d5202d41b680e29f1f0c1c0e0842a9f1b14e42504f8b815202943294f899596007c00d801d13193e1e52a8a9315922c2c5b8820106de1fcc7be8a0c89072564259443d887a13fc2b4856701ae124426b84829f0b0c944bb4f83873a200a7b8cf7102a5120e23089371282216c34684829f03071c7bfc8691195256e0e384b312b6232a7bec3251886331c4bb83451d521a1434380df01ae0eec42d8d9b0bc63dee22e85669edb1a147b64f7994f62ac457a8f7515e53dde46281c69eeb15442e8864d0c9e333444288cb038e05ac0b985bd0ad23dce4bf898a9ee322e45d54f6f94fe290455a883d07da0fac3f785d1141a2854621897512ee26bc2b485bd0b761a14343864d016e13f45d64f6d8d0e2eb27b5c64f19a2178c4834d499a922df27b4cb7d0baa2dc27b3ca6d16fa2aa45708b9915fe193c32681c503863d9629b8531120d3d8e6448db29ec303e41ed83529ebf0dcc02582649ebb06c40ec4f5b8eda01dc7acc46d0d6d3d5e17e830103e53d5612186da9e03148428e84469d8f0124022858e9d832bf457c8ed115dd36863448da0955f2de42ea8b6c95571ddc3864aa79d621cac34f49a393ba268c551c6830d3d2a065408b930e562e1254fc0371d8d2a6e29c804b09411b2e2928641013206ec3d486cb0b1d2a5601b803506a92a460558042951b010c0a44a818e4a1cd45c14a05940a2a0440d4a898afa06442bc4a85822e0d8a540c81d077e2c8c2ea8b2094fb38f440d8735164929e61df873514772864519ccf7103928ae022804706cd288603981629437012402386da940f07bc5034a1984022fd2508c35506a60b4c10f4a0988e215e2502ca05103513162628446940f0b1c10e4a05966e175459a4a0383fe2fba013ca6b004d27f652989fc93ef29cc4fb49e994de27a24eeca6713b926de52789b6936b291c4da49b3947e26ca4d8ca631361268e52f89a29333290c4cc49939496264a4c6ca571319027e51d809e926728ec4994a01806e3c02021c033008501460198050809f028c027404d81460132027c03b009d013601d804c813f28cc04f401f803e027a00ec01d013d006e00d809e804f2a9c01349fd9522009a4fbcaaf004d27a6555802693bb2a8c01349b7951a009a4daca85004d26ce53e802693632a7c01349a39536009a4ccca81004d264e5448026931b2a54013493394f2009a04ac095004d) (ReplayFast.packedGroup 6 0x40ac608859f1ef220244d589a915f625944ba87090b7540ae2e88551064a0db406e8d9112f6261449a890f0b7a0e941a1502986da312e06e8c4b1b213dbe41c8c1f1dbe1bec3c28f6f1fb1409e2a9855510b540862f18fdca033167c7c1500390e22bf26fdc5510ba237ea7a2cf4516c13dbe3718b5c91a70c9458c8b091616189c4698b1710721dd47b78b0f10122c4c72a8ddb16222c547e2c6dd1a4a3ff48014f6f8c4e15447b74dc58226050a469cb0b0c4e234c7f64acb81ba2ba2469ce551622376c58a88bf8dc6307a119cacb04662a5c5bf8a59159a2c345b38b75164608041928ff316fa0dbc3f88a0d1426330466388e91d520ef41dd880916f21a0c61c8fc10d4218b431785990e5a2bd45a488831b363d7c80c82df111508ce5658233164a2cbc5908fe10c4e2c0c4698b2d0fde1a0c55c8a83148a15745068a13198223a46ed883d10720fa41f683eb0f16223c045893b12063714008832b03f20a2c45f86a10d46089c396872f06c2117c18783831ebe2baa6e2c9751f321fa419683a91b8a218a7ccd01112ee33462ac886291a7189c7ce8fc284672b2c11988d31f3233445c48f9190122e0a668d02104020dbc19287f1141a331c1a08a15135e32ec50988e9107a0fa41f683eb074a3f145b9902515ca2ab41b7832506820ee460a855d0b322c045aa804b1ebe0c1c21481c119a2194c3278bab111614cc7c85025998e0d1406789750af63f042e787e50b793f16100836f198e0d041dc8345204a16647c58fc51f2a012c7af80d104c20c1c01f842903823344095888f114e0422812ccc7068a033c4ba857b1f82173c3f285bd2039408e3a3806313c540863138b73203b20245b64faf8096223c25084a3128a3eae21884849f333eac669cff31f45234e1198fed163108ce56588d3161e2c2c3138233162e165c72a8b1119a63e62119ca7f14822ad47818e5d0fde3ebc3c688e10466283480cc683064a25dc808855910c607ec7f2c28b117d3ebe3138e5d0f1a1e2c44783ed1079234e56588d316e62e243138a7115ca2ab461c8fab9fe62e7261cc2010d060dbc3f88a0d1982331c3508fab1d51234e19288d31f5e18943138b6916e21a0c10085970b16200c23c836b1f82271c4f88c3916d6334c5a38b6f0e462f0a7e1c5970ffd3ebe4698faf1bb63f0c472883920321e2c41e83eb07da0804341901d12162f14350872f1fc9407e56a8a9d120d407680c883d07d60fb475483bb1fcb3fcc7f2501b863e1f7a7f2caa915c22d4c7f2808b0096240c18782649f87234c7d782011bb61a0c1928cc1198e25dc351843520320d1405d8fc2a0330dac1b68c7f1fcb2bfc2cc8113202e163c2908f0b0c813f0e100868319821a8c01886a10e5e1cb43908cc70df60c941d08fc11d52165c2cc83b9077a29bc5718aa915c22e6441a88830c2e3b54431831f03b6088416c82ab01320fdc0ec842891a70c942ae836f1f86189c5b48a5515921a0c10087f1141a330466389770d421a8c1a0834501761cb43978435077a234c6cd4fc386de0c942ae87f1141a282c6608cc7107a20e41f683eb0f0a1e2c7e18b6915262b245a38683040222144b186a3068a02ec227855a9f870fa41b787f1141a331c60a8a15135e284c4a7897519820c948088fe51f862d2a7f2c36f064a1a0c10086a106821c8437f83b9074a20d42e785be9f873e2c2ae8a9910d624fc4a384851f86401457b4fc39f16012c7e1849f0a6611927e0ccc1198e1a8c71483449c17033c2be4acb9fe6382c3128acb16fe2c345b38b23101218b43178b79064a2df41b78acf159a296454b86950fe228345098cc720223a144a781eb16ee3f947e08b7a9fcb2df45a48acd14b22a5c2ae877910760fac445886b126e251c242901715ea012c7f2849f0a6a119280bc599202b044c2c64acb9c1618947f986270c5618a45858b2116e62dc4565880916da0dbc5648a9314aa1a542ae8b470fe628345098a15198e3a144a78bcb197640545b5901716de3f0636e8fc0a02f14e43bc8fe4a02b331c1928ac9152629543c286891b421b044bb822d045611e423e888f10c602fc05d858b068a1664127812915e5404e50681eb14254046347900f8aae25da7fcc1c70ca93f96192836f0f7a1ed418583090e4e222c49b8d9b1e660ef412b834083d72f2c192868912ee15642ab8fdf0d861e244478863051607dc0f54fdf845a08ac5d64fc38ca63fe40e1888b126d3ece2cc85789c17382c5bf880916f23ecc7dcce5516ed3ece7ef8acf1bb63f045bd4e0b9fe6382c5978aad15ca2c645ce836f1f662e443f88a0d1426285466388e9129e32ec4d7883d1072342c1f483ed07d61dd43bd878511162eac5cd8b970e9629c45728b730d2a15745aa8fb91f7740145804fb9926e0dbc0258ff90a5214cc3ef8f91060e193c7dc8f5e9f672dcc2ae8fb315ce20e43ba86d30daa2d5423c848d0916089c12382451ffa27dc3f7801b14263c2c474894f1602012c25082630a720c1c3f08b9a9f6729c45728aad0d2a1b743f88b9b16aa284c50a8e050a72253c4d785d70ca6397441e87830f020fb444588c5126e071c0258ff89c17382c590880916523eec7f24e0b9c163ecc7e14fdb8ba63f727e1c6bb10723f0c3ba875d1ca61f643ed831f153e3f6a7d9cfb31c15400608980fa9fbb14cc3264fb38d76)) (q (ReplayFast.packedGroup 6 0x2ab43c287790f1a222c04588fd11c62d54187823520cf012c13140c596322e745b2836f0fe228346638fd9142a26bc5098bcb11d2223448d85ab14e22b94556832510760fac5d5888b0116405c47e88e3160203141a0834303ee034406c906110be2efc254868f12ee1c3421d84e10e4e136c360830f0caa08d4821c11f04c503165b2901716022b94556883b07d62eac1f48b19173a331c7ec888d06de29c419283bd074a0e8c5df80c5068a03448298f9d0d1e410a062c325067e414c4468a7114e62b945568f9d0fca1a3c3449043172202cc06281030b263b7424580489f3b1c3c26a87149a47348c1304c3996322e7461c8f9d1711401e35a86b103da401a7cecb1906de1fc441e83eb07da20e45068cc71fb228544d78a13129e23a4742891b0b562b94556832520be3e741a0834303ee033c8339059172e41845d58d0b0f022e4482d8b9aa0c322e4478828f076602dc0aa505996ca29c45728aad0b561e2c82c8bab111618145df88c520c1419e41e83eb07da20e45728aad02d205ec0b6817320b20ecc328828f199a23c45d54f9d907a0fac1f683b9077a3e7282fcb1903ea414c3ba8ae5155a376c3c2878b17362e4444586dd11fa1b54187822704b93e7641e83e910723e7468587810f162e445cd8b9720b71d2c82a4f9d96ca29c45728aad0b562eac4458bbf118a416c8328b9720be1adc390874b1f3a2e6c0e0853708520c1c3df50658eea29cc6ed878520b22e6c5c880ef0dba1b5435a824508d6011a831c7570d6d416e5b285ab20b641862bf905f88923e745aa81c70a66417602584a2a0b71814829905995ce29cc6ed878517362e4482bc76d20ab1b743594c39973a29c45728aad1872414e4078b96a0a31a0c396870e9f5b1a0c3c68faca09f071c3284ddd8ea61d746ee8adaa09b0804825cbff1d5141266ed8b98a08b080435350418466202c7f98b64a07b20e460f86e90dbe3f865cd877b17213e765388ae50c9e194c26c8063133617d2659c2e91965234e1b5836d1006167c57842338466234c5978f9d165a1fbc58f8b23164217442a88627141a25d42de85bb107a20e41d4897710121c245944f9d96462c843138c1f1f3a3f8261fc6e9163a21c459548d38466234c5bf8b0d187e2df41b78bff16b22c345b3836f0aa240f48208e0f16ce18bc3168b59161a0dbc2a880d72089411e317862d2022410a822cacd14b22a5c19287f3141a310c4bb8567086e3dbc821c69110be40fc5d5504196b22d9c586903d1fb20dbc5668a59152e0c948208343077a3e9a820cb5916ce2c3481e8fd906de2b3452c8a9701be3e9e2a887f3141a310c4ba85670b7a16ec41e8839029e13442848fa6a07b2c347ec8acd14b22a5c2ec85dd177e40f4316862f208140f65668a97107a20e440483ed07d62de43c58baa9f9b17647bd4d558f2a1b4a61fc23311a62d645b38551161a2dfc1929033187e40f45ba901915ea03747e68905121a258c62a8cbb0ad611244048b790d122ddc36f87ff0d6a1ac46aa875d05aa012c5bd821d02521de40f681031b3e20ea7e6c551064a20245bc90430ad225ec4b186891f99410e1928343077a18bc31685d9159a296454b8325068a07f45df904190122eac5bc903f87d61e3441d503d961a0c9481e890512c61a0c7b7503d840240cc19283452077037481cd01915e940ce1b5836d1006167c57a4fa18dbe1ba47c3cb770ef62dea61fcb7f187e3dbe4048b78987f39545bb8c1f1bb61b8c5bd48d38466234c61f836f1ede189c315862916ae29545498ac916e61fcc5068a151886331c4d78fa11756223c44588c51f0e3f647ff8d910ace15a406f8bbf09ae3fe27ffc5e70bc62efa7ecc36f1f8b0c947ff4f8796ae2b245498a5506de0c942a9855510c607dc1a28ea901be03742b083bb038e2efc32a8533168d3dbe469836f1ede1fcc5068a15135e20e47ec8f8716d22dcc3ba880916da376c3c28b6f1f8a2daa7c3c36f0fe628346638cc10fda0c941008f87205f0d142b1c7e50ac61a8a7ecc83d07d60fb47c5883912ea310c19285510ba240ac7ba89770b76159c2b4864f0016020c38484d101be256a7b7c8d316ca20e47ec8f6f16b53f9e2e98bbe9fb31dd44048b5f1fb2376c3c28b5d0dba3f9a7b7ca8f158a294461c8ede987f30fc5b28b73173a189c41e902b20322c0261fc3251ede189c315862916ae29545498ac916e230fc7d08bab111e222c49c88a720322bcc1b680dd205e40cc8148d9103fa26044c2894f121e0d0c1de8d9b168e40de0258457206b14cc251503381ba0db419286470bce178c6cd83bb03fa0d24482890d12c6315465d856b1a9a40c621b8460a05f18ac31385530aaa2a4c52a885f03ee0c941b680dd068a243465d8b47009604240944fa187d620ec3c6901c9efb07dc0fe8dbc9ef3253c4584c3f8c4e0c941008c3f1ef240a48164f79987e189c323902d04022b245498a5506da03747be88ad1ef130fe3138325187e3e84816d01915e53e86100836d01ba0d144868c551d7e15ba61fc7e50402191c2b0855f1f422bcc2cf880306d630fa61ecc3d06893e86100836d068a243465d8f799a9a2d1a7b7cf6f16e23e8480e4f6f907220f41f583ed064a3dbc5b18aa915c215442e8902b1eea26ac4d4896512ea16ec3848fa29edf20e441e83eb07da0c947b785510ba2) (q (ReplayFast.packedGroup 6 0x1fcc75490411f8a0d0c5548ae103ee035c8614f7f84660fb48708f8f161a40cc7bf50eb8d0238627bfcb0d064a0efc80c8af501ba0d0c4878a291c7a20742f685ef077e0c941a1890d19762b3452c8f7f16ea1d045df88c7039235345a44f7f959a296460f8b490dd235345bd81c90e7a3dfa7c7c3eb07da16ac1df85e51c7a288c50e8a2712fe22bc4848919135e3e3c87590ed94fe290455a87ed064a420c4458bab111e244445c88a706ee03746c883470ade155485e810903be0ecc0aa81c5160e195424b8124a1d70c941a180dd20322ba27c7d0eb06da0dac2f28e3d144e26bc5128e85144625fc4de83e920323e3c57b820121422bba7c7cc1f0dd21b7c5778afd15f214e43bd87bd1f1e1952875c5e51c7a289c4d78a23121225fc1f583ed064a0efc6098ea920823f141a181f701ae037480c90e9956229ec86150e1a1c22c3458b90e78bca360471e50e187d60fb42d590e1152e29645668b7d06de1fcc872c36f064a0efc5068a0b190e331c48d8e3d103a3f647549041068613840fb80d70ac2366c441886312c622dc477868f02aa438e14783b2a1c343241b5836f06da437e86d8afea1bb193c41c864d0382140c213842b11160b3c46283e702d2071a86dc3e91fed43262f28e3d144e26bc5118cb7121225fc1f583ed064a0efc75490411f8a304c1a181f701ae1fcc5548ae12187096c841c6292105096e44590c3175508ce119825b219143667b2864ca1af1a0c59450d5a1422c72869cb2b0ef62c9a868cb290ef22caa867cf3d0a95433622d849ea1971a045f850c990162cba863c88b17563ffc86290bd1c1d431606d80d32187366c228885ea16f0ad41d94861a156258c351832b10c142ae343868510bd096e119825b10162dfa847cb770f0a2de281ec86b134a18c2743c4dd0ad523565bd877916f1096e11988d521562c6412d8b01211e2e7406e836d14e22b9455683251d0e0d0c482890d1232315485b820103ee07f45c4903d0c5618a48608bab07d60eb4174883aa1833ffc6c890bd8aa6155442f50b781ba0c941b685ab211e2e747438343121a32ec4828919121623a45728aad216e0ebc1d6883d1076068c1748629175622e485e90bf9a9a2d5285ec1a3038a191c0aa8555205142ee05e8108a16f0fa41c2836d16aa012c6a68f8f04c942464868cbb18aa242c4a78bc501ba012c22d90a11a9a192c2514e8781ba0ee4848820117123a1c1008b89216e07d42ae883b0eea42e45c8877b0f0a2e6c4398b96a1733ef42458bdea16f1ba436f90b5973630dc5c84e8787d20e1460f8425084e1ba436f830703822d545cd8b911a9a14e43bd8e87116142461b680dd064a0d144868cbb121623a41dc836d070a2d540258d4d04ca0704183842ca11f03741b68a7115ca2ab419285ab10ba283466390411f8a0d140fb909721220fb41f5908f0f16414a859c1f10545096e58c825b06de42ca12dcb190b56096c859d019173942c631290ad8b3e405212dc7f3141a331c08d8a7115ca2ab48578ea914e22b943f98a0d198e3f14556811b215e42941f583ed142a26bc8208f6b0c522eac7ff888b1b3621e4847838307d2284c4748c43064a0ee48568977084a079c183825b0ace115c02750af8fe628346638fc5208228544d781f7212e42441f683eb106e3daa856c7e50fe628346638fc5208228544d78a0b023629c45728aad064a42941f483ed07d60e8c7b586290706044c8478367044e225a855c80b0465327e1a28683193d42a6587837115d21894089859308f22c1c22d87ef141a284c6608c43129e126432285670ade1f9419e8bf0a14f421412285930c7a30e2842c245091a30e27b5d085038e3daa852c3250fe62834663834501ba035c7e29041182628544d78a1311d2246c41d883d0c5618a484f908f11162eac43c88c511fa366c45c8fff038e055432a83b50a6614dc0f1804f061e096a851c0a3014e0992850c45b0ace1f945f8509f85c60bb412e509d85d2241a84dc9770ad610dc47c508f8fe62834621908ea12f1fcc41e86290c5620ec5068cc72082246c62181f7005e0c9484b891b188607f40fb8201005e0c942f18fff1efa221c5d589770f1a1e4417488f9086e0eb419f856aa12f423484b85530ace426621b8976a12f219443188bd111e055484ac2e90769422e0fd87f3141a331c820891b064a423484a833f211542563f98a0d1886383c2b7902708ba366a849c88b1756366c7ff845d0add42463f98a0d198e41046218839107618ac31483eb211f222c4478bab1b363ffc2288863211b155406b8e0e88a3154c2288566a1170ebc65983aca113112435b50878a661262842c8c5118e222c7ff9083999a1932840cd5b156541fe2488652a0fb406457d507b88b61a9a83cc77915b541de5c28779170541d63db87b506123d92839c68304021a82838c5530d1e2592837ce85130141b64388b06a0830c941de80df06852356119904110162352835c7751ebe012c17182611756089c5df86db08b214cc23c849c9873007c00d804691ab30e4062cb19173a18a4315862506de1fc45068cc71fb2284c474832511aa0312834c34302da0eba46acb19173a0dbc5b2906b198e0d145b285ab202e2c04068905315ca2ab45b2878d20d22eac008869111aa25da835cb19173a0dbc0fb8b1920a641a680b8b0115ca) (ReplayFast.packedGroup 6 0x22cc48483eb07da0c941df8e3d1e62173c2f4836d06de126e892849aa06707f41a3449b86de2d8c5708aa914da126c067857916a60d1c22481fd04b22efc251852d1755333e57f811f15c22aa453683eb07da288c88d411f8c4a405a027c47b009e3fcc562404f87d216ac81988af11ce013c08f803d007600fc0958385038210ac1838262823f0efc1928909068603447948ea903ee3f1460988e707d60fb46678a25143a289c4eb8919135e12a441c811f220e366c1d988ef225a222a08fc83907d60fb419283bf0bd2420c327864d01162eac08f8f6511c6240c895906089530fac1f68325077e18a441b888f1756218c5df906109521cc4347870c999f0efc19289091e5228647e28c1307d60fb471e881d0bd2366c443888b13c218a441c88810f021d12027c909077e0c941a185ab199e289c4d790e9009e17ac0b9864f0c4a3fcc898404f999e289c4d78a1d123224247e2832518260fac1f6804f10fb18a48418ccd0bd23e04329404f877e242475481f7064a0d0c7e28c1311ce2214045888f1756228446588e3120621f45df906101c6071c2f480bb0caa25947b285330d120c3c0279128999f0efc4848ea903ee0c941a18fc518260fac1f68e3d1e6220742f491071b362efc43488ef118e22840e380e3000e02ec44589650c5244cc1d98921135e333a899c705051d40ce2d5891d144638f42e79115121a32ec8199133007a00ec5478129019e3ad2899c05b1c7a17a41df881d1e6216ac79c913280b700b4015805b025144ce41c83eb07da22047f9880f16bd1af61f583ed110a2eac45e86bc9e730fac1f683250c52191c4428bab19be22f44548bbf056a0ecc0aa90bb1e7140ce81990e9951e3e5c53d50338b56445448588e9120a288c71e85e9077e2074798891d07d60fb48749133206620e489a86bd1f2e28f235ece3d0bd20efc40e8f3107d60fb41928bbf110207f415a874105760ecc0aa80c3001a003c4b186930d7a097289ad01915e144ce1f583ed0c522eac8998bbf0e66203c83e5133a03228f2898d0ad15e144565118e3d0b9e0efc1928c130686445c0678eb5151d11ee88a8a23196e11ec897c7f315c111ee88a8a231212289c4d78a1d123228944eb8cb71166239c23d414582260512896c78b051d11ee19287f308f63ca4893d10d15fd11ee3f98b63077e3aa40fb832506863f1460985ab224e173c2f4847aa24f2aa41f583ed064a0efc84188850116223c5d588cb11c6240c5df90610e62449c32788391bb6071c08f912b8f0a0c3c894c23504c5449e5548625106e405c57f80d110c61a3c254870ca22b38f479885cf0bd2448c88a8909116632dc23d449b8af62d8a23dd123064a304c7e283bf0686033c5df83eb07da1fcc5b18aa9175615ec2bf844916a614b489280d10096444c23d849aa24b2d8c2cc8afea2470c941df8ae1158a448605180a90fe628345098cc7129e0d0c067857f089244662518ac0a22b0c9488a9119005a00ac02d8c13223f243465d8128a233445448e8e3d0bd20efc40e8f3107d60fb42d58325223200f4004803b15521fcc5068a15198e32ec7e291070256221c1d9864711ee20e4380828ea23b012c5a951198b56445c4878a17077e207471e85e91e620fac1f687f32232446e41c8881220944661f583ed0c522eac5df87332209445e48e8e3d0bd23cc41f583ed064a0efc7548fc5220e07dc5df888707662eac47b8629051e220441c51159c7a17a4798910d15fe29ec51e910f87d60fb488751139d523f14888c1f7176d443e3f98a0d198e3f145df8bab0c5240ca886c3e92009442e2358578a21308d412e5107864a3f141a18869016e22f40aa5105901e2e52881c00d0022156a819c9ab118e40cc5d550fd97fe3f62874c9ab117a22dc44288c50c5240ce66681c70ca53dfe1198f7f21d22c3487c90fd206620f419283bf03460ebc48e903b921240ec1a150fda1f22c3487e910306d620ec3c1879116f63e7c5bb510390760c941df87830f220ba45bd8b77075a1b8c48e8923121228a47548a19103a07d47228b74a1fb43e45868acd14b22a5c2d5903321f944061928a23143a24244b28919075e0eb40f4870b051e01740fe815521ff035c1a350fd996a43ee19283bf110a222c45e90fb1c7a20742f685ef1b36306e7e282b51836241287dc32514462874484891921ea0eba87ccb0d064a0efc5be836f1ea22834643891b103a0eb441d870121e7203c5bc50e9864a0efc2f28e3d143a24641d783ad107620f417490a90bca38f450e883d0c5218ac41d83bf064a24641d682e9075e289c4d78a23121225fc2d58c9521c243a455a8a7f110a2eac45e815501be0d1c2b481df217943a64bf90e1107a18a4315862510760ba448485ab064a43a41b690ad156229ec87950f781be0d1a879c885175622f487950e992fe438441e862b0c4a20ec1748909064a3aa48208fc5068607dc06e90ad21d142a6314862b0bca38f45118cb7121225fc2d58325077e3e3c55a8a7f162e222c5d587f311ae22e487081552152017406f8695068e077c1034f8f8b563e3a87ac32520820d0c06b81549f1f179471e8a23121225fc19283bf192a3e3c1b78aa915c22eac45c90e121e7055406f90f1868e15a4877c1f7217943862aa80d70ad13e3e2f28e3d144625fc64a8a27135e32dc4848325077e))))) (q (q (q (ReplayFast.packedGroup 6 0x256e81c8b7c887f067c1b6836f06d6002c119843f1fe6067c1b5836f06da08cc005843f1d6e0fac1f683e90742205c7b48aa915c238f451389af21b910fe1f583ed07d20e8440b903b1e3a38f45118a1d144e24d44d7902d0c4e20e421f8ac5151e437221fc62712fe0fb4192855112ca16ec2de85090e1210fc0a685670c9e193426b895a9e3b179478e503b87d60fb41928b6316e23da45548ae10aa2189c71e8a23143a289c4b28935135e16ec2de88390a121c2421f814d10d622144af88cb0966071c2678650833f002c1928233077e40ec5868ab5148229fc58585d50c4e31d471e83ed07d6288c50e8909196e24d4754834310721fcc58b8385033e31fc584419f8aa2035c4b285bb03c2067a81dc00b064a08cc1df913f16ce456c81d8905121e246451483af107a16bc71e503ba2b6459c81d8b5914322dd441d8fa11f8540ee81d8b66a2cf2d9c5be8d85077e0c9471e87f322c3283448d83af0b5e20f28adcb671efe0e1481d8c7f16b140ee19283bf0bb638f481d8a229eff2df45ff8b7d1b0a0efc75481f7064a0d0c7e28b7d209a2d9c1f583ed159a296454b83a1140a38f427085e1177e221c5d588f713c218b462f8f7f2226404465587449eff246c7bf513f801608cc8ad8c7514aa2b2489587f316e231d45648a9314aa41a480c913f15e5456e8ad8ff322c13dde7c590830c9e222c0b98f76a2c30fac1f683e9064a0efc40b83a122ba175471e8a23143a289c4848cb7126a26bc6098ea91f8a0d0c0fb87f315522b848b09165a27a03448b1c627210619345d58bbf10be133c2ab85baa2c32b84554862715fe457e1c190dca2bb2dc46c28ac9152629545ff8cb9222d456e19283bf22b631d452a8a9315922d5c2f28e3d143a24641d6883b107a32d4174862b21f5351e2f28e3d144632dc3f98d471079456e8ac915b16ae17543138e3d1446242450c883916b6307c36f86e916ba1dec5b0515b864a0efc2f28e3d144628745138909126a26bc6098ea920823f141a181f701ae456c3138551107216ec4b285090e1210fc8ae84b312be018c53a8012a2bb133c326515b81ae179471e8a27135e288c4bf83eb07da2a4c56490c2a2b343245ab8b6322af1754721419f8a1210fc5d640bd833e02f40aa5155809604aa8a9c1a5033604aa8a7c1a1220d3dfe05b80bb076625dc173913280173dfc2d582330016453c5864c1b864a0efc71e881d09c2306c8a4817102f60ebc1a189091239453e5ac914f06de0db45be91519f2e2bd28a7cb59228a3fcc5be514d8a6a12828a5c325077e38f440e84e118f245240bb817b1e52337409651498be221a44cb4c7983fa3f1415d8c7904c945166c283bf159a29641928e3d103a013c0bd909d97fe0d0a027c4e10be2266c87e806280173dfc2d58233009e002c584909d228a20f28a3c01d133145161b59141228731fc58b514186e2047c574509d907a41a453f8ab5064a0efc3158629213a288c50e890912320d0c1d783ad107602dc659509d8c5218ac312906914fe290455a8325077e38f440e85cf0bd2191446987f3162e165c75a85790b16033c224847906862c1c485894f0931234e1928a0d198e246c75483ad10760afc84e400b91a6002c1b7836d1d6e20f2759cae3202e3fdc31f863d07ee3aca89cc01d13d13ade7f9870b823e2bfa005c8d30b560c941df906922463adc5118a1d121224646098ea91f8a0d0c50c83af075a20ec41e81f7016e0ba43158155117622f444f88f501c60a3c3c2870b12ca233c005913b15a22b5436f8fc29d6f20f466fce3d0c8e18942e78325077e337c89c80a3202e3ad45f38ab1019e040c75b812aa27338f4323862b0c4a0efc40e8c1b0bd241a4192913910d2001c01e803b117a405c0aa8a7b075e04ac457891ca0d30c941df9068a24716ac19283bf2246288c50e88af121224646098ea91f8a0d0c1d783ad107620f40fb80b705d218ac0aa88bb117a227c45388f501c60424147870b12ca233c005913b014a028c09551238b5638f42e79123107a38f41df86250c8e450466fccdf202e28f28a0d12b22721fcc55448d3a26a234c8a050699e62288c50e8909123241a28a0ca8f158a29442d58325226e44f489fd13b107944f67988cf71e5144ee314862b064a0efc89c8a23143a242448c8343075e0eb441d80d1196544e6314862b077e38f440e85e918362efc4438bab13c220ec19283bf0f1a0ba43c183ad0e8a24744848a1898370c9460d4f939f26038a89bcc69226144d65628a510b562d8c1b787f322570c941df8a0d190e331c48d8e3d1e620ebc41e85e90c56441a027cf7f0466013c584912b1fe62c5a896ca27135e193a7eec5e91fb944ae2d5849b06d60dc4894c3e91e733fdc574449b94fe290455a83eb07da0c941df849b0fe6283450a8c87198e246c65d8e3d1e62207475483430bd20afc0688f39177e21a46cd888710722eac45e88ef13c222043c081550e8a0ecc0fd828e893729fc5208ab5077e1fcc5068a15190e331c4d78e3d1e62207475485e9057e21f2027cf7f0466126c7f988d3009d21f65df887d1755446e3748c1e999f1e145c7449b84660e847bf804f06de2d8c1b68aff023e2b84554836b07d60fb41f48325077e205c66789091166446c51389af21ba173c2f485eb09354496067857aa2370dbc1b68b63199e) (ReplayFast.packedGroup 6 0x2d4c2c98479155229b45ce897f21c222cc314862b0b560c9482189a9109a246c5cc87830a722eac24c88b908ae05545df83bb075d43f687e90dd22b7202c5ce50fd8b5643f457f8a3d14f6429287ec9ab208718a431586250b56044c2c98479215e2e745548b53109a2e643c185391116410a857c36f1f4a28345098cc7129e3054852803b155a2a2c4268f8d154942961b790af214908ce88490fd0465442665b8fa5224d43f689390dd86de1fcc5e79040846726ac1199127218b0dbc87e50938a7221345cc4ff99eca3fe2119c233006200b4536856f06de312460a423387d618a43158233070629ec0bf888b1eca410e4628ff884670fa4119843f9fee29ea119c3eb07d218a4315888b118a071c32a8f651fee05fe580884d15f9002e119800b02fe2c7c21f8ff316062cb45918b210c4e175440b83a1107a0fb41f590431446289c65b89af1bfa20f41f48ab915062c8c8af8aeaa0872c8c5908627107a0fac1f68b2d0baa2ae45418a450742281440f82c10786410c1b987f119ae269a821cb2d15722a0c5229039164540de1e0881d056a0eb27d8c7831f61256e1f683eb175510fe005823312b610fa7b6cccd0a1a128261fc7411405256e0bf8ff3163d22661fb913e887f002c596823315722a0c5228b23160622641b987f3141a284c50a8cb7190e23a44d7895b107a3a7c1f683eb134e17a421f8c3e934f20f41f583ed103e206c32690830782136c483495b96060dcc3f98a1311d2283448d8c870b562ae45418a450c5618a44ad85e90bd63adc41d89a7175622e45df83c1103a0ad41d683b1065a05524d3c373134d3ade55c8a83148a0fac61fcbab177e0f0440e82bb057e3d7c58e495b8c5218ac58183730fe6284c4a788e9141a321c55c8a83148a207c40d83c10786256c41d89a717562efc26d84df20ba2c724d3c2e305da098c0258b1c92b718a43158ab91506291475b489995d605fc58f86a5823e0b0e886883c82ff2c8c581817f16420b0c5968b210aa22c8c31385e515722a0c52283a1107a20e41f683eb22e22c943528a05103e0b0482183c3074a2efc2de8bab126a269c84146a59446287449a85bd0b7605441d485091eda2592161cab91506291416185510c4e17941b987f31c1e283406d8c871f4e0f0440f42c38c4e20f41f583ed15722a0c7ba89a9190e43720bfd109165a2c0c4ad91691646179455c8a83148a456c5118a25144e28a44de897f116626bc841817f107620f48b8862b22de2c948498bab111640dc4b3805f01b607142b4856f0caa1f9485e845b03f214f439a86a082ff17948418e8512fe0dac55c8a83148a0fa41f683eb175605fc8b68c3f0c9e0f0459281c1024207fc3a0842b0ad20c1c85e8253850a0b0a0bfca8307da2ae41f5888f114e2eac457897f137a17945228837218a1a941e180db038a15a40bf87e50fd242f41d590bb024a09641298898a2b72c8c8848b2d22b645ac41e5169a21245a45965143a16220f2884c95b16462c0c1b991091646179455c8a83148a20ec41e862b0fde283450a8c87135e207c40d83c10786450a884cd8121bb0fac1f685e515722a0c52290d5903e206c1e083c3207334b44d590dc92b72c8c5819039165a44244ad8a23145226f44bf88af116620ec41e8cb50c4a42b45758b230c56179455c8a83160645bc44788a722e22c9484990d5206d45c660f86e90dbe434a81bcb230c562c0c55c8a83148a45bc5d58bbf206e2c728b7c3850f221e0c5938f9f1655256e5918b0320722cb4884895b107944fe55d801b003e00744da495b96462c0c81c8b2d0bca207c1e183c11036442441d8b230c5218ac55c8a83148a44fc4ad516b964618a431585e51036207c1e183c115722a0c5229043177e2eac89f883aa213179455c8a8316060fa41f683eb070a456c5118a25144e28a44de897f115e239c74289af22d2420c447888b11c2259c8b5864f107219340e0842708560ee4183916d22122c9461fcc3f183d442603081ff0e824284161853d050a1dec884516d8bca193c0e28a831572420c5d58a45177e3f7458e516b95060fac1f68ab9111e229c2f28837218a1a9486ac3c301b607140bf90bb024d43162f29093164a307c58e86e9165614e418587bca12707fc86a46a595062ae45d585e5148a2efc82186a5164a307c374907516551a965d58bbf1116424c22e80d3218a42ac0fc86a4a2d34064575515b87d60fb42f28ab91506291440f881b07820f0c8218bbf175618a421fc8390f1610fa821c73f0e762c9488d8b2aa0732c8c2f28ab9150629143f98a0d142a321c4d7881f1036420c1e083c3207220ec41e862b22b644fc3f98a15135e284c4748a0d188617945d5888b0116431c5df88fd13d60034008873b0e62136c26f830f0f2619542b78fdf2085456e3f98a0d142a26bc2f28c871036420c40f83c1078640e441e862b10762ae45418a452287437489fc78d087d4376841888b10fa231426d8ff8a0732ae45418a4507da3ade1f5895b97562efc398843f901e2ca2005c00b074208cc40b819f06d610fc5868ab514fe2c2c2ea8c751c7a0fa41f683eb1446289c4bf89af12b62c248a18b0d1616189c53f8ab506d60dc486e495b8c4e0dac2a88d9121b910fe0cf800b06de0db421f8eb712b540b66438e3c9d6f31d48168b70887f067c1b6836f087e)) (q (ReplayFast.packedGroup 6 0x15742fa80c516e517d631385f510162c2a2facfe706e21fcc5068cc71b463054509894f0c5218ac3138081001643142fa883b10162a4c564884d16de1dec3c18f65111e25145a3909b809612847d584a29f5b213455245f5a18a0dc43f98a0d198e368c60a8a131d0a18a431586270aba002c41b85f510162a4c4ad884d177e2dbc83a8727203917d61b887f3142a32ec052805901463eb4096812b0bea03444c888a302113e36020803b1f1a2a2a7f3cfe70101425680b8ab09e4f0c947934fe78c4e18947f3908ba02e2bca7f3c6251016405c5804fad8152029487e8ab49ed7405c53d4f67909a2d42728c2011f590206005808116fe2df4728884d16f6376c7b74e5196b22c345668a59152e0c944058b670c5a18bc86e90c51f4a394450685d90b5e246c5df895b1756425441d4e518aa22c341b78acd14b22a5c1928fa5211a28344bb90471edd32ce1928343075e0eb406b81a3196522464ad911d09b22efa119c3ed20790206192800b0466020441e883907da0fac4488b19156a29fc5858b17161215442e8884d162a376c3c0895b12ae3d3c7b54891907a0fac1f6883911220db47288b6514a22b145478b6316ae217442690c5141a28545b08cc7135e1e046d1895b177e3d942e9864c9ca320f48158f6716e2179c2f18e50912320f441c889116ca29445628a8f16c62d5c1b7884d16c21e043f8895b141a331c7ec908b0bae3f9a845d15f16c5410e41e83eb07da20e43c0888511960c948938f77077a0d0a448c83d112217442f385e314aa2a4c5648b7106de3e9465b910e912320f41f583ed10720c944488b9d16e22aa4570884d1732376c3c0895b1eeb255c7b5c5511eea26ac4d4897f12ca25d42b385bb086e134425948919f4a442450a89af1f150206313862b0c5229545498ac916162dcc5ab8b71010243147d290dd112228541f5895b135e22147ff88cb109a071c5b78f650ca908ce00585ab0466422c41e883907da0fac7b58b19156a290453f8b171612213458a8781175622e47ff909b06e221745e79042a13720f41f4900515d1410e1dd83250fe63aa487a8a0d0562246c1d94f6b9ed6410c2f385e31ca22e744268b991bb64412728c0dd06da20f41f583ed10720c9442e90c5141a28546218cc7135e30541a28f8b040207dc72888870106342c3c58f7d21353dae41e83eb07da20e41928f6b16ca29445628a8f16c60dbc4268b610f021fc44428a0d142a232c66389af1fb2449c793c3bd1e4d449e0e38f650ca53dae41e85e7224e20f41f583ed07d20dbc8628fa5141a285466389af182a3e2c7b590d9a00a29ea845d08b10162c62845d08b21b2410a88ec83712b61ed42708bbea1b30db432380dd21b2028c570812d197a3e9286cc5ab0102456a845d08b20854306478828ea1171914312915b1f4a422c50980a31562253c0898593215f11e4852c4a11581422e31485ab06de43147d28a0d198e30547ff908b11220104857508b92b640a64058aac810318a43158e5107d60202448c36f1f4a28346638c15214908ce2d58325001608cc448883d07da0fac8148b19156a290453f8b1716120dc442e80dd109a283450a8b15198e26bc82083430c9a0eec7b25029907a0fac1f6836d1ece2d945288ac5151e2d8c42e90c5109a283450a8b61198e26bc6d190d89ecf0db441e83eb07da20e419280dd2176422c5ce8a6d155221345cc878112b622e47b383bb03fa3f1481489050aaa42f448c8285076601740aa4f67955229b41b680dd2176046c7b389ab12fe242486090ef83ee0d12845c36d01ba42ec42e8e51142a26bc84148918b560c94315862911222c6455a8a4114fe2c5c584837110ba03745068a131886331c742856f20820d0c1a28449077607d44268b1521de20ec3bc908b16262c3c3a986b6a1df18a431583eb106e256c4458f65177e23f426f830d0f75224644890429b470c941de8da291230db42d580dd2176224441d8081173a21345cc85ab06da037485d80810ef2441284bc8f111720c9410081f7051e42f486083b512f605544b1800f0d25020606e836d0c5218ac192885d1ca228340408cc7212e0d1285dc0a9014a028c32a812d115e26aa448c3eb01ba0db4314862b064a39445368aa912b622444bf89091b2243bc1a248918c5218ac1f58e511552223c45380dd06da44741de81c52082224448690bb1976049a88ec6250c5618a41f58e5114da2aa44d580dd06da430c45680dd06da046c8638103223a04a2863c5a90b19430e1928c43198e43847e2834503ee430a728c0dd06da0c9442e90c5141a28546218cc7197630541a281f7218e00f401d81288467002c1198b19162e2ba41618ae914fe2ad4312862b0c52044c2c98479160e443441d8e51109a2c52728c5390f061fbc4458a1310f2253c02684a08467002c1198e5116ca2d8c4268b6122bf38145a24e51a2be2b847288f8aa2bf20f41f49109200a2bfa884c83d07d60fb41b790c521ba3e945068a15198e26bc60a8f6b0c9e193455681c7109a231c5528537177d08ce119904390162d92119c00b046620ec82180a9014a2b8487ec6551ca3335c7d242338466442405480a51ca1424e80a8afea087189419290fd121222cc65b8fa5173a2bfc089859308f22d4c82183bd01be41041a3825921261282821d0fd196e3e9457f86250226) (q (ReplayFast.packedGroup 6 0x16ac691902b21622c02815c6290c56214c5cd8a7115ca2ab4815883b0f061de43bd8bab10d6251c5aa85392066252c663891b20ad40ce025905ea05718a43158853173629c45728aad07d620dc4ad8b550a7240ca691c853173629c45728aad107a0fa41c28b551a463fdc5804f75864a20f441c8ddb07da0fac81587811eea2eaa717c1130b3e38ba827cbab110a3ffc465904e9f5714e43298fab038d41a636f90b8a0bf4174250844d0909415e06e836d064a41047e29097068940ce82b853901ba0db44d589f30f7a0c2c7ff8655038a430c5df894b2065348e29c804b06da20e43c0895b1a46415e48488b320a640ce22b905c9a4714e44d589f310e23ffc1858c790f7d11ee040847b2066002c5b98d23160240ee1ce862720bd348e1b688531736189c5388ae5155a157441e883907da0fac3ba87810ef621ac4ad8b91127e2d5402585392076414c48588e9129e12846918f32a0a70db46d18fc5177d40ee0258fdb135622cc82e84a108b211e47de8b88a067002c42480809f1f070c4834d2388f20804691447b8102002c23d880b10763e3c4298b9a9f1f1de4829447b810211ec0054d47864a0eec819447b9a8e11ec3128849215a2c026a3c3e908f6189441b8d469eff165c5f3858b1d67045c2644d478236214c42483851736165c5f3858b100a045c23c84c90c02181407d857d088211c45aa86df009614e42508361172225241138bf30d8d13262cb8eb50af2410c07d84410b9a01cc407849b8a36132223dc85310922e6c6ed90528103020424d8b1716fa11ec1b5836d1a8e2d8c7598b71207631d2759cb7d0bca38f450e8919077e0c9486f883d10760ebc1d68cb50c560ba47c74d4789362c5c040800b102e11ec1b68b7d10b20efc3858d471ed23aca7a8c74b0d613ace71e8a23143a289c4848919135e20f41f583ed10722b845548ae314de0c947bb90830c9e0d1c4ad888b03ea07dc0fe820111e223145c381c702d205ac1d9828f0f0a415c5c74d478936020458b847b06da2bfc1b58eb288f72df458b83bf064a3d4423d8b631a8e179471e8a1d12320ebc1d6883b20d220f27a8cae1155229b45be8b17077e0c948918b711ed2189c63a8e3d07da0fac5118a1d144e242449a89af17ea0d0c7e281f722ca3dda469c85f12b5126e040849b152e29645668b0d06de3dfc2d588d316b23d4487c83ed07d643927bfcf7f22cd234e2ae836f0b56451224dc08109360dbc46990e7161141a617490a891a7126c1b7914106e20dac894883c89370204895849b22ae2c2a24dca7f14822ad42d5849b107a32d431587f320d20efc5068c871c7a20742f488d2a25702048ac912b08f631d489a8b56a2b3179472150c9991238f223dd159219211ea895c08122e6189c891915d0fe62954564912aa247157423d90690aba11ec89151738aba20f423d915722b945c636e875d0d6541ae2eb906aa2df2e543418b86a29b14843204fab8a7221c40bb8652818b32dc7d24081801602040628b7f161a3eac312914d22db405c57a515f8a6a1c9c3da514d90162d9c317862d16fa45345bb836f0fe245b461b915ea2db28346638da3142a32ec5668a9707d6223c442916b914e232c0e48b4922d3012c6a6812b01a204228a6cb7d06de0c9435d8b49009621748628a0d1426331c4a78da310122de4808914d10761de48afc84d16f545365668a59152e0fac4ad888f177e25144268485229a2dea7d5cb7d161a0dbc5668a97001620f441c83e907da0fac4268b7b0f021dec3f8895b111e28345098945129e3eac8028af4a0d705342de50598b7a134c2e14fab96fa2c346638fd9109a2dec1b78acd14b2368c5df8b49009614d40bfc4a11f564172062c0c502fe2e74005884d1732376c7d1417f818a05fc82c8b0107062c0482fd0db107941660bf8b1900162164062808120d62c641b7885d141a331c6d18a15135e284c4a788e9218a20f41f583ed064a331c660883916320dbc5388ae5155a15744078b971fce39445c4905f20b141ae5b9836f10ba28346638da3142a26bc8628a7115ca2ab441e906b1722342c8af506b86de21745068cc71b4628544d790c514e22b945568839107a41ac5cb878b22bf256c5df8fdb16a941ae1b7885d141a331c6d18a13129e23a48628a7115ca2ab441c8775107a0fb48af8b8904022d540258f6d20d5457e3a586dd0d621b4c5aa90fd8892419623c8fed8096127a728c78b1ca13f9e067834503ea08048328b8882ff03140bf800b109a3d9e58a8ddb1fd905fe062883d07d2002c1b78f6702fe1fc45068a15198e26bc60a8fd91fcd413e7b2904e9fcf43647f3417f801603147b3883d07d240140bf50f5838e22144654fad8ca613643274f6786de20f41f5885d218a28345098a15198e25d44a789af182a368c7c590f51f5a202c87e8f6712b62efc2e9864d099e16ec2df83a51fe207dc7544f6790723d9c8adc04b1ed9449e12386daa23b112482e50f586de21745068cc71b46305450a89af1426253c8628839107a376c3c0880b21e9443e08181289fcf3e2c7f3510984820d8287ec84d16dd43d67c68f8b07d60fb47b2895b0c9a2efc2e9901ca087060c06480fa9fcf20e43c0883d07d60fb482188851e4e232c89340c5818a35245ce45f5864a0eec1858fc5121624147428919216e1eda062c6270102) (ReplayFast.packedGroup 6 0xba41d78a231212337c0458885175623dc45e91010aaa42f40aa81f721ed351e21f913691eb11bc35b443f877e0c9441e843f0bca0a14254ccf71c7910fe1b684a9064a44f463a8a51151e44ea142c36d1af9096642982590c4a10fc47a913111720a14502d0ad14f522e68568ab0850b18943138d47064a0efc71e8a231212337c50e891912fe18a41f583ed12b6223c45c8a0501ae037c0aa83b31d660a1485e886312ca10dc2b34eb3864a38f41df83ed01be18a41f588851196288c4848cdf144e26bc7fc4d47a15a2bf2502ccdf21e123d62f29130887f0efc192836d095210fc54785e501ba38f435eccf7068512a656285e501ba42ea21fc32506da44f431383bf087e38f45118a25143a24244eb891919be2fd41a18fc50d7910fe192836d227a20dc31485e90bca19145288eb316c1096625483851ed610fc51389af207610fc51389af144624241f583ed04b2351c7bb83e90bca3fdc5784259887e289c4d78fab10720c941df8a231212337c459897f11ea3d14827805f01be0d1c12c81f7040241d48188a0512b540c64bf8939217a2594818856ca0eb3db42b490bd12b5413e41c8325077e242466f83eb07da41d4502904f16a141d67ee887c91eb17ac47a4f6b887e289c4d78fab144624247e28f6b20772a3c55285e510e22a2a7d5cac50bca40ea7b5c3bf064a24241a18f6b0bd6037c0b98b61168a14e43284f6b90720c941df890919be0fac1f688f51eed28163c08b5091eb17a42f28fa90f022d8221fc3bf1c7a3cc421f44a987d60fb41df832506da44f42548a23143a289c4848919126a26bc66f8bf506863f1441c81f701ba03445628a8f16c2376c3c0895b1f5241842ef916289530c941b6913d077e38f421fc81d0bd217945288ac5151e2d8439e8cab1f5105ae5fa914f21cd0176040847b0016214c0b586250c4e01745b7908b0c4e2b245498a550c5218ac192836d227a44ec41b8a0512b6288c51289091d0a414c7e2873b20e90176429843f11ea12a4314862b0c4e18941df8325070a42547b58fab1c7a288c50e890912320ebc1d6883b0f061de4045888511ee22f484b815500ba05b414781f7068d425e00680b71a8e0a3a7d5c5970c4a3dac84a86290c56173c2f485eb0af6033c41d83bf064a1e0c3bd8bab100a3eac40e8a23144e24244d78cdf1a8e21f27d5c73d0e6a425c5df44a98c4a12a247ac5970c4a20dc1c284a91ed623d471e8a251d0a3eac3928be70226203c57d50b1983215f27d5c6250f6a14e480b8aee9a470c2c39e87b699bf00b4017834691eb0fa485886450bd617a43129095106e18a44ad8fa91a46430a254d01715f910fe315862710a60efc192836d227a10fc2548cdf14462874484891906862fd47e283af075a03440fb8155117a23d441d87830ef20a3a254c36d064a44f41df8fab1c7a288c5128a1d121222cc74289d71232304c1a18bf51f8a03440fb8f8d106e0fac31586271eca12a4843c0a70f793eae08d86250b9e3dfa759c95b1f52414c691c30b0e7a242c74287ba8d7b03440fb84a889933acc5f3443f864a0db489e811b0c52189c3128aa514d22b7456f8a6b2276165c2c58be712b611e408b84c90b9e18043028e3d01f601dc511857d055a22cc2248bbf210e2d420b5c00b010211ec21f86bd107a0fa486c8d2310721e0441e83eb07da376c040847b087e002c35e83bf140a288c50e8a27121224644d78fab2076256c478864f02d643d281dc0a9014a19427d5ca05144e26bc1f583ed0baa2b244428b4711963eaa502c3a11c7a3cc450285e90baa1cf452a8ac91f51348e005808108f610fc35e885315fa40ec5b746bd90a61af42ae883d1072376c3c08d2315262a2c2ea8f7590e238d471e4d2387d60fb4192836d227a348c457890900b63f147b28f750baa38f471a864c9eeb2b247ba4d239446348c2ea8e3c8d7b0c941b6913d077e2a945348add16de175463a8e3d07da0fac5118a1d144e242449a89af06862fd47e280d103ee458a21fc081001611ec35e843ea1731e0c14788f7110e417e4078ad89ecb02a47b2443f907a0fa41c2843f070a20f41f583ed07d220e4429905f1bb61e043bd85972172288c50e8a27121224644d790df1fee2ac286fc3eb07da0fa41df895b11e2437c2f5864f02d70174192817302d60d1c873c3b303ee0a3a86fd0f50c9e430e2e785e90af642c40678d47177d42e62cb8805077e38f4798881d0bd21cf439a90b1203e1b7c7fb8af6a1633fdc51e50a99f1643d4329509794ba1b7c530505f907a0fa47fb8afca06b0efc71e8f31103a17a43a08d9a8d7b0db4040800b10a611ec41c86bd154a29e43bd83850b2e2a647f18a9c8d7b020423d800b10a616ac41c86bd0ef61e046ed836d14f220f42ae83851a4622bc484805b1eea2b5456885971fc71b7c40246bd907220f4192836d077e29a456e8b5100961af448488b317ea0d0c7b681f701a2256c42f9053089640d27bac36d17ea07dc7e283bf064a0d0c1f583ed227a256c7b2905320c217a47f189209a470fac1f6832506da44f41df89ab14463e2c71e881d111644542f4873d121a366c65d805a8d7b2474511911712162414474894f1eda1af223dc081001611ec4248b1888f70204005847b10922d946918b730ba2189c4298b9b15ca2ab47ba50578a7240ae3bd87b49a47)))) (q (q (ReplayFast.packedGroup 6 0x43060f1828e82ff3e945ce400b8016226442988991e8a020455c8a83148a2c8c581800b165605fc3158629163a14e48608ca5111621ac85d8947144622cc41d877b2136450c57550c18a7218a4315862515722a0c52283eb106e222c8568aeb009642ec5118a2511663a1482e84a10f6a112423c87210e6a162c59287f90d6142ee81d90971b3642a62f4873b1035425e2f590958786207a0bfc17f10793e3e29c88711fba194c2f58f8e82ff05fc41c508b88ca24ec441417f81020fac1f683e916062c8c7a2889916562c7429c8ab915061dec3c0886b128e4254575804b211605fc5115095870a3fda845d03b07d62a0c55c83ed0f02222c522908b116641d2845d03b0ef62c9c3c087750a722ae45418a450096417425084791f7a2c9453e84590bd63ea283ac9ab1d3e3f746cd503b87823ade39e881c91333d1440b808116462c0c0058b2d10b21eb475b903b163a20ec3f78a13129e23a45068c870c5218ac3128ab91506291444c87850f222eac445898711fa41b483a8aeb202e2c7c2f290d4a0eb0dcc0258f5f04c61afc24f84a109ae191440f881b07821a743a2489995722a0c593907511322baa83ac373009641d4176c2e305da098a83ac88b111e23f4470906d1ff540ee41e8eb78f5a2cb455c8a83148a2c8c58183ed07d63adc3128629106e256c445888f11b223f4470903b141a284c5058a15190e23a45e58cbb221a2bac1b98b1d009641b47af8ffb04c63eac83a868104120f0415f881ca0eb012c360847908fa164c7ef8103065a04a405d8962a0db0c3c15d83c110393ade1f48b2d16462c0c58e8eb7200a2baa75bc7ef142a26bc65b8e9f141a321c7ee88391426253c47483ed22b63ada81dc7ef16593fe61318261056e0c3a7bbc73310393d16040800b165e21247a2417f916605fa7b5c6df0d653d160408b2f00163d1481d8b2d16462c7c5818ab9150629144268b2b1eee3daa44cc113113212342c9489987063fdc1fc88989ed714e43f78a15135e284c4748e85204221c441e88390bce3dac3c08fa906163d7c15f87be9f571a3411586c29e8b02045968b031e8a2c8c81d87ef1426253c005884d16561be429c906d1ff23eaa836cb230a72012c25084791eee20e43ba877b0da62c9a827c44309ce11c281dc081163940c649c8bbf03fe3b927a2c081165a2c8c581800b1e8a0dcc4268aeb16562c7429c8ff9023e38127fcc0810fde28544d78aeb15062c8c08f8f6a9e8b02045968b2300163d1458e884d16563eae7028f778c4e202c5904f4581022cb45418b231606002c7a28aeb163a1fcc50a89af023e213459585391ed720f441c865307da0fac3c0817721513d162e786950aba2ae45418b230fe6284c50a894f19762c74025884d165614e4250905d0862112426e8465127215fc067812d0c8e20f441c915b12b53ace71a86549c5344b471e4e238c9a067432a4d7d868a15bc6a3c1f5211128162a885668a57033c2bf44c9a0a62eaa23dc5990af510fe17082628103002c040885300ba002c040884916fe0efc5868acd14b22a5c1928b7b087e11ec5ac883d196a20ec3c1852b15ea0e745028a23143a242448c83af03462eac6be855112ca167c2648b751f422012502c77916f238f42ed88b9901e2d9a295c3bf064a0db41428905121e246451483af1c7a068c2ed90fa83d307a4899447b907a189423d836d22d911ee53c8b750b2e20ec7d08e32887f002c040805d10922dec5bf8b0d070a10fc5ac847b0c4a14ac8568af48a570fb41df8acd14b20c941b68285121a243c65d8a291c7a20742f685ef0e7a220c434916a88f701745ac808107d2002c4248b7f077e2c345668a59152e0c9423d82851fee2bd2264c20121fe42aa0b5c88711ee0efc192816a88f70efc4878a29107238f440e87810bda17bc39e8fa8887f002c040805d10922dec5bf8b0d087e189423d8e3d1446289448488b31d0a132441b83bf159a296454b832506da3ca41a18fc5019e2d24025852b1f5214d42fac73b0f6914ae2858501093a165c711447b8c4a11ec264caf50b4a405223dc837159a296454b836d169211ec31685af0bc2177c4ad85f5177d11ee025836d106e15745668a59152e0c948a58a23144a24247428f291f8a4524448852b09c21ed221fc08100160174424838516f62dfc1df8b0d064a20e421f8af50b4a20147d08b7504021cd440e8a23137a24248228e29068d10fe586883906da29e45ba8fa1190509665d5877921810176040800b08f60efc02e843f1612179471e8a23143a289c4bf88af121224644d78259064a0fb41f58853162a41b43128627215a2ba406e90ed068510fe02e8081001610fc12cc25910a62c5212ccc75161620ec3bc8258887f020402e8a7f156a11ec3f6800b07da0fac1c28853162a132457485a5023e201421f8e3d144628944848e8510721e043bd888b162223f448886df06ee2c1c5878bf50a721cd4101830d0f7d132602e80810016214c58a83eb07da29fc5218ab7156a11ec08d88b90c4a189c31488371616222c47e85970b1613242e786010c0a38f403b8a25055a3a1418687bd0a722c1a45ccb15087e38f451389af20d910fe2ea8b0b162a376c12cc80f1625017623d80810016017412c8c75077e10fc41e86250c5618a46a385e51c7a20ec50288b91afb0c9450e8919075a) (ReplayFast.packedGroup 6 0x2834643857b0b9e38f2253c781064a0efc1a180cf17ea07dc6098ffb1552256c5488b531c122bfc06e80d120a62d8c42f873b0a6a112c8b5881d0af62dc451385cf094e230a7fdc7810ef63f141928c1307d60efc3f88a0d1426321c4748e3d103a3c9c39d87b111063ea4470803b1ff51a4e71e903b231110de21b8692a31317bc2f68fa8a30f177c2f08fa8a1932b8456287f10bb643228bfc9350b7541865fa81f71f8a2b848bf87f1046a283483088dea30b248c5145061864a0efc1a18c87123638f47939060a3070efc4878a29142e20f441c8ddb1c7a207481d87f10f022e5439d8a6d15522b847d485e12303203c5b8517f8146029c57087f11846098a8bec151029a038a5ffcb9906de45f45b08bff06de0efc1928343050a033c57e8dc583ae0e0c6e2517d86de45ee1df832522f60d0c067857b1c87173c721517b86de2ffa8bcc56b22ef31544b8517583ae19e28b9c44108e145ae2fc857a9ef303741b6904120a6072429a84571a9a3de482e51638f0a20ea823c6790cfe145c2a6503f82fe2684005500b90aa3042732c2011cc93e8e624856a9ecf231c0e44bb99072376c3bd8b8a93432154448c59b182105fe0bf8b15162e290c55b8b190016213c5488f670c4a402c58487ef14263a145068cc7188629fc5208ab5064a20244058b1316161de43168551107625dc8238e0901ae438457485dd11220dc41dd8342899318ec31c8c3882ff2a44264800b207e26840bf8b9c93432a440058fa30c4a2ee45378ae316a6402c4d08b62a22f2eac4ad8ca4a0df2f144b049a19012202c5ca8b710aa218bc3168779226e2b845548a6d0c86451444588c51c122bfc06e89a1121a315465d85691a9a17740e449a197563f148209053134241bc8af500b8c1a16548058d5d0cf219d4891857903ae03ec276802308e13b7e74287b497731894548836f0fe228345098c43198e23a44a79145222e45048b68bb90ef220ec1f68edf1c12458c5a5916b16b5458e2ca8d5d224616348abc11701f53b7e1b787f1141a223482683a317b92ee61b787f1142623a488b916d228245144a78a0d198e310c8b18bb922ae20ec1f68edf22d73f641b783251826190c82089a1199a142c87684990096116c7048af69dbf0dbc3f88a0d198e458c76f515786de1fc45068cc722c6284c474916d228245147ec83251826310c321850f21aa18bc8ab916aa2db00ec01f8a99040209828b5c36f0fe2284c4749141141a331c7ec8325182633045ad8a8f209a2eac1de8bbf0e6e1164822516781ba35328b2c80b16ad2ee61928cc7182633045458b4b168a080486f83450ac62ee44bb516386de0c943068f9104020d14067915d8b2a15ea88bc36f0fe245145068cc71fb2284c4a78e851886453c3bc883b07da4574843916322be45944059116a2c7202c8b150878152421a8b2c62d06de1fc48a28a0d198e3f641928c13142a32ec621864322ca41044d08bbf114a231c70481c922d229ea8b2ca8f175638248298af0a22f3f641b783251826190c88b8a9316ae38248208af31342012c8765163864a304c5458ac1168e2d1431690410aa238244488f4f15dd45762ae915d0b2a44c28aec625201602b405888330cf5453e312914f064a304c321880921aa2d3c5508ad916be18b43179157a08226828a7c60d229e02b4058867aa29f2024533900aa28b0fac652500b8b2a402c6ae8c9b8ece326a8a1c45b1b594506851820115a144f6578913b83ae0e0c21350d59012202c5b64fa39bb6002c86a8fa2a26f0db47048afea26b04a4463913383320722805c60d20154356548880921a944a63a9803700721ada86ac36f0fe220e43c0883d07d60fb46ed8a0d142a32ec3218b4f15422b64704888b111e2bec46288a721a9195e32b9128a26300d401c8a530c1a160232bc0ad0162195c33f503f864a2e645cd8b5106de1fc45068cc11886331c898903f170a08041a291330b3a165457e80dd16c144ce1b7832504020d140678add14d22a944058b6f22462d848508bf10bb22ee63428687177140fe1b78b510fe228346638fd9188628545098add14d22a94321880910162e4c5b7862d0c5e07ac5c691330b3a165457e8b611b4640fc4d0513390162dbc4048b930c4a2b745348aa5064a16342c58103091a44cc5b085511112411c4bb51338c1a15e433a846d0a9944c65cc836f16a21fc450a8cbb1426253c5068cc715ba2a945488643107a20e41f683eb1c122bf46d1915b225b222c44788c5114e430a895c9f10f6922262a8832501ae05444445129815a02c433e51238c1a15ea88bc80b1591445626b8fa8a203099487fc26105be0c3a87cc6330cf143de031896ea1cf0c941de90f697730c947e29041068a2ee46cd50df88ba1cdc82244c98992002a4d0c885175626843188551177e115c2ec856689932a444278b9d173605fe0bf8b55141a284c50a8cc71d0a253c65d90df21b20dbc7e28a7115ca2ab4321804b1b4643b4873883b0f0613245b280dd1a9a067444290f191960722264c04b0c4a16542c5858d08f2040c250812b0a6a067426450ed999a142c25050e7906e3ea429a87b509be417286fc17f142a32ec5068b5517362e745728aad1522190c41e883907da0fac3c088851152232c86a90d9960238260eb83830b3a382286accc706de368c861c1c922d1)) (q (ReplayFast.packedGroup 6 0x261c4b788a9119617cc0e488f910720eec1b783ed0f5a0c9432184628a83212c41a880b0eba2da2231ca0d198e0d141008a151976284c6a681270a82042400780bf08c625dc3a186fd0e12138a3a1c743096a138a21bc8a3086e23e60678cf6914745945b24503846a0c3c12e44378f161eb447c85090a061e2c3c78a13129e28341b783ed064a190c8ad88a3086e25da47cd0d516c9228e3218cdd133510de5068cc7064a0d1410081f714260eec1de8437001e23e447d893d1312221c4ef8463132110de5068cc7064a0d1410081f7142a32ec1de88cd086e228a4cdca0d198e0c941a28201142a32ec50983bb077a15e422488a3017e049c0e488c712f2261c82989918be62642451ca0d198e0c941a28201142a32ec50983bb077a228c2f988cd130e414c4c8c74309c5233645288c7207d228e4c8899b1146233481fc1090392049a67bc57b19bb18342fc8b72995744941a24c1b801640fc0218ab5148229fc58a8cab19ba306c67b87ef0b362c5a67bc3bf064a283465b8c871c7a40ec41e85ed0bde2efc8644c1b94fe290455a86431612168c2d08ae9162e21745068c1b1079337653f8a41156a0efc1928cf721262c5c41e9145107632d43bc877b16262c4466e8a23143a242448c83ad075e068c442808b175622f447b8f7917ea0d1c873836b01ae05542a8896521563f8c587509399ee29fc55a83bf064a20f48498a23143a242465b8919075a0ebc8a2883b196a068c3bc8bab11e21fc47bc8371068e2ba40678dc4a127189453f8a41156a0efc1928e3d207617b42f78bbf219232dc84987f2a19324741d79145196a068c5d550b981ba21745e7834299ef29fc55a83bf064a33dc58b883d228a20ec65a8779162633745118a1d121224641d683af0346022c47b8f7917ea0dac7d3c85510053de60ef82b1051d337653f8a41156a42e466e4cf794fe290455a8643107a306c6984cab93422c5c67b8cab1f4e165458483bf064a1fcc5068cc7068603747bc4cab8c4a2c54655909386e2405457450619b022072655c6431956361431283ed14822ad471e903b0bda17bc5df88c7202a16340e48ae90206037442e8cbd024d32ae6c28a7f14822ad41df86431c7a207481d873b195617c27d3c3711ef3167457441e183c2081a67bcb171b022c541df8e3d103a40ec3928b13107229fc5208ab50f02461c66ec80f161532ae3f88bcf1e4d010e00589a10085306e1df8325190e246c71e881d207642e41d7873b02e245225ffc0dd02511a4e42a86748be345243168fa88b5f2474655410790aa3f1a015c02d0056041c609911f1479129e248856a88971cd43df425990aa43a2021d03f0016129c7d385af0086112c89b8258889716bc5708aa914da0efc19285f1217109662d7825915c22aa453683bf064a1a4c5118a1d121224648498bf506860ebc8a28cb516c607dc0d1844b17551a4e2d7825915c22aa453683bf064a190c60d9093120a418212cc693226e0962349c3eb07da2b845548a6d0c8618b44ad888b118a16742ca8b5315fe2d8c7bc8cf70d2509661df832504b217c651189090b2a432212cc3ed15c229b41df83250c8638f440e903b0e7609642f78869119616740e48b5315fe03741428cdd1a9909665708a6d0c862d8c2d18b5315fe012c8a540439f4e16bc57180430be23e9c2d78ae1155229b41df832517fe18b431790b914462874484891917ea3f141d69145107607dc12c50b98c5e18b471e903b0bbe17845df911697ff3e9c2d78ae1155229b41df832516e22ffc5118a1d1212424c1a18b63019e45aa5ffcfa70b5e2b845548a6d077e0c943218c1b212624141a18285019e2ffa849c3bf064a24641d79145196a068c87d45f19f4e16bc31285f106da424a7fdc7350f6917c67d385af15c22aa453683bf0be2243c5148e3d103a40ec392910516e218b48c345f18b5e20dc5708aa90c4a0efc19286430686033c2f88a251d0a42e4316895b1ff62b84536901715fe414c39d8b530a6a1ed285cc3250686033c5b8916b1ff72d8c1428bfe8be33f145708aa914da18941df83251c7a2074793873b10d23ea44cb862d0be20a1484945af877e0c941b787f1141a284c6438cc712363a1471e881d2076337c1a091451e4e1cec39281f70b5e0eb41d7883b22c2068c88390b9159116be7938325077e337c41b90871b3605ac47785af21c53e9e1df83250c862e645528a6915ba0dbc8268fa5218a28346438cc7123638f440e8f2709c2221c4f08745009e32ae1d687011075013e5068c871c7a0efc40e84e1198e0dbc79383ed07d63ea431690e5009d129e81f800b094e3e9c41e8ffb195644de1b6894c99573fec1df832523062fd41a181f7226e32ac1f583ed15c22aa44ad844b8896223a89bc3bf064a43265b19061850a25362ce8afe88972b845548a6d077e168c5a98aff01a2414c431873b0a6a112c40e894d20b93fee1df832506de1fc48c18a0d190e38f441e88391bb645142e783ed0ef63fec830912121913e9e1df8b99154a29a456e836f209a3e948628a0d190e331c71e881d107a20e479384e11f52221c3c589e10e892ffe6e28afe91870fac1f6836f218a3e9486e90e50bb63e9a253d03f00162ffc41e84a706de2b8c021c043226d129e19283bf23060d0c06783eb07da20e46ed877b094e2b8483087f12192) (q (ReplayFast.packedGroup 6 0xfa419284370b2a22a45b144378a8210da2f9c78b1072141c388454187d2150433585fd1062173c4258429063e3b4c52b913b0aa23d3c51f45418f5a0fac862850321ba0dbc1928fa5141a331c6098c4310960fa441a880b10121d745b48b8315322b44569899b0aa2037485c89770ad21504348862d14e510de42583e9086e183433585fd1062294c214831f1da510de21b8fa5141a330442583e9106a202439088f90be6266c2d190731f2923e61b788f9209a1c2247cc36f1f4a28346638da3111a33048628325074623e438482010d4e23ec1a28979889214aa47cc36f1f4a28346638da3064a304c50988e9198243141f688390e1208043538345214645b422480cf1ca215fc5af47098b2a2d6a21bc84b07d21d7441a860d0bfa20c452988f912f103161f583ed07d2306c192800b086e03145378ae3173a212c4548c5d0c2215243b187089153212c89d8aff01ba0db4405880916e22e542a888a9170e080464f48a995c629bc4058b710aa2212c4048b9515c22aa43ae8c5b106a1b747698b53171e0c7c72a8689084a10a4316897706d60e0c0e08885115a2bfc4549168818b0fa419283a106de03141dc90b919722b9c5808857151b075c1c1842b059e0f9c0c78a8c99730c941b783b92172413465c884b0cae297c57b83df19f6075c7698d7d8a9219fa65cc84b0cae0c941b783b9217232e43088cfb98ba00cc01a8a3f19ef075c1c1814899730c941b787f110961d7432b83b9141a331c1a081f50d6e00e462e85490e1319d433f862508323872062c36f07d20c94062904d21721d0c4258709133744ec57b47099096195c192836f21720fa43ae883513361544425875d106a173c3f88a0d198e0d040fa8e790d6d03161b783eb07da0fa43d683250c860ef41dd8503018a2ab45388b890e8603747d28a0d142a310c6638cbb068a07dc43085cf0e1129ce7d4895b09ba42f42b5486181ba423470790bd11991c261f4874301ba0c941a281f703ea215c5738a7308c641545c887091072189433c81c1217d1c265388ae5155a0c943c78fa912b642f47438d7c88c7215c231876c818b1eb41f583bb0a060312231c1d508c5140e1b783250d2a08043f88a0d1426282c6608cc711d2304c1a2916d01ae158c430897711be23fc34386810a0503164258657074a0eec1de85410c4a1c2452e8a9914be2b447c8880b1aba32fc5b488350aa218b42e78fa909561704062898a8e130dbc3848cab941a3e92384c84b0eba20d42e783a507d20c946218cc712ea1c244cd85510b8225dc31683251826212c1dd83bd07d60fb41f48c5b0dba453c2558689203d316e425875d106a2a7c769831f085219b43f1499b8bfa212c52b8af31da6075c4c8c31f08511c266638c4301ba35f22a0c36f1f4a212c1d283bb077a0fa41928a0d198e25d460988390a82173c2fe898916d21d7438449898aa216f2384ca5712f1150641a880b10121d745b48b8315322b442a8878b20b23ea221bc3e91836002c21b8a6f15c62e745b1884b0c1a15ec2a08c5d07c2152433f841503ae455c1b14541909620d42a08cbe886f306c005836f086e18943848b65158e294c4258d5d197e26248268b5b11f220bc62e85490ce926265b2836f07720ef41dd83a311f22d6c3f88a0d111a23ee5288a8f158a20dc405880916ae2d7c31690511f5123e64258a53158e29445478ac506de0fb41f4880910162d7c5ab88350c5a3b4c18f84290cda1f8c36e87f120262d72384c36f064a1c2447c87f115ca2ab4312836f07d60fb41928643141a28546638cbb0686033c8b58b730c5a221445488cb202e2c046d190c316a923e61b788f88e130fac1f683e9077a0eec1dc87090c4a0dbc3d6864311f62b943a18b5500961fc45098a1511d2253c65d90ed110a022c465890303920c3c096833f1ebd23ee425860d2262448c32b867919f620d221bc36f18360c94005843715ca2b14425860d10162b2447d88f8930f1d7441a48fb86de0c941dc83a5106a1d745688201204a317a21bc36f07d2306c0058437209a23ec5b28ac714a62d6c425875d101225e41ef8c5d1da6152433f8675082a10641b08cf90fbe1b3418085250f5525e642588351da60c7c214866d1c3923ee1b783e9064a002c47c8fbb06de2ab41f583ed0c862d5402587f1141a284c50a8cc7129e32ec6d188391eda44b247cc60d0af6228e067909c8e872c0442b913a886f0dbc1f4832507721c243a18cb9086d1d0e1b78c5a8e1328c453b8aad151e212c3068835197e15ec2a0c18908c710a43e8867e886f3e941f483b9086e17cc41c898b074a0eec1de836f064a283466384630a82256c7d4889d20b215642ab80e321de217a2a0c36f0f1614242df85cf0a82080465545419522436442588350eba3e42231ca0d198e33041f483b9086e17cc41c83bb077a0dbc1f6832519ba118c7288cf70a823f9a2f9cb6515e2212c89d4463a1aa2a4486c44379f4a20e44ea898b07460e941dd83bd07d60fb43d68325141a282c50a8cc7197610dc231895b1f5221ac4f690590fca15642ab885f03ee225c7ef879309561c4c27085be88c720e44c583a507da1e2c28485c30b7e15642ab85cf08c6033c2bd8ee088c70ef41b783250c860d140fb885f119910de41c83bb077a0fac1f68643114610dc4ad8fa910d6221449c895712f2) (ReplayFast.packedGroup 6 0x1202248c77b107211e43bd86250922421c4f989bd196e3a6456287ef15c21a4e2cb858a892318943bd873517d61ed424885290a7233fc52c8bc5142628943f7881b14da173c2cd869297d701043bd86810e6a27cc4f889bd190e2fbc34f8cff1036207441d82bd08b205f44e28bbb977e266a546c5950af11246020877b0d021cd43da87b70a6a124434f8bc5144a20ec40d881d138a266c0be82b9177d27163bd873505d60b8467689c50f6d29ce1df85db142f0d0c62485689337142c4a6c1a91755234e11f838904f9230e0688329068517c6429911a88c715ec2be8193194505ae7b08bea818b1a245dd40bd8d561ab427c404f818a0efc60d800b08c602f4027859d193d013e3d6804f170e0fac1b68a171431013e1df864318f23e948628a5d15322b4402788c3133617c205ec16b017a2532127c01d003e011205ecae114da0efc1f683250c860db412780dd050a2414486890f123232ec5148e3d103a176c2f685ef16a6012c6a681290392231446388b7177e02f485b424f8b2a2d8a0b5c24f02d617c62ce859515e1093e1df832506de190c85c824e88c717c460d800b0742031440b846310ae195c1df83e911a62a3464f48d38be2031460d8a7318b517c660d800b0742031440b846310ae195c1f485f111a62a3457f48d3818a05ac1b785f11836002c1d080c5102e118c42b83e9152245ec4694cb983ae0522469caf10706075c2158149059e063c1f345f19836002c0628857077e0c941b685f121720374142890d121e32ec5148e3d0b9e176c5a98b711a9a070487c45f19836002c062846310ae195c1b683bf064a32e45b18b53009617c4511890911662fd41a181f503ee033c06888d299bf18b468548d395c22aa45378a6d0af615f430784490eda41545c7849f08fe11f446945f1823617c45b14cb99836002c0628643049d17c61df8817074238f440e85cf0e4215ec2bc818f01f60f9c06382d30b1a163c82a86391831093e2f8824e94e70efc1f587ad064a285c142446388c60fa460d800b14e6337c42b8cb899bf03140b5c36f077e0fac1f683250fea283450990c521ba321c663891b129e38f440e8cdf0686176c2f685610aca25dc2f9910702d61c141d94a7388c603141df83ed064a002c321836d21720374142890f145238f440e8a7316a525b623786b888c7031460d800b12da118a64fcaff15ee31e61b7904c93370efc1b6859518f125b61f4885712da165489e496d8c8616545b1824f94a24314127493d8f2a1b522f8c36d0d2a0efc1f583ed0f5a0c947d290c5141a284c6438cc7129e38f440e8cdf1b462fd439084e103ea41542f8804b127a20e48768325077e3e945068cc70686033c6438e3d103a13842e78cdf1426253c862857f224211247d48041093d24f6025915b203e1e143a289e1127a25b429f8f328be32b045458b4d1f5217c468544639836002c42b80c5077e0fa42318c5b1336327c8268cb898b7306c06283eb0f5a0db450b8a1918b6390c5c34a1786da0efc192890b120a243c47489191452285c71e881d09c21fd45368ae116a62e1c02582011b661d04130826520da23f447f88ef177e05c486083b298b70efc1b68c79064a316a63ccb63209a2d6a231cc1b0016215c06283e908c644f464f8cb90fea28346438cc71c7a173c63c4cb9a2762bfa64fc36b06de109c0eb8afe98f30c941df8c5ba24a0d0a47cc03500721602231c0c506da118c01a803914de294c721858088c70db4231890f142e23e43f98b6291f3002c0628463121e28a471e85cf142e0db432188f90af6033c1df890f1452207471e83ed14e7243c50b8fa515c20db44868cbb00b6012c2708d4d02ee07244638c79177d295e2a38d3e91f7163c2908c1891f31fc45a944638016306c42b865706da03141df83e9064a190c5fa8cdf1f8a0d0c0fa80cf049e118c82a857b0afa183c3058077063e10a432e866d0fbe162c454c5231831118e42b86570eda183c231424f86da2d8c5628a8f168a012c3f98a0d1426013c643894f107238f48a5915b230d031660d800b049e0312430c5a118211d0e2248578849f166c4288c1083d739545ae40c598360c9400580c5049e0ee40f58b9d06de16545b290b90b3a2c020f5c3b9064a07ac5378ae318ba1d8c2ca8b630e862e1c100880b10122dc45ca85510d06258c4dc8bf116a51d0e5b1880b10122dc45ca8551129a0a1406e8905121a258c62a86890ad62e3c2a0c4491cc110de2368e6083d70ee4192836f1f4a41345068cc7068607ac06e84370b3a2bda21bc1eb06de0c941dc8fa5141a331c86e83411426253c505884b03ea1d7482a83b910121adc21b84490072317426685f30a82010401d8709893e2a2a2f9c0a9014644622a0c3250686035c6098f7d2226258c347868b171507ae1dc836f209a1c241dc836f064a3e945068cc7068207d46098a1310960fb43ae90551016202435b8437007240245628a8f16ba2d5c5af878503d6140e3168838886f024404787ab1ca5093e1f583ed07d21eb41928643086e2ab45728a71173a1d0c1b78fa5218a28345098a151886331c446894f179632ec6d1859516ca037485c8503068a0e8c5c481f710c229cc2f981f514e22b9455690551722342c3c7850b0d8e093c2a08b548be71c843a585f3172d1506250849f199a445221bc3eb07da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f441d8627131a044c407836514ce08fc3c289b0a0a3473c51f836b0032005c00a9051136a0dbc5218ff7006600dc200918b06be09da828c3b90032005c00a916520a227da8e7c36b006a006400b8015006e0dc45239165069e27dc8e6c3b920a144861b580350032005c00a8037224226cc1b891cb86aa291a8a5c19b033a20f289dc0dd23753e661c18cc5822633aa54fc1130b3a3312253c2ff049101be09a859b03b100e600b80150032129c5378f99136a00e401b913b153e1bb44cc8043132601bc35b513b894e17c45375129860209227ccc035006e311e1bf8354894f00e401b8c4714c61adc35a86dd094e1fb401a806f14963e6440b882d06ae05fa7ccc019002e00544fb8f99007200dc35b87210032005c00a84a71332452c50f406f80da01bc408880d0ee13e666238a63006e00e435a8a4f0032005c00a86dd0d6e129c4cc803507720d5c4da8f9913ba44a44fb83bf1022264a87cc38303ae108a7ccc017002a006401a803707720d5c4da8721004e452c036806f0df61dc43fb8a13142a3a144748cbb0ef21edc3da83070a72296c4278d990772006400b8015227610a44d981c1009604b4095833f0206098411383689e4309241b44c478032005c00a84a71332452c8e589b50fe2284c5e58f211f56311c5358a0d111a321c01c80370d6e43e4390875d14ce27dc52786891036287c1df86c10d861c341e283c708fa11fc2698f989e43311c53590f90f0a299a623c019002e005425389992296472c4da87f114263a143d68039006e1dec02191cd188e3c847c851cd8032005c00a84a7133200e401b83091e421eda8e5c035006e0de41aa514b86d60dbc8a54c47947228c441d8ccd107206a449744a78fde28346438c47094d44662e7881a9cd31dec3634c478032005400b8039006e3aac2e786b70e4220ac88c44a7802e006400a8381239a009c62389b1094e044c7348362894f006400a8017188e26c48e589b5239a009c3f78a131d0a294c5278bcb141a310c01c8037136603741b884a6a39b0e0437590fa894f1dec7908381006600dc8e68277044e1b0c7c886c70fca129a8e6c3070ef61eda8e5c035006e47261bd83549f33223451c8a310052220c6cd88ef12aa0b9438a84b110c60ca47cc4c47807200dc62351c78dba1ad28e2c4ff0a7d470e32a85010a7947062268bb6a183116c8608d8ca1f300e401b90f8a37f176c40f51bd998a26328ddc5510bb615a28dcc5390f7946de2f28e3ca36b16642be51b391b6081a8d8c50b0d8144460fe9110a35f1a1443151ad8dce20128d5c83d196a40f26b5cd6b0689424606e90909973169c65c51a98dde43ea8d3c77917b9268e52f8019002e0054533872b134546963c5888aa3471cfc82291a189ba206a8cfc0b702a53ade1e28eb6a33b00e401a86030afd466e06e8a3900523d3c2b5817d09ba46661e58869124d465e4268d3682ff006400b801502fe26d28cac9fd2327165c75d4cb9873a32e28c8c5ed103532ce6599148997300d40198cb8a31f169c65c43ff86aa0ffc1ab518d886612c28c5c0350066100c1ff813ea2d715448b5518994b6006400b801522b238f44fe91838b9e3aaa8bdc869124e0f228b5c0dd14e545a64b18a0aa2cb00d401b914f87ba0d5a8a5ca95148d44f617b83229e570fb4795513786e242e2898c5510ad1340e3c08d02a25b1e046485125877e287a890c0331c11447e11d83f706cd43164da837121891a5e64386971035446e2b283448d2f310c4bb86970acd446640d89f6a22f0dbc10091158d0626ea883c1d7085543ee019803721f5441610089baa1f70c8414050f98e961ada872c59b21bf215466550bf840228e4518802921be42fc5f850e38d0a1a1c42d5091840242441a24fa384023e8a86ec5550aa62ed27d1c45b17e20d143f28fa29c37006400b80150dc61bbc4d88e1b1331260e4c1856ea1ab167c864c39f1005431651f90c3806a00cc0a250c18fca15aa85fc6850d0e2eda85bc59f073a2012519ca330685424e88f8344a0e709644fb506f88b60804753506d85de241a82cc45d08aa2eda828c5e5103d40fe4b18a1c9bb3080c6ec50318eae1d5403b5025872e404e07b83528ee701cc038877299033204250500987c60f9403b4fe78aa23f527ddca2310393e564c1856a9f231ed47b6cc2d0fe10b9617281e305193b8610c86b29d0f33044f84e798d0641bc7324e758a7640c44b44e53937a2424728c6a11c871f9c1a04e1d89a2117a706d06f0d3d34fe10c87570eaa0d441aa818f00ed2ed60fd8bb499f733b4651c83b18b7089c73a49c5878a24e63a0881c89231a1c193897684b31cd4340877b107620e40d489c509221b046388e0d138e27344e4803109ba33046438cbb13e62fbc40e90870f6a1edc0be82bd110e220c0318d9b199a1914481889f12de222c186853b000e00f401d803f152e388412a845b01ca3b340948259155112463bd883b138a20e43408735008212442858c5b13e627c44de89c9190e2fbc34f8cff19da206c40e843109ba05f415e8bbb1272250c240493989ba089c0ee8cb707d224e442f845f0aaa1fbc4b28ae1066e2ae464fc37f06c12eee0208bba98b71dec41c850b0922010441d89c503521a0439a90870f6a222c4358967128e316c34f8bc5144a206c26c86450a75316e2858beb8862) (ReplayFast.packedGroup 6 0xd3e5068cc117e101be025907280d7178440f40378c5e20f201ac03914be006400b801514321cac4c9881113b900ce527803314a6006400b801500de27a401a803700d6430c4d9834f2396296c01c8a5f08b632e43fb8a0d1886006400b801501ba124c2b581030aa246f21a7c03914be116c65c87f7141a310c6608a391462006400b8029002a0d3c4fb9165136a0374860856f0ad613842f387e521ba2fc21a7cc87188600e452f80350032005c00a80370bca4734737834f01ba26d2035ca4f0066294c00c8017002a01bc4f4806b06c6040c08989b30b52190c01a80372396124e01c8a5f08b632e43fb8a15197628346218cc1147200a406e90c10ade15ac09384e10fca15548a5817717e223341018bbe80d700e452f8a4f14a6116c65c8019002e00544f487f7141a310c1f4883d00d627dc8b289b50926202c4c644938aa2189c2b58a5b01ba167451f406b99721fdc5068cc10072006400b80151346203c4c685510bb639da019ccb90066006400b801500de27a43fb8a15135e28346438a95136a3aec2ca8a5b00d60fa41f88a4b107a189c4c6919d231227da035cebb0b2a296c00c8015002e476454a8a4f00d60d8c1b0811903b2124c4fb919d1d5626342e78627101a21c45258a6b1e8a213477b4493902e067c1dc9183103d067e21384230faa216204fcdc9103d01be0198a4f1972006400b8015013e465452d803914be005c00a8019152a26d422d8493133201bc4d889c118aa067c2b349b18072297c22d8019002e005470d806d208a009c06f80d70e7242fa249c03914be116c52d8017002a006489091a91362009c34084931d32473a249c03914be116c00b801500322a544da89c118aa47444d980dd0ade067e2e885e5131a202c4fb41358a2a11ca04fc8551e2d01b61008fa30fce2fc2019ca4f006629bc604806c80df00e452f8017002a006454a89b50fd242448e88a3e80db005400b801923ae27dc54a89b50072297c09a89991972009c53c899319d60fc4036809f14c60d84123832300de20142c386d280df1dd401c8a5f002e005400c8a95136a04d44cc820106c601bc424885513ee296c39a85390f6a27cc8c989bd20f6294a037c06b100e10ac0d6806e826b006400b8015224246a44d88027013f33ec4004033997200e452f80330032005c00a80370fee284c5e5809f148609f411f90fb044e474c4d8409f806a00dc8e58a4f026a32e401c8a5f0fee284c4a788e9141a330400c8017002a08044f7845b13fa027c5f786a114c61a0c8ed89dc813f00e452f8201065e092c5278019002e005439091dd14ce1cac4fb884d0926298c0cf836306c2089c123825d060e3cf421581ad013d067e19783f107ee0fe4525809f0f3643140cf44938072297c249822706c2477e1f49162a3bb005400c80170072297c527845b13fa092c8ed89b123ba0d8411384939d9a124c13051dd8fda0fc41fb83f91496027c44c879710ae43128edca4f0f2a1b541138261009628fc8ecc599218527be01c8a5f0402006400b8015208a1a8c61387210d06298c4ee87951aaa1b5423c8227093209740bfc529060e1f7209ac24b197200e452f87f7141a25d46638cc10032005c00a802713de27f454a89b50402399409a87370e6a1ce44fb919d02fe120e22786850d4505fe00a8019002e26344fb89b5146200a40bf91d9068a0d243f48329064e05bc0be85bd0b82218c2838482a3b3006400b801502f23aa4406899282ff005400b8019136a1fb451c80291b3621a449391d502fe0d028eaca3100520ca4193885a82ff05fc1e541358032005c00a803914be009c65c87f7141a33044f789fd152a26d473289dd0402092c6638c870d4e2fbc350844f08b2298c3f3868706820d1409a88f9901227da09ac1790772005c00a8019152a26d4013803914be28e4518806d00520efc4e28ba91326366c2e783f119d6216c47c836101a2091c51f8323026a108a4f7ccb90072297c3fb8a0d190e310c66080350032005c00a803708b647548228a4722ca0d3c4f789f6a3ab00e452f845b0032005c00a87350e7227dc8b289b504022fc43f2856b01ae037c85f437582060dd2862c5470fb141ce23e849e980f1e7c6035051908e3c5a65cc019002e005465c89fd232627a41b58a95136a0dc451f8599002a006400b8cb913fa464c4f4836b152a431267dc03914be006400b8015109241ca65cccb9144632dc3f78a6f23aa005c00a801906d632e45118cb70fde29bc54a89b5139200e467d8a5e99730dac01c8a5f0032005c00a905114de2a544da8cb9138e476467dc9b306da290c89091a91362009c3bd8cfaa3b3414453791d586d647462cf90c29973475400b801500320dac8288a6f152a26d401c8a5f07e2292c65c89f7077e38f46d985db13ba203c4c64cb9802e005400c836b152a26d4424880123a226641b68a3f197202028eac017002a00641b58a95136a0d8c8ea899906da044c51f51d5a0a229bc1b5803914be006400b80151dc647444d891d5004e09644fb91d7909220028eac36b21f5474e6768026a3a300e452f8019002a005c89089b10d0233043778027149e3a6422d91cf93ee1a7c391918b90122772890c033006e234e37388d2a0a3448452d91cf147e41441b58017002a006401b8035069e26d41b78a431fee006400b801507d2)) (q (ReplayFast.packedGroup 6 0x284c50580dd1886321c4748abb0ace46fc40d844908ae113416086b71b6207d410c8ab7009609840f381e512c541b64198ddd15ce29dc05880ad0142023c0468a37012219ec312863315863e242ed85510fe6383c50680db1886321c4ba8567237e206c4c485bb107220f422b82c1034214248364a0f9066377457380b1015a023c0468091077247fc1dc8ddd15ce1574047808d0122480c90087f3141a321c8df8f89141e48163928e8aa4030ee490251f58aba47d41dc920124061c84902cddd143e2b9a901cab306d60dc41b98abb156e08642028a85176d48064198ddd15ce02c4056808f011a02448ffc67b0c663e246c091bea3eb1c844198ddd15ce02c4056808f011a02448fb91f50cf618cc7c485db1c7547d6507872100ce01a46ee87ad23ea1dc28fec37906a147de559836b06e20dcc55d8ab704320d428fac7ef141a321c6ee8ae7011e0234048881b0bb639ae4078f889cbf140428787b49bbb213c32b91cd15c6377472f91fc9bbb47345718e6b0e42195c6ee8ad30b2a2b1c561845b0fea283466086a7101209326eece6b016202b48fa867b0c4a37728f8c78317552e863708ba09cd7195c735859b15c539ae8fa88350772195c8f8859d0b2a2acc5638e5f0fe628346218cc723ee39aa8f8cad30cae1fbc5068c4323ea20d41dc859d0b2a2acc5638ac308b647c28fec59d156547ee36086c70d1a08c28fcc0b1015a18cc33b51f781ba346c6a38348a3eb17f441851f38e4637a28f8cd1b1cd542e61aa80c7176d346e1b890b901ba346a8f7c1c30c9d47b61b4826b06c547ae3f78bd10d4547a66218d30a3cf1cac35051e598661fca8f1c10b027d478639f881aa3bb16ec37f8838a3b725a429e51d98242193a6bcc7351af13a863928ea0a3ab176c40d5155820645528e9c0c70b1d474676885e513e2321c7254e878a72116c3da8e870d3d473e2f28d7aa39b166c32b4229861208a413150ef864e43ba8e5c80b1f1146f607b857aa3531a8c3f38344a33b2b9c12c8ade9dd302bc0568ee8991f0fc41bc80712336060c0c483b7084620441788c8f06a1466e1bc8352a32b0c843ed4c978dde325a8c9c7230e19462e1b284a706c546260c88d532307008c07e50dd86aa0d440c790dca2cb0d44890c3d507ae01da87dc35506a21acc35a818f09ea437616b8076994b0b8465250c38dce310285fc81b103e1cec1e18d9aa14f165c2bc508589ee064c03b4cd18aae33420c0c5cd102606ac0c08162a0e71e6c31c85269767189c3f78a0d142a397473b8975135e117422d8989107a420c32681a105de2eca7b8c5c30b7606840b88f70a06315445d25009906a15fc35783569f4726f44848e430d453d6e3728f45847a1b526e3c73f1b8d3cde4298f37084e072c03b4f3790a63c5e18f84249def0efc1e28edf87de24ac6cd4ed59fba1934327852d02ea241a769c84d06421f8a765c5f922b93b1e018802f0d4d3aee03189e30e893aae34c8e429d331fc45e88dac82d71ddc5944015802a05aa70dc0152011132600a84c8849f00541274c9b802a326a6e4c015206134fe00a8d3e88c700542314d13802a421261cc015187133ee00a90a6997f00547ad4095802a0252049c0150125011600a8044945700545154097802a025a023c015008d32e600a8ec6809300540244a1b802a286a62ec0151da91db600a876c989f00547694be1802a3cda5dbc0151d952ed600a8cbe952b005462e4607802a181a537c01517c101de00a80768eb300543ac4a6b9dbe284a533c4f508e1298e238857e907f189c41f4a5f89ce131a52dc18502c5294e3ba86da949f0b1c1514a4b8312108a523c45b1ced290e1ee840903120d4a51fc18d03b12536280894c94730d4c1ab8395043d28c622e8455176927f6116909f0d8527be3c886c293bb07fc0fc8bb6936f0e041f88ee2936b07ec193834493670e041b349b18fea2666689856a90c303744d144a982320d8a01cc6ef100d00ce42a8860805312a45fa4015806600541c18a3e802b00cc00a8379148d0066306915c802f012c82e91c5093d005601489b1144600e452f80331972006400b8015070a0e044f489990fee28346638fd9132620344e289f6936332dc00a8019002e26c44fe8cb90fe6464c53748f98f8619ea01ac6e519d100a600a8019002e00e452f8033197228e40148385070227a44cc82010fee28346608cc7006a0d241a080d90fce1a8435184df136900d665c8019002e0054019838513d200e452f838113321fdc50988e9141a331c6608201136228e401489b3068a036406880350fca1a8435184df086a2efc44188ff1276117c0258f5f04c20b7c1878e650e6a23e44ee40359972006400b801500660e144f487f7141a00d44bb8015002e00644fb803914be1a0c8c540359972006400b801500660e144f4803914be0e044cc87f7141a331c6438cc1040228e45188029006a1a84343868523462eda4d9ccb90032005c00a8033070a27a401c8a5f070226643fb8a0d1982080451c80290fce0c9435086a31326137c4d983c7136b366c8ea8483136d26ce00b8019002a20344fb49b18072297c0198cb90032005c00a80dd070a0e044f4899904021fdc5068cc11886331c1a283490fce1fa419286a10ad20b0440c919a9347116c627806c931b040c1b448cd88b63fb2249c77b0f79) (ReplayFast.packedGroup 6 0x2447474e9383ce2b3c047808d0122204c747cf890baa360a735c59702022b4c55b83851fc62b5c7358adf0dd22012735c1e7159e2b0c6ad8ab3106614e472b81e7159e14e44f9902a9caf22cc88e90a69ca31a048e74e4783de087a6e6c56f1b57033c1ac4bfd988633045fe4d95846e0d824beccc1198e394245fc02103da2eda12ac45b0bca35e2126c68323e504066d58a1311d228346638091011e0234126913f04aa2b8c0508a3702022acc1b8897d156e08046ca87e50fd244148f58341068a21dc16084df086a0ee406c8063110e22fc49f890315ce117c39a804b21fe3d7a6cac091011e0234126913f12fa2adc10081e7159e36ac5068c87198229dc0508a371b2a2b9c79889c5234612444418dcd0652218c2418ac29b9b28dc050825515c60244047808d049a44fc0f38acf02022acc1b88dab141a321c6ca8ae7138a3cc4660897d156e468c44184910402331c53b834512ee03448d74d958122023c046824d227e079c4be8081101a2afa4becdab14262f2c5068c870122023c046824d227e079c5678a77014228dc4be8f2b1b2a37347238ae7206a38544454e47870202bc0568e47107a20e41f4877b1cae10aa723c1e7159e023c04680911c27189c8e54dcd95ae079c567825515c636ac4be8d951e560244047808d049a44fc192810115660dc45068cc719821a5453b80af015602840338a370702359c6e686e503ea088c5618adf068a120c0ed914501a22eb26cac1e7159e02bc05586291a1620e456b87811ace1b9456f497d8122023c046824d227e079c5678dab142a26bc5068c87014228dc55f897d15ce3cc44e28d95010e022465a90830bd23b7a6cac25515c60244047808d049a44fc0f38acf02022acc1b88dab141a321c4be8ae7138a3cc41258a15135e32ec5098bcb198e29dc0508a371c26365439f8063110e2efc4b788e307020fc449c8ee307722b5c7558e151756070c3158653107a14f48a98497092a47ac36281fb046138563c8883b05d6485a6cac3711b29384e12a8ae30122023c046824d227e0dc457387351b2b287c1dc893892fb0f4c49cc0af015a0e046ca410192722b1c6d58a0d1886093412a81e7159e1a5405780ad0156019c0328383022604fc67580cf02022b0c55f802108b6226411183630ade373414083e90bca2b5c378883b15ce213474949398b323852126c25515c634c44be8ae703ce2b3c047808d0122391c2ea8f89101e09323a1c3c1127109364be8ae715b61cac3418e13158e391c2e78cc104aa2b8c6f4869f049a1d0a723cc8712fa2b9c40f8ea507722b6c1bc81e7159e02bc056808f011a024421183e91bca20f2709ce471c2539664098f889c8f0de47744e1383ce25f45738acf0bca384c55f4c8b99161fba709c1e7159e29dc050808f011a28dc0488dab141a285464389af1d4a425c56d89a71bcb189c7354dab84aa37924bec0af015a0f7472c897d04aa2b8c1ee8833106a2024426840b15b62b7c1a88a098d061c8c0fa8de892fb209460248bf90661c8441a8809109a36ac56d4255917e2b1c419869500ca01a44be8a090af6488c12a80690d2a20cc50480ad0156019475a8e1301f50956561885315be079c56785391e4a21245738e8f00d21a5441988bf158e25f41c88e47100a2acc3738ab700963ad485380cf089211c482e848b1296254c459858f198222d44f981030d4e373c12a812892fb22fc4be4f25917e2b1c34a8ad71e4a482a911cf97199603ea504c0231411482e419806500d23ad42cb90a72032332c238919d804603ea792c84910a6467245fc1e7159e482c56b88bf15ce3a3c2f2881b144626f44bf8ac308b62ff67928566917f482c56b8849117e482c56b884919320244047808d17fa44fc05780ad070a10b41e98c1b157d48861b69080a417488457388491c82482c41d5221a416096456f8853070a487e05780ad1b3210aa905c68103ce2b3c05880af0eea1dec9058adf15ce214c3ef8721239e2b0a90ec45d1ced486e27084db0ca948661be8350a42f1a0436152159cba3e22747c73515be1b8c74752138e561a0c6d986a1077207d41a852118baa3a92907c1ed043d483639c8d9aa4171dec56f88451d2547e622284729bbb1e0c3de41e783ce2b0a418c0b1015e1c8439587dd0dba2b4a32bc5e10bbe2efa0f3c65710ae2b7c42a8ae30fde02b441880b103ce2b1c2ca86770c4a20e43bd8ad7107a0fa43c18781011a023c04891f91f12285465d8a0d190e02ac7048ab31bba473455b8373240f012c8a94ddd9bba2b9c32b885715be29dc0508a371116481c904ca77014224ba903d03b230e42fa902c02102c5195e0f38ac70b2a195a418c1e7158e17e44184ee987e23ba20f3c1e701563822901c5ef103d48062f684570acd47fe36f8800a3ef0fa460651f58e7a207415c87b6a39b0e04771506d84260d5a0f3c1e715c621548e64a0f99ea46ea0f3cab303ce2b4c6988c87188633044198ddd15ce02c405780ad1586283c390873515be215c33d8d3d0fbd283e22d8d8d2182207440d86a70d0a1a1c2f682bd1b61079e5598a0f23ee41b48fa885715be2b0c0f38ddd15ce1fcc5098e85141a321c046808f01223e2453b80a1146e481450f881b02fa17b4409880f157e2b6c1e087791bb62efc41d8e5f12b5079e6ee8ae70aa2176c3f98e0f141a))) (q (q (ReplayFast.packedGroup 6 0x20e431486271f12204c55f8d97a12e3ea2418c0ab0eea1e144188ad69a1b2b8c0808ad3015a2b7c6868ad703ce2b3c3f78a15135e283464380ab14ee0284047808d146e02446cb88390f22203c7c485d51b4b207c32782c122963b526cbc1e7159e023c04680911bc92f9631385d50c9902b60568ae297832b8c6cb8bc11b4a2f9456f4da595ce040456980b1015e023c048884d0fbe1f8c36e88090f552f965f28ae69783079c56787211ab61afc56f8adb0a722f026cbc1e7159e2b8c0558a77014228dc3f78a0d142632dc6438e851e62369456f85390e761cf48968d971b3618ac4458dbf994a37726d2c1e7065e36940408abf1c260cbc0f38081157e02ac390810115a602c405787dd0dba2b5c6df87851c7136fe0f38acf011e02340488dbe9c27079c567808f011a02443ba8dbf9cba39626d2c1e7159e02ac390810115a602c4057808f011a024437587dd0eea39747c4911d101e1eaa5e0c7ef14263a145e0405d82022b4c02e86b11047356c03380690d7e1dc456d8adf03ce2b3c047808d0122208a55bc59f072e201235fc10115a61c843a98da480bb0404569805d15be1ba437586dd15c62adc6ad86bf06d60dbc1b98abb1566044c70386b703da462a35fc05d15be356c0808ad30dd21b7456b86eb156e023c6df8abb0d6e084c12486bf1c0f044c1be83648d7f04045698d5b0d6e07d45598ae30096079c567837906ca0d8408183e90fee284c50a88e9129e32ec130883b107a04ac35f8649094136fe02e8adf1ab6040456986e90dba1bac1978dbf15c61fd450a8cbb156e0404569806701221adc10e802503da11cc703811306d2379c2c94e07958e079c55985a901ba012c7134dbf90660404569806700ca1adc2bc857f043a16646d8c02101f5356e0808ad30e421d746d2405d9066040456980ad15c61bb436f90a715ae2b1c6d889f31ab6017263ec04b18fa21da02ecab70122023c046913f03ce2b3c29c90811b7e012c458894f094211fc3bd805d107220ec3de81a905c248226adc833214e2b5c0808ad3011e0dfc6ad4db1906602b457190a702022b4c36f86ed1c2636c41b58ad702022b4c0478d5b9ab6387c10982492316381c3bd8353082e487a6d8c0ad15c6040456986ed0dbe20cc8538e131166239c45781e7159e2b1c56b8ab70a7242041bf8d5b0096417422b844d1c3e07d4109826504c2462c185822b020636c40944e1f976e42e4010918a9c2722bc5638dbf956e0244047808d227e48840f3908101ba012c0948103070a33ac0408abe815b34b40564da581562b9a056c0ad03ce2b3c29c808f011a02445f28ae70e4a1cec39e8adb101e3e243138d9783ce2b3c89689ab14ee028451b8e9f0ca620e45df914b23e12f96404889983ce2b3c047808d01222b6c411ce131bb502b64f981e7159e14e405587b515ce202483c40ab9046079c5678899158e17940808ad314ee02b405580a117ca2b8c6d28391156e2b0c6cb8dbf1446289451388b31d0a26bc6ce8adf0a72373c43886550f6a0c2c17186251cbe06745d58e1f00962acc2cf81489c3f079c56780a1146e1284251847908ae2efc2c581c51c3d36763748c0a9b2f226456381e7159e04045698be515c6179440b808f011a019c0488069019e365c6df8a2312fe46ec2b78f890892203c35a86b70dd21dc26cbc0cf11322b1c0f38acf17ca2b8c4118391158602bc056808f011a02441a6842d10a636fc56f8a23144a14e44bf8e850f6a46ec3bc8e8b1f112f966c08dbe904743fc44c8ac703ce2b3c2f2881b10462264563836b0122023c046913f17ca488455b4be582022b4c2f88adf144624244bf81e7159e179405780ad0dda2f946ce8ad703ea1dec41d83e92102108c06e8d9107721fa41a348238122023c046913f15c636040f38acf11322b1c2f28e3d10462afc1dc8d96a23b040456980af01561b846b34dbf91322b1c0f38dbea1ff43fc44c8ac703ce2b3c2f28d88a1ff447455f8091011e023489f8899158e43fc06e91bb1cb143fe87f908115c5447687f8ae30122023c046913f11322b1c0f38acf0bca02b405583bf064a208451189090686033c06e8ab30b3e05241cf8080a1ff226456381e7159e3a4e2f28e3a94670efc51949398dda3a4a44cc89912722b8c1c4889912722b8c0808ad31dd3165c7a54da582022b4c37680af015636926f3c625195924e66f38ab30122023c0468ee9227e21745068c871132207481a83b912722afa6f3c899073204045698de7113243fc106893301d602b405591e2a1ff379c44c80af015643fc0758933070e08dc13b50ff91320e6405680ab0b320522774c10115a6226410c87ef141a321c40e8edf87723c926f3cde715ae079c567889902022b4c032802308d620cc2bc857f0b322b0c3f780fb1426086474286b50dd6415c56f4de791323ba455f8de71dbd369610c8da4a06b0efc40e4de79132040456986e1015e02ac6f3889902022b4c50f912507722aec815c2191e4b0e341a84ee99132079c567808f011a02444098f890baa360c76fcbe515c53aae75a80c717cd3a4e2d28e8f873e2012735c2bd0572097244cce6b03ce2b3c5718a77015e02b40508a371d262afc747880f15b622643f78a0d190e207440d90971e560ee41e085e9177e0de421183e9107632d43c68baa9d1f079c567808f011a) (ReplayFast.packedGroup 6 0x11242528446a4df1f7c3908d8ca4db0c6c153526b87f202bc1bc83f717820d92934c01d24b9498e1af92630db5499e3d0879f178149960fa9246a4c71e6c3ce8bc0a4c3236c441525f86f63b8a92ec48b091a006c024525b86f631ea92cc2471a26164a92bc4b70a4e13b42235255832203f28e2c49f238a128a929c37b15bd494603b846d0af1493e03981890a9a19da926cbb701fa01c410f524b86e6012c924c7f7197a04a2514c8b51451491e1b9804b18dd4916533857ea4870b3419152418b46407c2bd523f8436437435b523d96662d744db8b08a4770bcc19151a58f1a469291cc38319d548de3728ed2a46b03cc1a952338bb61702918c3db07b201da917c0f500ed48b61c48804a4570dec86e5229846e011a164c2c9054d489e1058350a44b1c846e8522384261ada8c3ca0d190e0efc19291611c79195e5068c87228a195c8c385038f02140a8c3c3ed2076461c44590be8caf45145068c87207620f465a862f11162eac32b90bea4431784483429f853e007290fc3e918e948561bc8f60a4170f8c1ab52098d122e928fcc245046e1bda8f9c7d30cf147c61e883cf00ed479e25589069e6f0fc41b0405d80ba3cda842c05d2109437602e90dca2cb01748b250fb80ba43ea00ac05d0029386e02e8e1a89930174264424f80ba093a64dc05d1935372602e8dc89a7f017469f446380ba118a689c05d1a2533ee02e8cfa997f017465f401d80ba007200dc05d0035007e02e801e98bb017462e476d80ba1db276bc05d1dad313e02e8c4e97c301745f04d5980ba35625dac05d17692a5602e8a948c0f01743034bed80ba2fb2537c05d14dd014602e805097ab01745ea407780ba01da3acc05d0eb1478e160917aa39f080c5f782c10681472e02e86050c0201da8d7c18b2025467e34191e6a3270b4c111516b80ba014413b5147870e3fda89cc05d003e44e2890c5210a4a378a88fc05d04323b8435a84f521b9447633c867d09de153287fc05d224143d602e8015202542ce16b82d506b14246079838f06a542062f28ea491f31f0447c507980ba007c8a34ad780ba0d9436b8ad70da941ce23f852d0941407e02e860b0c1e01da7f4c02117f60dfc0638a10914b227445240398736214c01c4fdf8a3611142634f89822e0da27bec20d1ead2ece72e85d10aa21dec5d94c1b8366306a3e7c6790f9e19da7adc48d0a8e41ca78ec6811b193bde36e86d49d57215c8ca4e8b83ae19f273ec8ef1b3539ee2e085bb0346467a73ac683174939c618f842c9cb301743ed87d9063e15246278a951069045608a80929c83153433a4e3980162c6a713c2591655387602e866303aa2f843ef4e138476357a060c0c102a531160258c449127166c2c5464988b631c2157c2470da903562f28ea5144a275c5ee8bdb143a24d47428a23137a289c39586831af236dc35087b50f6e11540ef82b10a620b747b28bab11e2255c85e885f055e12c40a880d520d60f0c32488929bcb14840574ddd90aa2c8a6ecc785165135be49a883d107216ec17785091add35ee123838506c1356e81f881a9a1b2ce41008b0499b701c43114c39967e1cd459c4c1b8196058a602cb4d08b639f25e0c05d0036093a573c6810d3d05ae595816b164d2b8e78e8b590bb62d9a56fc23b06c12b6e02e801d003e006c4fb4ad783722f52569c30101592b3e08c858c815b0174056443d8fca10f2027c32f009d010e1258042954f0db48484a738aa229ca040c32f01011e9637d8aa68f471cbc6ec461d8f4602743d246198c3201cc30e4ac7815239d2561c3c71ded013e125804e957f1a046bd49dd805e2772518c02f146129ce1928a7295770cbc60d4ab3805e3df253bc03f1fbd293e192916a946f0dbc882499b814a43d24a6ca61203d24ce3419192886f1d7c21b48998f3a3d6a41fc0a9129920ce020899a90630e0488f4823886638720f4c2b503d11afe17c90b28a57146c8fc41e783de293a080c05d0036007c00e8a1a81632c5c11f8b8e815f017466d40ad803a30e2055c5e51b25028610e86b6812314ac1a2408f916a2612046c1f508921ae2034cd9906c1019e1dc80cf06a5017602e8ac280cb00841098bb680bb01740808ad300ce01a405080ad08de01946ad86bf0d521dc44248fc280cb02840808ad3016202bc03286e910a61f8a032c0a103ce2b3c047808d01222b7c0328adb0ef202ac57388491c82202c41f8f8881571c9405540658122023c0328ad715be1dec0f38acf011a203c90a406580ba01a4056846f02022b4c05086df0d66208c0808ad30dbe20cc03289330426165c75a8805073a03ea411c1e700ba01a4056846f014220cc0468091101e190475540ad9046079c567810115a601742358ac701421124047808d012202b4429884915be2b9c29c80ab0bca1c9456d880f1f1215447f48be4815b00940808ad3014201740478067012202b441888990f521b7c40086b30722326410e48998886009404780670e3e2044151483183ce2b3c05080ad15be14e40808ad300ba1104224808f01221e9c7de8ad71062128c80c8f4d1cf62aca418cadb03ce2b3c56f88b313e622647688ae6815b040456980b1015e39c2050cbc1157602b456f80a1109a3012050c0ad15be2b8c0f38acf14ee0284047808d146e024457380ab0fde28346438d0d15b61cc439988311076)) (q (ReplayFast.packedGroup 6 0x2df45a98b8f1732144c775ceeb1da14abe91892aea663354c17d440b8812102c33e50b596662aec58f416ba16a1fbc506883b190e05ac71e9330a67b0df41aa41b5837206d40668092a67313cc99c8476a67748c41ac53299bce4ca293ac30324e937ae3958deaa6530bec279917326524ce62b8858aa66f13cc2384d359a6a2a8a999c6db1d614ca617d84f308ed4c5e4248c10a5bb212480c50ff863e4c0256dd0ff06ad0bee40782fa88eb2e1c96e8b9c85f7204c405931705f62b6c9948474a3a73ad42cb91d2a6530fdc2cb92d12615144e5a08b95173a2e649488b2c88eb11d456d82fb26520fa463486ad08da00541f4851325a642d43f78a0d196e20ec643816b264a2e2c3bd8b928a271ab4236801507ee11ac98b83e90dc24c9c04b932d0a2615d48c2814b0b9a033428f851b25294cb60058b3d1e8e2cfa994c3e918d24ca200ac379002a0d42994c4750dba4cb2992d16316760c941df85af20694c2640f85e516be3c7c5b052fd8e4a2f0a56dc3f7262e11d417d93250dd21b7c376933526120fdc319863d15b649ac97e53098dbe1bb4374861d070a173499493090b36462c60d858700e6153c29353278f4e0402992cde72649461698f918510761fbc506891b21a2336459e8779167d4c9623a86ad262e0bec99383f707d24c9499693330296173499ac4e7088611ba999d0b526661fbc8c253098b1a4c242c5518596822e545cc8b2d064a1c948c25333941a20ec48d816b19b24cc659d877b167d4cbe0898117008a16a4220858aa65b11d4356931705f64c9c1fb83e90dd64ca4977854710ae19ec20681d508124bc48c5851f2657306c2e65329978230642c95327a5ca0de4273835524da1732992d31707d24974694c59306be34a2991d23106ad4c865a08b2d064a0eba98fcb4315762cba98ed0b906c94c6e02d8a3ca6332cf43928b3ea62f026c75692d8a62b166c988d2f325fb498c55d8b33167a2cc459d8b3f23a22cda931cb2b164e2c745918b2923a22c7a60acc15149111d6409880b08ea0bec9318de726214bae6868b1a8a274bf49828ead0a264baa989c59526154c461fb92fd26224c2c2cb86f0a6230fdc97e83e92622413c2e6926d1d694c4682785cd0df208fc93f8bc10196025c2208d28a60b4c142e64dd99bb22c9a987c3791421498e23a82fb07d231a4931530d90a63042968c63d003e006c65c5263a4c6214c60885751d69498e97e83f70892405c931930b0aea1bd4028832107023ac41f492d30fde2834509891b17964b440fa8277044e02b41af859306aa11e424380490d8a033459d8b91164e052c66c530b8b1a162c5e09309822e121c0245263a4ba498c2c953078712200a982d26d0af54bf604d92fca22f002c59e8b3916862d045828b1b0e56445a981cb970f0a2e4296dc22105b111d64098475036a288223ac47525b54c0642687dea4db032493652ff9502207296ecb8f04b22e62510c05308ee008c51042fb90260bea8fcc20f05b10bee8fc92fd003a0bec05792dd0d5a07ca97ec1bd036a17344078eaca5bb203c8fc8ead0132009401092dd08e14be654092f917114bee14e81f2a5f32e5c3918b9aa5ef458c5c152f5962e2d040218b2ca5e3215c3ef52d9837a06d42e652c7a5ca03e41078076a4db060c0b151f990264b1c96c86ad08da4b9431e880f25e104c637b91f924da0e041b28051026204dc2bd52f380162d0a978c09d2242405c02892f11efe49b637b91f9070207cc9368276a5e344841f486eb25e2173428d858b0b2a4bba978d01707d2410c76592ef80162cec8b18b3ca243027404d8021101e09140f99121054e01c40b185cd25db146c28f8de2a5b3026c409802500420fa4238807309ce058c96c52df97124b7c5cd4cd9864a336296fcdad172d4b1e01292c725bd4bae33a84110ced26664cc87eea5d31a2436152e796be1a245ae52e5a46247f2971cc3717354b8601280210b9a058c039846ea5bf204c012846f0136008496ec07302c64b6e1f492d998d2173295fd2bf16b54b5e75886a30f4a2ca41008b12a5ab0e3c80952d3972a458c5c752d19d6220ec96791eb199f333c5ca52cf97061e145c052cd972a39545c74ec19d822bea965cb831caa2e02758ceb117061a245c052c9972e39545c852c7897211ba962c31b05b14b0e12c8b76a5832e5c1268b88a57f17945ba52bd8d0647aa95dce6516114ae62f28e62a56f13b423752b589b24522959cb910bb62daa958c07300ea0f9a745c8571d1547968f29216a55f08641c68358a55b070c32781a7834e04aa3c4c22d0f121b0a6bec8571af94aae39a8de8a5530c54953c3f708554a9619086e504fd228e451857ea46b01dc9189234a54713cc91852a19832162a94fc32d12c54a7610a8358a53721ec02651b581ee46d294cc6e10da93e6e0a68f9a95372c045cd8a9b16fd4a5e00d82471f114a561af86daa30b0efc81a9185075d4a4e089838306cd4a461df8f1ea51f15f454480faa51b08ec1b346618cc24a32938d2710e194a3632d8578a517043c1b352898916012276bc48d1dae0fec1fe8100a50f1b6c3cd879d00394a1608c83f906d149a624683f907ee49a2941c04b1e654a060e08a15135e194a93fc38118f549f611f838124f71b9493b5279916a443c1b4527795ae473293ac2f50fbd49ce0c481d8a4e3) (q (ReplayFast.packedGroup 6 0xd8c1b0824526d932e6827847100e613cc03a86e30dce32e42ba87fd26d532e62bd80f1101e4ea431f863d19724c9c1218c9ea4532f0c5c151d39e8e2e5a800c0fb11ea09ac0b59229269e413c03984f3275a165c2bd93a90c7a11cc2c791d320014eb69a780750dde214c1c888030aea4dae1aa920f193d48a607d88f504d605ac23884f30b2e1bcc914857aa687096459c533b95762c922e5c24706c1123e07d88f50b4209ac247904f08e213b42e548f580a609ae40580fb0d5a23d4236826b0aee4cec2fc86e90b9e203c9a1533b87224cea135c8f501f605ac9b5859704d615ea2e5c63326b909ae36f838506c62a147fb85cb0232410c2e6863d04d54eae5dc8b9a8b9714ac2e58692a6d723d423686ad25c94c162a6809b0a2e4c1247ac0fb0d5a05ac47a8d53266a01cc03a936b25621bb4374838506c20d8c91d8c1b084610942e688551fee3d729b5c6ed0dbe1ab49b553a9a65616329b5c391274504060808b5c9e2b2e6c2f28b7a82034dac5c840fb820203ec3018d528c0b18949cc40fb820213cc07d86ad0c0a1b846a985770bf24eac07d86050dba04046a985f90aee1b849a084f30b9e1ab4224932300162cc45828b37167e2c6c7d285391c0a284c312894f1e2a1262302c101268213cc07d86ad0c0a1bac6a985770bf24ea49d5cb412646002a9d4c5f92646002c5828b3b16363e945098bcb101e171c59e93838b164abe23c8c3a8c0b040427980fb0c0a354c2bb85f90dee4abc407933e8c0b04049a085cf02d6354c37b8605239617e412582ad10b20c6c9c183b9274a2d0c5568ae517222e6c5bf8b550ef6381429c86290c561fbc5098e850f7a451477353a59b02207a9c1c19f084a0e640ec8f5d013635142398590a5df380c970c38108493d5e0878bc0820303ec08086dd0dd64e0c40786ad02d64b847ab93a500164bbc5438abd16822cf45828b3716762c6c3c286891f4a20e450981a90c522f2c3c4892ea74b03ec407938302d61ab408086dd0dd64b8423692e4a5c34b843128633274a4e9e0058b3d1caa2cea9d2c37927473fdc70f52e188de01cc99a92e10b9a306c2c9836908e6027412453a18f0a30ec6d0883900820bac28581a920794e7e2d191bca5a72c5c969804f16594e760568bc106cd4e6e2c693898a4211ca890c7ef184a41727abc6330b2a4c14756851b0b15323659d9035164d04c639287b682034e0c40780fb0d5a05ac08086f7191a0e045428a2b221204c2646d33508de01cc37b9353191a47b2080c6ad02d64e2408b804522423ab49938f57020216242c3930525c14e269c48cfb06d14e669a98838a72f2bf43928afaa72b2cf46d08b3a991b306c6465393967e2aec5955391967a2aec59440cb81960112646cc8d0b994e3e4a889f8a71b091c9c5cd3b0db54e261238368a70f002c59b5383901e03ec04d8ead04ea4e0c36e847318d94e165a18b370bca2cca9c1c80f01363ab413a816b23da4e0a13ac1bb04e94e0e37b92850c7e0464367859284eb06cc2e6419f833e09d4214538181ea49029bfc2cf07cd4df601f86c6a6f70eb40d08154a6f31ef415d87b4a6ef0ecc1d782e7051d4dd66098a4494570e04515426984d2108a9b9cb79018a2dda9b8c0dd13314dbe7c58acc9eab49841024a1b933205ec73b410182023d5450d536d818e01129b5c5e516ed4d865ad936116c94d9659f8e3d165505860b08092a6bf1cd481a40fb81f605ac9b2935ea6d308541a853678c66162a9b2d1cd0de148a68f68d5f018e48a29b1d03516454d865b0825916b94b0e5ba92c316f54d7e07d86f8a66f0efc1d952978b1e031c65c5287a4da0d5a135c36306c201141208bc0849f1e7418c92f081f709ac0b5847100a601cc94386e523da451c2c285c70af618f431f84730b1e045c127925301f54a1e37a92870c7a18fc2c2929706d23b7402352878c7a18fc94b8cb9048a3b742c4928684d74cdc0b5826aa6bb173433b81ab260909ae82784710b9a01cc2768c1b06d20d8c13586f51dba1b3c3668247008e149c0b0801aa6b7173460d91eca6b30804597448f8bf2123a9abc021043d02ae5af80ab16f14d5641d9353a6a61dec3bc8b8aa6a72e343c28b92a6a30e441a9534f8dd211c298ad3150b154d265a7905d15f505ae409880f02d54d062b88d52a65b2d0471e8b2ca65317fc03b5315837a18f4057801f06061b6a0b5cde702d50bee9a69319103505ae99486ad05f64cb4011802508861104235880b268205ac36f86ed268a4c542c5534586fe42b470f4d29a68a2d7a0b5c80b0d5a13cc9a48d2902d61bda9a6ce3d22732cac7258b2882d7187440585cf07d2162c2c981b9265e0d6c1af81130cce01440b5852704ee0bd489c4d2987d234a29a3cb41165a0efc9a3534ba65e164a9a4d3310c462a7c2c9835b176d4d0699682fb10164ca423584410d5a13cc37586dd07d24d042ff80770b16199c33483e9181a406a9a3cb6316822c5c57f8b2d01ba0db41928982a68b458c5ae53418c464bbc998c19103260d5a996d32905f613cc2e793310bf2180c9a0932d0d5a00549a1c6ed0dbe002c59e8b43166e2cec59f8b311dd6392a996c6030bf215dc35685cf07d24cb437b91c902d64cfa996c6e10bf21ab427983e9002a4cb29a0c2fb26624ca435686eb0dba0fa42fc92ef09e6005299fcb95173a) (ReplayFast.packedGroup 6 0x252932c83b101e204c5098bcb07d20d84113939507d620e40d48cb316222d347fb93a324ca2be2659c361044e189440785ab1b421b1c56c8aa1169e11e423f858b207a3fdc32185a88817202c409880f0b5632cc572840b17214f4e59d878516794f46078857ea79f2e4c5bc8fef0f694cfe2f785ed1b3508ce5a98b8f17321dec5a08ae11552144c99f8a230c8627240b193991076451423f82329a7f086469f86b6a79b042c02253cb8d561d5486e53c99cbe142c4f989c918754f1e6638c87206a2fd45e3c721178d4f1623f8c3a90ff4d4c2d58a49150e2af45a18b3116762cfc59e8b1b10fe0dc45768a9f166e1fbc6168ed090ff1c943f888391f2220ec29c85350a5e06a443f82e720794e76049809506f24e729e1c0d114ed4f061df83250759069e8a581a6a77f0dbc1b98aea887f08b421f4f9d87820f0c1d18f9d1f514eee1e183c114c22a7456a83e907da20dc7d48fdd16ee215c1dc83c107860d44213894d043607542668076a743255c4ad53258d5205aa205cb9716322cbc979836f0c86102c3f84cb38b5632cc55c8b1b16522c9c00586430fde102e5098bcb081532ce3f785ab141a284c65b8c87198e246c5e59325001638f481a864309c24e846598ab508162c4a659c3bf064a013c7ec836f22c620ec41e8cb518263c9c56c8aa119654c965098bcb141a321c65b8a49157a2cc459d8b05167a4e543c29325187620e423c850b08fa18940d48a770652164c4ff8103022602ec9258aeca7432c449d08b8aa7630db409453a1809e4c92824c62520914d2e7428ed0a68f2234386533987d24d52998cb450bca2d22997c5450fbd4ca62528714a50f2e5c7158b9a8cef19d420e8676a46b0e3c91a52298bf64ca28f9c59d1d1509a61f982689eef0f147bb5117878a207a6d2c83d10720bbc9b78aa114ca2e5c5a78b5f16f217946d28dba9e431e444454e63911623f41874cdb8bf22a324c8c7910d81225e0fb83270456225a2e3c4c1003d11de03a8cda88174e848b1426b8b3a075c8f9419f8a8e102a0b1cb8f18762e5207dc16309e6067c0b580fb0dbe4a1c79040fb901605ac0cf8163101e204c07d8441267211042c586dd08d61b8435684f30b9e171c13593310b3a188a135c46b0d5a13cc8c4932282d748a40b184f308ee202c0b5816309e648a4731881304d61104356819f1126162c31187fd0322064c1ac880f222d05ae405881304d611040129229033e058c0b589910dee164c2c5932f09e617fc335866900ee0c6c6c0c38108552646914881304d6067c0b1816b0dd613cc220858b0b9e11249a585ff0cd2199c2ce899100ee406c1dc92310eea20ec6c08b2f1686013c58c4d81903e36049a349918bfe19ac334899100ed4ebe5ac853916894e9e3368428a50f45cc349522982c615c40cf84f3245245cc2c5522988d64ec2790c6df08ed398e37484769af72d2c9148b74997310a43fd84229443214c40145c7a7264bd498f8e63272109d65968b9d16820efc65c419f8b8e058e0b593b1088611040b1880f1016067c2e688131e4235ec44982752782288213ac44300461ab488b928704ea3282790c443004a204c2e686e90dde1b8c6bd8f21144135ee2208692833f067c9d8880f02c605ac6bd5185a5f246145cd51178dbe1bb49884d7ba74e18949d791171af61bca9d3c63d0c7e007a9c6c5250f4d46165cb8b5516ca2e249dd8b7ea00340045bc4ecb9d962a8c59451178dce4e62765caa3208a2c4a52dc29500ed09a618c8428833f058c0b5885318221ff42c2836282c74ec40b5938d222e110c405816310b2173440980230302110413486f90b2609d452d819e84d34f0c0b1c4430b9a204c0b186f9277e3b2a0b1c443101e204c2e6802303021104235826927821b8440586ad029616ac52d8163250e05a42c5859d0c864c7c85a92f5230a4e4c9c887ef0ef21c945068a13142a321c7428cbb1e3e392c84387b70f6a20e42f68307057233340d484230c620dac4ce931b177d09a62e681810dee4efc37b8a5b070209a46af5117a7624e340b593a70886202c012880f10261734011844127864f1437293c102c601c410f9287222d4f162e681810dea4efc52d93bca78711ac9a5528794b64a1a9a5c441004a4d2a9e0c27518d947ce8f98676a77f09d48f64ecba4da3b2c51053a7a762110c9c688130b9a008c0c0844102d6164c13a8a5b10ae10a43eb867a9e43026413a8f20a71b4ec49d3880f0c4a11049cc863d0c7e4e3400f53a7a762204c40793a702d611049e0863d0c7e4efa9e0c6f50c7a18fc709801ea74f189435684690dba1bac31992e5274d4efe00f879d224d4ef6190838108454eee34187791d0d4ee658f8201161141268248b94a76f08ec18253b59caa2e0a9d9c201162d145e28b85250fbd4ec640980faa75f189436f9398a75b2c443c28b1299732e545ce8cb9170d4dae29085250db5090e247824300392f663928bd91e3d4d669ac8b1890ff28345098c87111a3a1443f534f8ef22e6a43fcf1f1c961c940be87b70e1e1c4415c868f10fd3c5678a8b60a64f223438752fb879a4b52800c5e516bd34ce2f28e90997334cc3d248f59c2a241a247d2fb003903ee405826b01f605ac47a848f20021b8c373847100e601d42798cb925624c9c3fc85a50ffa1094213832301320762993c57b070a))))) (q (q (q (ReplayFast.packedGroup 6 0x36f266dc6290c56425c6cb8d9b1e4220ea0b5c18127da092c2d5880f1d6205ac5688a9917024b3c5a58cdb170505ae40781811d624fb412585ab02d62ab45728b91172e2d549818cdb8fde2834509888d1796368461d916305d6142c419847d0352223c4ab88e11b52078c118416b9b9a203c0c093ed0fde3ac40b54c8d96520efc59e416b941a33040b58c870b56204c66d8edf0e5632345068cc10e563b1c6438db3111a1e1496991630e1e0e8c55e4edf941a321c59e874306423e7266dca0d190e330466d919f1b6607d476f4cdb941a321c59e874319b53e765098bcb141a321c56c8aa114ca2e2c59e8b29234238547ce8a0d190e38f42e78325077e46845328ad91236331c2ae8643240645243e98f2702e20dac1b883af15f60fa48834cdb94262f2c5068c8715b22a845328b8b167a468470a8cdb281618a43159097120d480e31288570b2a19d27ced40b0c5218ac9f443d587aa3c7610a8f249b9b203c0c08eb10b56373452e8ad115322e049678b4b17062e245ad87ef141a284c643888d1796368461d916305d6142c23e81a9106640f447889570bca36ec40f87330e623e7425892649b9b06044078eb127da16ac40987ef141a284c6e68cc1179629c45568ae517222e5c5aa8b6516863c746d08c3b22c637c422d8db70e5e50126e6ceb104961eb45068a13280e33046218c87129e4ffc7588a0d1982501c9dd8a131796321c621832f1b9a4fe4a0586290c56425c8408dbb192a2b645508b8b0e8223d26e6c32f141a321c66094071d62092c3218dcd233e36cc75282bd240537363218a0d1982501c7588b4f1be236340fa82bf1b994ffe9ff94090bca2d3c5948d8d138a500aa05cb7716f2296456692d2a8131cac7638d8d15824b4c5a6540585d607742858bbb280a256a6e6c32f1d62092c5068dcd2406501e5ae8b5f158a29449695203941a33049018ec71b1a2b045a692d3169d480e2f78a0d19824eec5098bcb12361cac40c8ad914ca2e2c5a78b3d1b36220c9018e1517e223bc46d8f79040a0cac1d64dcd990e310c7528e03169e2d7c1c6845b1b99501685e8a1aa8071cac39f881915b229945a78b5f08b617bc68d8bbf280321ec4b4804d23894ffe6608c43190e3a9440f8b4f16be2ca45f8845b067e15ba9fec81b206a4e129fdc9c51b354fe65068c8716622ccc59b9385167639449fc881e9b5707d46d553f98e7e28346218b311666292455e845b0ade05e48f153f790ae319a9facb371c7a2c8a9f9c39903ae10b278ecb9116aa3c745b24ded808a164a328d14b0ca114f60318bbf12de2eac29e8deca7df30fc3a093eea7e31cfc9dd93ef974e36ea9f6c1810de947e614d91f8a7d73e6458d53e99e62241a83cc01b20f142562f79094a7cf1e6418c83f31c3a10a29f2d09f10760b84175825ca7c7040c09353e1845a1e4490b53dd89c21a7a8d0cc8719821cfc8d08ae6a7af010401f86c4a4071a045098bcb1c2a20dc0d492170d8200fc285903ca3c30f1c9014e178bd247820b5c4491c2e05aa723c2c71c8d4eee22e873f0d3d249e4348927107220f43c58fa907914d6e283918ca5a728345098cc1190e2f2c8cf87a51d4a36cc61d8e1522c60af426e817d1775484e6608c8724254a461e98834a4cb0b9438a5049927e117a659c201233d328e081812a93d3040c1b2487f8f0a102e51189c90467328c97441819016102c407818110264c942d586f70466412410c86b706f63c948e4922b272a0f6c84284eb0b9a306c93683f923d90606409840b1682203c99286eb25a60de49ca81811ec2472c9e88077197e084c8c589e9183612f47db85890b990606407880b0816204c5a086eb25a60de45c78b95173a2b845548a6d16c606045be85e50f0a1a2441c883b1e5618a41f483eb1966271c643888d1f3a207a0c0c40b264a203c4098b410dd64b4c1bc939510ae4f7c9148379153e18cc032867b2316075408b807713d212f40c0440b9016203c992840b24ca21fc1c68219272a1adc1aa83510ee242140c784eb1026203c9aa939907d218949ad487f8fde102c93293251016204c407838110fe4a449a98a131d0a2f2c9aa83e91abe089c13390390d6e1c843da8cdb26e64f3c29c8da116994a463f7880b101e4d4c5068a13190e2f2c9aa939907d206a41f58cb317222e2c59392911719499620586f6a0732e346d08b9288171bac4058813101e4c942058379272a1fbc932930320723d848e58077197e15e42bf82132316306c9b684bd0b0a173281cc80f10264c94375840b0f5a0de43f7926527a628544d78cbb142623a45068c8727ae2b5454e8a6116222d345c58b5d0f1a1e2c81c93dd107a4eec40f881d0bde17b43998fa8a7bb4f745a653df90ae0de42a487d70a8e48c49358424a7bb2ddc54e8ad50b562a7c81e8af906e64f529ebc80f10261eb41bc87ef24ca4f4c50a8cbb142623a45068c870f0a1e3c3c88ad9154229945898b4f16be40e45bc93d7107a2a7c1f48e1f15f60d840fa8227248d40e62f28dbb212e3cac40f872101160f0435b8903207207d41878f5ea7af203c9eb8b4ea7b749ac1b153d7953e4f5c9ecc37315f54f5e3218aa115b216ac54f903d15f64f5602581a6a72b01d491f526590260de441c883b0c4a0fa4639836124ca3d843b68c1b0d6e086c10991cb00ee09249e885cd097a) (ReplayFast.packedGroup 6 0xb4c03b4c09870a005460453258192060c07e4e8f8b3e3a3a988c7e917920d4a982c025044548fe340845b209d00564058014a257253c2515119822e462a856c00b1675413e8bb85668467116c753401582c642b400a8b3b04664c943768c81209e0204593504f8466058c8569325214e0dfc300923f239508ce1198015172242b45c68b3b02c62e0439a904f16ee44645939035144a2d3474285390f6a203c9a9504f8bf21684640904f01f613d4982935ca23300545c88233171a2e0439a816322320e544078b4d17164d4c29c9213225542b600a8b9116ba2cec1198163215a2c9c4078b8b26222e341df8f1f144626f48a18b4ca62350ec5c050ad846600545c68163101e2e2c9a990e517221c945bb81011cb614e45a6401582c64d2c99280152622165c8568be6a62300540b1934b0dda08cc4d0880f262150ee3768aba8647109c21683f7064550de9c784a0a697058c9a58be70b2e0054119880f0ed603ec856c57d018e42b4947534ba69626840b1534b84664d0e40793431e2a461412c92bea6874be48c2881b268628945c28b4b16ea4d2c5c153ef8ef62e6a4fbc77b170900564fb816306fe005499293952396429a00ac16313ee08cc00a4cdb81320fe41248c9e802b203c3b580fb002a1bca640c5f90b4215e200ad0a70c02472c10a801493ef203c66d8b970d1208cc5cd877b02c64fbc3768b1916aa4c941bf90ad268a2c04032821b0096462c08b89f721ca2dfc29c8c8108f250da66dc16321ca08cc407816306fe369466d8b4f266250e643f8e4a99b708cc0b193ef0dda203c1bf93531b4a42b4032918b022e01149a2821b264a336c392887f103a206c1dc85cf06a603f40c185cd0a5650da66dd0ad167a29945508ad91626506c5bc8afb1fde012c72d873d0e7650dc23c84a11296321c66d8838a86f0dfc2c584470ff2130425e926b00ee48c4a088426990332043604da5967e2e4c5348aa515ba2d845bd887f1b4950d68ef8ca0a7df08cc0b193ef17362e245b2877b16aa203c97c864908f2224c8c253ef82c608cc9f78b8516b62d2c4078b8323a22dd46ab90dea81f4db450853ef8466058c40792f921ca4d0e12c940f16a239445bd511984661bca6dac1f51b6937369a18b3e8467203c1194d0586da386251dc45b06a60d4406781f51a0908ce0b1885302c61ba437782331b9a2cec5888b8117162e44395859710060dac1c88b27077e28ea6e6c233286e058c37791191b9a2d0a88cc1630dd21bbca1b823327de165c349847922322cf4665800aa2331cac3c28c3b18e2271c2248c872232429a9f7cb391b9b002c3d2c597199508cea1b81630dd208cc5c08b7717162d745a68b910e56116c205d081174e2a8a119d43702c61ba475886ef08162d0c5cb930317122d545b29019070a002c70f81f517e226e45f982328817058c37494370dde37343d28a5d15322b445c18b3916ea4b3c1c2840b1b4b36ec3988dbb0e66336c72a47a582c61ba437794371b9a1e945a78b4916621cac6dd800b14460e144de90191c3e07d48cf47a582c61ba437794371b9a3ac43d687a5167a29945508ad916262de400593ef27e2332c1c8859f1c3e07d45f889c1178a26bc5128cdb1b491e9622d872b0f0a1e9432489b913822f14020847908fe11f45f98bd712a228942c58da117b61c3c6dd859f03c62c3452c8b37286a2bd26e6cb3316be2d6ca18800b07223732a1bc89102c550d682e929f099f133c4b3853ea8671e145a754318f0a2d7aa17c2cd05a610a2518c0df146150b610d86b6a85708648e453dd89ba4f72a14cb250d022c9aa13c38d1a7d2aae3448aaaa84b2af48bd5423835e06e40a35421971a2e040808e9684b70a2c12d541f86de2862a0ec57f14220d5410791caa83740045cb541983aa19eaa0bc7371b3626d41a290270d3a15aa711c77f0f5e388c5d54a3181ae28c2a0ac7371b79504e58d837115d9060685991ca82c7058c0c086f0a82306240c58352a81f2d8412c8b64a81b02ec071540b909a20d421681d117694a7e813929f10b5502623c8ceea80f089c8f2540587da210aa01c3e910854ffe19289629c3b0c643cc8e1ca7f31d949f6c3df10694fa68f883f3085140be6608cc7205e25da9d0c02101f9345e42e80dd1a2e2832969c38d042a09da966cac508b617ca965c8f112ae0b946d452c9867626620b1c80b02c549961c092039b2a2a145155107966e0c945914e2d8152029432a4cff87d22a541c09196924f1a8c26f874682c7058c40792cd101e058c0c092cb02c6203c964818102c6203c4098eb119fe2b5454e8a61169a2e2c59d872b0fde28346608c871b8e480c6d990350786249a67fc18127da058c40788131d62342c3f78a0d1426330464391a1179633fc90193d7107220f419087750f0a4f4c56c910704ea3ea45948b790786215c40e93df1c59480e3a08de9057a2072883c325077e28346438cc71236468471e8743107a256c7d488f102f605c41a38f9d83f64dda76fcdc70fca48026cbc33b0ad509d63a18d9682d70c841c68857246210920b1c18127da16ac0b58aa915c22e3c5c38b53173a1a044078b950e561e1476f8b2d10262d0413a903508b2113c5118a251392275c0b1870d1076142c9d084b09e431e8c5d389c49dbf2e3c3c28b9d071a373690989c7046536f62b7856701be)) (q (ReplayFast.packedGroup 6 0x450455a4317862e4edaa6bcc27171153565c48cf11721534e5cb8b9b15562e42a68c21704f1533e5cd8b2b077e2cfa411c82317c640faa66c4dd09ae1932a65cb970d062e22a64cb2916563c7c59742f185e2079a831c21b20c5531e44590baa98b3ff43ee51758b4645d2651c479092a328a796c31b1e5937e62948df8a9872a4409f421184221aca5e8c7ef17a22b9aa3ad23128e94dfe213937f085553065c48b2f146e2c62a5fc51b1d5a1ac4a25947ea97b1aa407d52c1a5822e6a9b1d363166d29ae3918a6b0fdd2ebe5d7801ea9771b3c22354b9a27a108aa5bc54b0fb952d65ca8b870e562e72a59c23d25314b6e15592daa9631ddc77641818b4a46f407b8397030216941cb8b9f01f62012a57c76b01f53d163d08f4497bf2f7c806821d00ea11ba93bc23f071249da926d24d142152b6371944e9ac3358400e4c1d983a21c2a55c5210a4a1b4a17bc2f705e61b52a54c2f905fa1b52a53cb8515fa2c544308b50a94b123444954a384022c1aa50cb510ef22d3aa4fc489088d0126a4a80af17aa1b52023c04700921b5a5d7c489175d52764248c98a937007c00e8deca9331b5c36983010f4d525e5b0877916bd525636b8ad30da5146e28f851b0da5524e36a85230dad50cea198b4ca87b2144377943ca9232684080548fa8f62c02a46c6890e1d522e789876c9e3721443778f1b287a0142a44c2d50445521e59c8b3b167e09645a1431386264fa2a42c35300ee520e0c4842ca9030144140547fa8ee1ac42758076a8fb1cec29a8e5aa8f72be457e825915ed51e639a8abea8ef1ad416a86b0a8eb086c1ab5473873e3d2a302ca7d26c9040630288532032204c080863f0c7a0e1460894510b0a02b41b246059026203c302547181ba0d1aa28c31907ee5142a18d43116b951be5328aa115b2241aa36ca5d15322b44483546b89ee1dc26f6c0491bd93bee1cd88531df55156089838b28aa3fdaa34c317047609fa865cb9121962e22a33c7e910c151963958b28a8c704645e05461903e2074a0d872b257d517e06e812ca8bb089c0fa827aa8b71db43585421a8422e42a2ccb7516f62d248a18b788c0b18140804ca39946164a968c63d0c7e00749684adf87f62b7aa2bc3891e9534be0898d2ea8ab02bc1b25453808a011c1b25451885610940c581d88d7b1af440f544f90a6307aa26cffd0fc5512e03980710ee15126038821b14dd511e3768395223d511635b80fb0d6550ee224849ea87307143274e27964e2c947138b2ea86b2f8497854258dda3b82701cc43190e380c4bb54179c6a21c2946c38725194fe66708b84a73b1bbca1d4f1b87363c6c01c4df58fc237d43ed4e878eee3a1a9b3c9d712c14d6e06f85e70ad14d1606f8568a66f1ce41018bee91031e3444050bfa07642fa88cc02122314b4631f92d0a62b190c040523387b642427c5c48b2629323e2a8923287af0f5c64749a79f16269a988c739282d14f67c5853c9dab3e2c76a4ac79d8e2b1a78dc8571e3510f6020843c9dcb3b1c7724bd986f22f6296bc69525ad31f61b68c7ca5a72924a124e63814e398a927c191249d010e1978042845f1a341174e1d8cca3872954c09727391e2634487889cb3215c72c4a33864a28ca67dc24719f549c618d92d2912f1a3444b50ff8eca43fa931c325266d46362ca9366a3130e049544dc58b3a3712877c36f21dd344e1238d12a19f21349fc4e1387ee384a268c4d126b542161bc8d42a07f13448c64f058aee462252fc44314bd3bbe16b90848eff0c942f2903f1c7908be3bf822f0d853bae05b93769d833ac44bb41018202212400a8c1e9d0f1c8c7434c09a19e1f8a17dc34327fe2412080c015190a0e146048015100a20042cf805105f65104429880f02022e445cb8bd9286a4d1488c8587008a086c7758da58d623c142234101802a2004429880f26a636940808b77171a2e2c5a687250a72396a6d2cc09002a2004429880f05f65104402859f00a236945bd8b7917b24d1488c821b10fe50e478f85cf07720d4c99280fd0b9a01cc99a87710d61369660480151002214c17d9441100a167c028935317b24d148c591190436161c0228da51d821794a1c8fef1cb61c843588eeba66a11a4918807706a6060c773c1910b993b065788b4516be4b9c58493af0e4a3b444f989f111662234938905c97b30864792841b05010bee00a8801100a167c0288853101e4d4c17d8b4317222ab45728b7f165e2e6c5aa92f3172e14e40218bd925d2089c13f840f06c12f669a989c913e64e6479591450f7a4de43148ee685f7302400a880110a6203c9a988050b3e3bac93182fb14b22a5c59b8b77220e2dec5bc83bf0e4a1a2478f8bd900863bbc511828b05120a1c1868965217a23fa17dc2fb26222cea17dc5e524c60bec1df8325144628944bf89091d0a3b0406e83470ade07d422486b49dd70054400885316662d745ac8b1f168a0efc4078b6116be3bac9845443851636a2988cb3f167a47445984e039c064c42a20c21321f550fe27986b0a87b169ca1dc39f100d4d7616687e2a68707d41ac49fb90ea27ea604cc09002a32127e4c8550b4e3f22430c36d10c13c6e190827f050207b48c98223085a0b5478d4c0998124d0c961d2c316fd4d0e9a18c0917222d745c08101171a2d3412ac2550fca3a8a8c2c80f23094d0e6049342a697) (q (ReplayFast.packedGroup 6 0x1312acfc1f51c3d521612587ad0ffb167c3fe859700ca1b7ca4887f92232387c66d918b0126086c3568587088e566ca428c9f2b3b48ec215559ba8220762a42c3f124d60fdc26184b72486205470d9484898b092c54889c90722332ca8f84c5044e0d941b0841724d60d441a982130d5a4db42438f010b15131636f839122322ddc7d093730d8e4f2c23c959b04261ab466d8093088e13142c584c30c81566e70f8f599eb24b928e0c5512376159c90080db01a64702910ca0d1426321c8d08bcb103a207c70a8741244156663c883eb1075506642b9418ab2f203c7ef871ea01f1a2c80755958916564e2c586392a97163caa5858aa4a3407c928451d8a3a132aac8c6b30d62086c2368076ab1f03e4307857aab1b1de457d44f189e21dbaac5c2d5043d5626a559494ab0f189c5a4558596ea189c5b455839d8e297267accf50ad956065cd8b6f16c237568dd85db1ba955fe5b4957d96de3e245a347a18f3e1e8400d552381e6421276dcedb0226496a9e8c0770c360c6c9f947a78daa524c3d34edb84720e3411f925b24be42149348095022e557c07e86db0f3e49f476d44eb8dce55ea11cc38d012e13d427584f727a208e41ee83510416548aabdc84918ed55e63bc8b988e3b09345b74239812e13d427b93d11cda0e34abc8239041607cc13c871d0ed509e6372832104f155e604b84f509d6548e049844709120256935925e8127024c04a4097871a3d849189522812b025c04a801aaae71e5403a874f0fba139440895730e3d55de3a785490fb155d68f883f5085155ce35f893ca62305f49885571847e1b9449e556f873a167c403556d96c6176c5b8556b8f3a1e6c00d55698992164aab3c5950b1555964278a95084d558e1be8ff6aac303e403b51dd941a25d48ee4ed5aab63b5287ad1bd236a13cc87a4f9383f600344da834102f23e4aaafd299008e08fc5d08bd503720d9293bc6ed24ed556e41c82ef1079514e37186e71575329e1cc8ca6a55314e42ea8e5aa27f0e44629507989ea15e2786c45b15dd37b64388d199a323ae24c9c7351e0d02b67868b5a803f17b400ec7311035006e0569453145641e400f801d0036264c6f683e9009e4aa489f5199868a0d040bc82c123312f06a668566815b2f04056955aaabb342c3c7850b0d8d27be3f383270652218c53b89ef111d556e1f88368aab331cc0054a2b803e007400d8a2b07d237b2aabd0831336193aaaac38104fd31963778c64a8a7007c00e801b070a514aaa9c0f503a605026f6c01f003a006c41e86251bd917162bc85c5088d55462798eb4aa9f54dc5028b72821b04440868d610089552e2c481bb292953d6a7a954aaa9b036c2b4554b982e189caa4ccad2a8f0e4464f8c732a2b09149265513877246fa9c1c5d10aa2116c2b38c43135254a28d7c849235d3e265ab8b6716e6545c12a4f7d97964e0a023cba1091608fc370949325323e240238edd1efa518a724ce490fdd1e1e25687870e1943866438c430aa246fc40d8567058205e426f8d9b10d2018c450893f13c6544caa380e106724384a8a8976aa8f003c05c869708c1544e62185510ace137c4ba845b089a1d1487080e1017202dc4bb8703191d4386621856709be4384a89885aaa8b003c05b8c8f1312141c25951af8b4a46bc0c091b5237a13cc30f554390362e9c8224fbb9ca63eeaaa0c62716e5493650880c7249928e642288350eca2ed43b180f90afe28e40128470aa7f25bc8e2553d96b22ec42b3553b96d22dcc3958b6caa7346ec2b5953796aa116c5c4553581fa064441a4d5189163ef217bc2f71aa154ce31d859b0b1954c63718c0aaa5f46eca96c08f025931063778c40aa5705bc8f155298c4e21c2a93c84917cd54962e790a6aa474da403b55219bb62bea983cb37166221c459f48fb8b2e23ea5f3c597260d23ee47d8be6a51f3064349520d8afa4a3c063802317ce4e242c747378e6e4832a8fce2f08223fdaa8ec21b00ed546e23e847f175950e62eb9438aa332d6c5b485d116e9545e5718b7316fe17445b25515a1c61a3c3a2551389220c9c3a2869112ed54463738800aa1f1b9c93b550d9b6a15aa674cce917420fe45ea550b995e007aa84c6811bd108f611e831504fd4a76918929d00ed09f6105823704f9541e771823f15ad54162ac8976aa070dc419480d106895406660919f03f61e8c64386831d4a36cc9ee8337078e25dc4418cd1229153fe1c88f60a35f03e41cb85a5235e0522a26cf3d2899526e2c68111293553f616a8076a9f72cd481a8b20a9c72d045198b2ca933058ca5e90a72921160e31e858329310b5ea718b6285a30b4416b8428a9f305549bb4ee18dc23b82a7bc7310e66220a8c8c73b232153d63738deea9e709146f087fb06c153c65b28b61275e396aa77c7610fb953b636e86d2980b2e346028b80a9d72cfc59c8b43270a3a42a4dc01b29354cfe0aa81df076542fe81d933f217d360e97c8d82a9d31a0c7da54e782aa0eca163c2c705490e4e10c839306a14a6611f92988e531ca418587b6a9cb116c4cc54e396a6116c5c34bb196b22ec45ba52b996662cdc5a18b3d25722cfaa70ca6f042e01daa6fc8d90409062e212842b23e248c416b818b07cd53765bc8b751646399458653afa75e2d82a2cd45916b1536e18f87daa9b304ac5584139885204e421253b79572) (ReplayFast.packedGroup 6 0x312a7f2c06310d61e0c9bc4fd5961a21845ba4faf96662bb45988b0510c22ce2681cb0116ca340c5aa4f73964e2aec59d4e3595d62aec5764d03965e2c644308b88977b38d48df4bb796ea2de43918b7a94732aec59b49e99fce15448bb484595f22dac5bb8fd5164d03f64a585391a063eba022c4ad23cd00ae4228c110b2e211480c8045101a2ccc07e934116b6574c37793b9163e1b8c5ae8b09168a2b14528802b0f5a2bc41b6804b064a1a047c2896311ca271c4dc890504ca4f843518fc51b460c3c22c8bbc81fb0e144228c111016574c3779341210a03f41ee9255106a374caf8939b241e2fec7f48133176d2246192897081fb21149a0839107ba350c51c8cca808b157440595d30dde4d044228c11070a22449cd804513d20f748428351282204ec9ab80fc93d3011444895d30dc64d044048eb1101a21141c2855d0056202c377901913d2089c1b095af07d2100c51f95e3106a54647f2872112e23834aea8c552bb53b06a018362808b4b7402242a79ee616ea022c80b0aba22449cd95d30dde4d04adc83dd044a2a544068809108a0e1495382a70dc63044015911913d2089c1b0836503e64a141f485850b0e011400d8c0d24ad27a64f4855d1d623b04a8c8fe512ee271c3618da12866376483e8b13154e2de27f2c55d2bae441c2e8944c9d833ac42ae95f30d86271c6218ec12a7a159caed8fe493d32e044f48b4cab732114ae983852b72157437186ef106a57d40c892dd223203f2afac385108a109c1f495d32b7220d42e7889110122034015880b0dde1b8c9a0908525ba578e758855d2bc657ce75894331bb24f4c967845b064a413aadcc82d2b7122464228890abe319ac73855ef8c222a52af1c8432b0a578c4b8904f18aa576c5d855e3abae441c313944d968e513459055db8aba116c7868b471fce2c727f2cb25064a2ce24f4cb271622218457c402b9016578c42290192bca574c37795e72bd61b8caf693412bd21fa43f68c11070a166c88c8bb72bb60db401582012bde2b145ab8b590aae27a440595e316ae2a3c56295d30dde579c9a095e904020db437195ed2bd61fa43f287ad102e33046638e210d460d041a28459058203644068b330fd21f94811888319a208ac7f249e986da012c45688e512960984839822713d24f0aaf7c7e90aa22a9c5b355ed96d615445ae55eb968e15445a255e996d215445ad55e79616154458455e595e21544579539b80ea01c430d90ce976f421492a939b176d578e4228ff2abc3500c2154a398ae628e2aefc45b169957762e8904eabb72c842a88b1eabb3026c04c87aaabaf2c141928b02819b033404950d7a1ae2c92aeacb7916ce2d247a98b58aba7211460f544d864a2ccc4308aeca6831ba442287ff289a1ba43ae86b3059a1ac44228d9d100209bc10e802508264d0441a544d8eba1ba44228c632899574618082f30fb52576283828d11ee2574045862f09a121be43789f29c834474039818d1c81573e0eb8857085933ee70381131e1633eaa28c09928a132a61b18ca91e7306b4acd42c5858a2c0c0058b0507e20dac1b88f3888371f7420d87d8a4732c4c3958b0e9d9311ac35b4cd78fde335c66142c596060dc4574836b1d92215cae78ff68217108cae88071058a0edc4098f0b2472042c0b255d1a4760d82764cae903ae2c0c76495cf0856109c167923b06c2573e1f88abb160939c67388c4e9d932ba40eb92a71d92006c2a395cf084e0fa441e862523e5573e57481d7254e3b2400d85472b9e3bbc79c83e9080230349784ec99d922ba2ae7c1d7254e3c2c00d85472b9b167433f4e7187be39c2ae5c8350802145a953c319254d57264b189b912f62fc4ae3c33d0ad557160eb884d071e0f742169233063e2ed462795349e1b3c3457855c386f23d8410d82132b2201dc04986f725123edc25b926b18e6172ca314dc18c1a3702ae0c97313b154d61ee9483909e20d29cdc34d2a6937be3768deea4ab0f745da87cd29060d4a063d2550046031c9cd9296ab7f1eb49d78f90ab7b03b404955bb8c4e4e629e1c36d025604a40e193c2ab731f3421655b790923d32adad51d06a156ce42a8c76ab6341744a789ad1b493f3e3a58fcea6231b9c747528b92e6248293dc23f24f5297e1c3928a81cb04ac09680b501c90bc63ec87db0a8e297c178871e8f331e5c3cc801a9a3721745068cc7188603741b887392b62266468d87e9262156c606e8371136a1a74a81834902fa4162ad7c1af035a0da2229c85f08a62efaad6c5cf2831553e1c08cea80cf26ac4d4897f190e54e403391beaa57204c1d0839b101a54ac3768e311a12291455c8b2116562cbc58e8aeb0aa2189c43889ab135225fc64385692402206c8df80db23c554ae406839b10260e84a958b51168e2d5458e8b4b0aa20f344c983531446033c4bf9538aa5755f4ad4952b10e240849b78a69173656944bf8a231d3e206c8f191beaa5715444d589a912fe321c4ba954f1d72300c900881b237e16f4568952aaafb189cabe9584ab572d445aa8b4b04b22d32ad4cb6f1f122da2ad3c97b0ad137b65c68b4d1bda2e02ad2cb511d722e12ad1c871163956865ac862716ad03be0778092a98f18aca634da596b22d5c9d78be48e371ac41bf94410432462c10d8d0f18ee024c2c38447104a1c6c6ce8da4a90b283c8ea44c5a90a)))) (q (q (ReplayFast.packedGroup 6 0x162c2c6848d01964db408a857b0036182c80f829523e20edaa96c59d202954aea968568a9eb2dfc29c8b9a9d0f190ca954e498aba53d23fed0e50ff91e1e3f6804e82cb1794724415f8d063a1a078c6890f0d024e078809282af055c049411782be024a07fc1170125039e073809281d703ac04940e981d2024a064c0c9012502ce05980928047008c0b24021804203fab07c02102c95796af395eb20ba5792b06cb19248e2d52b05caf115e646fc58056099616176c584560796022c649258b54941f283c8df55fb841a45aaafac5510bb2115c73b50578c1e45740c4904683a73c8c6e840ed901e1d4c3a596071fea1d4c40795fb2c0e074c076874b0e42545c3768e8f1036288c5128a2712fe3a144d78da52006415c8dd80dd2be9581e0e996058b36515aafdc1d32be7165ca2b50d399c22d326eecb2115762cd20e9cdc903a60e142cb8a890d5220120e9c75301da1d2c0e98811263d074e3a9880f01da1d543a5872103a62cac59090d3163e475441d8a2507d23a143db8839060e189c1c28ddd03154df62a8875790222cd20e9c80f01da1d5c6e487550e961c840e98b6116ba42d45ab8b450ef64aa45ac838510aa07548f8832283a71d2c5488753101e372439095fb2be657fc8ea8a23144a272474281d3157658049be960390222c12b00c26d15f94df63bd937c83a72be40e98e2ea6fb421c3db830926fa57f457c537d99be2aec41d883903520fbc498808b00824df2affcaf32bfb169c80555f38e42203c07680dd290a2c2c1b688112be557eea8b881b144628944bf8e852bf603748dd9057a0ae2dbaafdd5171036289c4d78a251d0a400c13695fb20af2dac82b8b66a0072bbc57a871b200557ee511897f0716167c0e881492bf3033c8dd5057a0ae2d1aafbc1d5208d57d68698e5d164557ce5908a331669578e10981f2abbb189c5b550dd961a189c585471b95ea189c57940ed9b921d541bf93cb21ba1abc918835301da1c6aaedd2b316b955f6216957d084d57566748046aba740d46dd8b1eab8717946c855b9966e2c8c5bf8af516b20374519836b06da557c58655af8fde33845068629190e4514a63536990ba2be28f4ca131d0a1ed48a28839107e20ea0aec15d0125180ea2095bd06a5009e5cc87e72baa2cac1ee835103ea009c301884f2a6a1c84adc91e88c0757545958d43019e2dec3018b612b5e28346218e810ba24da2ad7c7ef1731180e5cc87ef0c064da64058b6ea3d337a45c24603941a25d45bd8b992baa2cac1ee8d4301f220245c980f106a207d43f487e70c4e31d472e86030b861bfc6f48b8519360864ae146038752574a013d5d516560f741a881f51a86205c5cc87e90fce2a9453485cf101a2cfc196832b2b5e2dec8f4861518ba180c96a936901e24b1c156821b16de2bf458a8027170a0dcc21787f310c637a48f589df0c4e137c8ee8746ab5f213cad751e996c257545958d430b9e033c5cc91e91d01575619295d3901a2cfaadcc3dd0ece326c10c81d52aca55f421655af87ba0d443068c4f059a085410d820f085a075c335865d249a1632ad2c7e51036157c34f557d85ea490a8a6c0f721093fa611c8ee084db167c136838b18a509b685b928904da0e740898ceb167e402c5bd90191fd21bb4548951e9fd352445b7862716c22d445cd85db0aa22e3456e8a69170a1bccad28fe90d024fc422d8e51049645344bf832b1d4e1d0474f8f548cdf2a448c746618cde305a136c5a52afa09b45cf8b2a84db55f42d28f970cc2044c1c5880519d609b459f86ed0101562607b933caafb4a2408988fa8cc3198480a426d9f2e4a24379839d0226547c1368364a927053c4835489810a021c3c951af9726202c34195dd16dd19be1cb859f237a46bc337886c9a0f341c1a052898716167c80a8ba329122a165429288a913167c5d1848d202a06f4a2a40498092524ca559488aa8749a41fc86d72b1252261af9258a6cb0f6c2115289a512162476e5311837a01226b9c5d108b635ca8a6cb61229a2bf49b286e70dda2e34a488b51170a1a045b78fe70ba2154462a8891167e2034a448b9aa29b2d84a8c8b6f0aa217442cf9473170a190cad28c5526222e343408891167e451c5d1901507fa4532a8cc59f28e6534e4078822a6cb0e241978b610c862bf48eb8b9b1e2a2d44028948916de52444098b3f299e4d941928a23121251c40fa88d2a9132a9453486271fce310c4bf89a91446193c8df81c3078a3b529e7c8051026005431286e927314eae41186ef2755208e9fc91e710161dac9d580fb1016320496192f91046429c2e7881b144628944e48e8525f24d4cad593cf1ba22e34a26ce55289a30ea411c80b25864be441153aba3ce48b62cb922c90472e2440593ab10162e6c5c89303172e15742d5862527921a4c23c8cf318e2271c4e4888d13e6534c3da85391045513631284790d2535966b2840f24bd4fe68f393578b2e45da111d489044601d460453418b4a0e7c8d651e7aa1e524251fc42d084a06bc51f5177871246b288cc23f0db140ce24586d29fd31aec32195172b5655f491f93f89fcb2d1c8e88b6c9897338c59a4bc788b61cd4aa149ef8a72364462189a90caa071432686290c5626044a78e8512f62fcc5648a9314aa0db4430804b094241745b484310892115c7f2894720661dec4f787b5178e) (ReplayFast.packedGroup 6 0x590e5a7872b1695554602e92f916325544597963d86de52d4b1dc853203158e61fb83f90035589e9359562aaa3017497c8f1715225544a5a8b972ac638249348cfb16fe3894a9d95172a821fbc5b2855123b9554602e8b971722477cab14f1790a6305a02ecf17295a48e41b6946506e652d41b592f92c4e58e403a83d900ba5542b1ccf17247252b41b994b525f20db4429836b1f3e5194b138c9f261a483c2cb8e1ea8cb5194592562787e2214c7cf962726193c5e97c8b1916020db41b98b2f296a54c44298ccb1e2e0fc4b13c59729222052aa8c8532a6201d41ec831f25ca372c107959b231600cc9264f1796022c6497c8373296a214c1b68b2f06d655441ec8f16aaa32c645808373296a0db45978ca1193e4be44298ccb06d6483c2cb90b8a95b2bec3958af6a7fb215c9188427084a075418f807685f30f341eb837907e233ac1b081b3076e0be40f882c719c906ce9fe81b32c1d4ff606581b300454ea62ca848d0b154d0607f858ca363342c3c791b0a60f337c910511b95ae0d82812c45b0fca47ac6c68201040607ec81388791b36138426d856f094603740264f8ba2960722625cc8723c130e63f78c8923c130a62ce8ba2983b1e3c6144c0b8e4220d25cfc1d710ae329a272c69b2235021e4d08b3114422cfc0438b3683e70fa4023408789ca14e45cf8b43010e189c59a880f167a1c943bc8e5a810f288459f8b3103e62ccc5cf8b431bb6021c5fccb3d101e2cd25cfca2127522cfa510cb9f1b1e28825cfc59f0b362bb45988b9f144607cc5998a210dc6302c58d80dd10a62cdc0158b4327fa1c845fc8981178a17c459c9081167a1e548ca8b0506da01b25fcc1f3166613942b78e6f08921ac459c4b9f83e62ccc51086e318162c6c06e84e512fe39bc2f88b38883b16845fc41f383e62c6c510841d005621244048b3f19322cf45988b05173e2ce43918e65198227c40198bc3166d2e7e510841d10923f1a20eca21083a20a636f96408d971124251441d94421074a568b3e883b28849ab8c4b15da07cc58d8b0506da1eb40198b3100962cfc59b853909ca288435d8abd150e2d0c61c96271cb6288c5138c870f0622bc4d792ad260e0b4e41b80fc83e71394510837f2a622cfc0f9844905360b4c2ba90c319963f8c5828b390d96374c4148b431af21a0c59e880f08391b2e51081f305a615d4a9890c3160a343c14d8449167e13945cf82d50d952e7e0f982d30aea2884a9890c3160a343c07c829b08922cfc272807709ea1b2e07d841d966a00cc5768b31166e14e43138c1d20b90b4e51081f30b2e0dfc1aa835305a6430c7f1821f004a5544238429b86fe4d042d28f97204a2a4420e886c83e707cc2d28b9e83e7165c5768a2106fe2cc4a988b3f09ca1aec55e8a872186332c7f18b05214e15f44138b431872206c5128a27190e3a144d786cb012609141b083e903e62cdc6e791ef061203f20f9cc81203e2054107829b03e51b2e5108ccb214e343c4138a890cb61b3c22385c909d200cc30f465b9996343c1bf953106c2122c7c586930db6196c3654fafa4ce1c7a272c4e5166600cc7d754a59a260da27d7cb371f5e2cfc0158b430baa2cd451095310dc6139459985cf0b2e4a247bf863f25a255ac1574faf9f5e2d0c59b93a99016202459e87792c713ebe2728b33166e175459a88170f5a173c51083850b2e429c7f1880501f6203c3b54e4183da0872625d289144113962ae84e50c861744b1e938489cb13948728b368a9b15ac047812889cb288462586df0dc61b9c58d8b370b9e166c42a8faf1686176c59a8633294a19d4720854d09ca4ea27d7c55d10164b7459a85511f5d312e6428b36810f174443889ab135225fc6438975010d28865108c4b0be22cfa625cc4b13422cda625cb3b1896288459d8033070a17c459b8b3f0b2e1decb1d5641870a320a5fbc6e917ed58fe2cb8d0e9b9b11249064a219b9a2884b1ac5972619373659d8dcd168658d4b1ec80b166958d6b1a8b3700662882b1ad63516752886a488b352c7a2cdc3138b330ba2288459d855116721a041c28b3108b633847538b3f03ea214c64b8e1f25d558f65109491166a2cec1c28b330aa2166c8728c5316362d0c7d78f1b1b99288659d839d0b3e314c5a18a211b99312ea488c4aac7758dcb1cce5d166958de40793ceac6b338c59f56338b4a2012b18c1fb205e1242aa2c1d7070610aa90ed3dd24391ce639c81ff20f51326703952d04761322043ca490aa217442b4881f02f2159c40d84df157a0b046cd8955116e16f42dd80b70866054c04381a10dfe210a043c5510b7a16ecaa28153010e12cab17ccf90eba2a5482a962d906a085c62751158e464452b15c5ef2c53036c70748f5a34223d2b13cc3910354e2e312858927155896315914b0c9d47be31591eeabab1b84aea50e1988643848dd56238652035c1a2502f8fca1fa48174453a1561a8434f81fb08a558866e49590a643068c0d49320ac3f073c33d5123a246183407a910b1936494410880eaac3b06ec933561b822a055c06655078702541ab0cc5a30af6442c07552a98e4a1de495456178a9a145431c858aac2b11e4b09c6250b1514762ca848b22163edc2c5860b0a3958462ca96110c7218ec00d83130af215ec23680ef019247c403b8295076d0c4e305901f0cb6197418956118b2a)) (q (ReplayFast.packedGroup 6 0xfb4744416ba45207540e78a81064202e442b86431bc202cc7588d1d02fe4bbc2a4854700ee05ac028801b055a51943fb82db141a284c6438bcb27ae46c4a998ad917064b845098bcb01663ac440b8de123624f5c3f68d1d1502554c0b1953b2442554401b555386421c84ae89554aaa3378468e922107da31b41c08adeaa671cac72a916318762b440d48bbb207a3cbe2f08f2e9bc302cc6f052ef95020c8442b87ed01661c8497887e30fe21dd40b18a0d2c86321cb2b86750b9e4bba970c3b925c148a6540832110ae48a46c052d78b9e364a914c3e915020c84390883b0eea4bc4070c5472c7102e6540885703ae02e4b2285a301c24b5c8ba8e8b063e173c2a392292c72329a914c0b30fda2a04390881700ba1bd46c987db221e0ee4181842881c31c8454080b310ae075c31280b92c8a168c3f680e110721dd4914867f2036407a914c5a310ae15242a386f515221f6c18f831900ee006c0dd955281c32a0442b81d70c4a32b465340b981c2046c05c86251502215c3f680b30e42058c31b863500360c6469d87da81c3075c08d8a8110ae1fb405987210172058c070831f221e1f6c181954481c3046c05c92290b3a19e205cd643102e02cc3f78a0d190e310c7588d1d2a7646fc2ed855123763ed473b817901720ce422d80e117062b4444f94f6a5af407c8ba518f88b60e742a885a7287a2a448c780cf0ada26045e28ccb25ad1f260e788570f921524aba4c6d967a1cac59c499f878e03646c981771a99070e0bb812c82ff1cfc3988b828167070ca9980b302320da411f92390d9e0d8c23c8c6d2c860e1408c8369044e0d8c1b58a810e42205ca5a87f5142623a44a7817f1e1652b20bfc04b04c605fc25040b3816654cc0e1848d08f2590c54088171a26006c1b4836105b6040caa8811306d61b8c37294ad296a48e402587f52496284c50a894f19761284095915309b633344cf40b3aa66070c24684792c862a0440b80b31a26006c1b4836105b6040caa8811306d61b8c37294ad296a48e402587f52496284c50a894f1976128465a883d0256136c0d3899f82e63a22059d53302320d8c1c281c3091654cc08c8369047e48e476e80b306c60dacb218817107a1894b258813022e54ec0668627019e267c997564b902e52d40e1953302320da411f92392c8620f431282271e1631cca569465248e3434b25800aaa6749a40e1499f823216340cb88170c8654b4a998595295a52d4b2287f3249628340848c43114e46ec65a883d133e18c2b2ec6390c76006a88ccde3206603fcb2e465f8dca44620e1cc6d1bc6590c54088170cbe040c08c811301fe52b481980350db6449c371923900ba089c1ae835f003652d402584fb0fea284c50a88e91976098c094812b060e07040b9842b0846215c1dc932f1b26070c27086472ab63a2232fca810e42205c2c9858f0cbe4cbcb2f83e92c7218f463a953aacbf1c845408c6d0b26163c32f932f0c4a205c89395e92a76598400d819718e65194b21881724fe3c2c942836324720174a568227070a52d43fa92471426285465b88390402253c4d78e9f22b62e0caad965eacc31c845408c6d0b26163c32f932f102e449caf4953b0baa31cca3286252c8613ec93f836306d248e402e83850706089ca5a94ad0fea012c9238a15196e080465d89af1d3e2e0caad92ad2cbf3f6c09f465f8c7618e432f824f003531b6540956b023231b4997863b0b262a04ab581190eea597a636c817150255ac08c87751cba54ec636965f90761b446cf565d8db2091cab4565b80a24a92b2cc72b0e7e2a8456c8a6504ea2cf2b2bc7ef196e205ca9d8e5d265e16542ce9645295a176c2a88e7708b6595ab28c0971c260e046398d95023203fc00d848708ce32baaf4c63f0c7a006a887c7db1e7a1eaa6f0cb810e562e2a510ca8114421b8c6f04a218066591440b94912a76176caf49651295a190c54083852c86355c872803928ca017491c80dd149e012c2b48a21130a33ac45a910eacaf262cb228b811d6257a440b953b17061cc43998ad114ba2a64b2b94b50fde3ed45068a1318862f2c8e091bb03ca0cac06d86c310d21bfc45e8e7aacaf288c40f83b9070a2a0442996452bd22e0c40b91631caa0fa4ac2842721ca3c6c0e0946500ba48e406e9655809654aab29ca812a6259462cf92cf2c9f20e43129014ac9b1bfc2dd56478016021ab1ec31f203d431642b956b218a58f26f0ca810e42215c6f0848d2c7a591caa8964b902e073c2459269037e3b7408b8161102937863908a812c8e164c08c8de12ad640cc07f564790ae18e431d963daad6006c18c87daaaa3122c24681191ac203fa63dc38718f50436245848d021931ee0898c7aa65f592c5ba4e89827e2e0c3a0946e827f1ccc395946c80bb0174b1e956325f23a2402e95512c8e52d4b1e8f0b2ad60dac39083e924d604fc54884112026591467d8e092a762b8c2a88e7718ea2ec2208d23108024cba09fd55100ba58f41b59647296a1014809964508223a249358f0b1c0e044c67d82452a76154492c8a91027e033c074899908923c02744d63d2c8e01741b592f90e42558c70384a703da3a247039563094e07b4b13964d08020d42b26c6f51e79592e3958b78ac931cac3a08ad911ea2e2ab23c05d2c764be2b1ed55100ba4be491c963d28c959165af872b16b5) (q (ReplayFast.packedGroup 6 0x3eba7d0c37f16f61dd43bd8fa116ee40cc36980ff091a4f6a311c59b16f62c342cb92ad0b3e188c98388d48c47166c2cb92ad16f62c342cf8623260f22e440d8a2312fe2d642a894850ace54f40678bcd08924d4426292fb8d620f6c6e446238b362dec2cb92ad1036289474287b7060e288c4de859f16b2205ca2c862316ce52145e692ef85f22052311c3850b36167c2cb810110261b7cadc94412a8643ec9708ca1043651ac08c80ff0d62566c23493650c454b861c292e1013604649ed52e1870a0404acd92e12c72172c00d52e1870a204c04e863d091a164c85c924325c24a5428f85cd264a306c1ed9350a5c30e14409954726ca1b7ca5f932aa55b165c2cd881725c23c549779001255a2b8c409808725a20e1454b8acd020216ac00591451e8e376c1f483ed1942172c08c801b09f640f2977c59b0b2e203c57152e18b2e166c57181012a624634968cae32a1e0402956c5e50b36165c57181012662543c956953106fe2d8496892bf0e6a203c800921313e22f0a968c5e50b2e167c2cd8ae3020254c45b093af0b9e205c40786df0b064004a5f94970e4a1734776932525970ee49a852ada31a2b8a499c779126549c6712901724731484914d6391fed48862d191e9822614b480b88310c72006a8c7c3dd2afa0d42231c3550436118c1a94eeb81c6003477543e398ba0f8c8c751c1a4960dd4923518f98ba086c1ab8c5d0436185c64d85770d6d445e2ea9116814301d43b380a0a31b002c870c813010d402e5b796011fce2caa7bfd19d1b624a5a744cb9b234e2e5a6f0cd2f0991353e2f088829a3b01dc80f867509da15e262bc68108b6315c4484c818bb64702636caf301ba2d5a53ece2716560e846408c6d165632045928735103a0f0c53e8743165a002c68e8b0315222c746a787f11c124efa6a7c55d0c861cd455c8a83148a2834509865719823a144a78b212292463426e853508f21a9c3df8257093934765968b2b164a1cd440e83c314fa1d0c55c8a83148a2c7c2f691d5177e2c843f791e9101e4342640ca23196e32043f78b2d0b36002a640ca23196e2c0c6408b2d0fe2002c9df8c8d95223822640d00b001531b69448b250e6a021c53e83850b9e268459185d52ba62c847bf85970c7a4b44b1c85ca959f18943494a819982321c34f881b08925492510c5db21c120ce2f58d928a5b18ec567417f81f6320205cc817017252d40bf8597102e02e4a5a930d1501143e2cb8d4e82ff0b0c5408817017252d44298de1016605fcb2294912a76176c287839110664cbcb21852d2ca652b4761923900ba012c51088ad11ca252c4d492ad20e650e4744822d2b3e0982510c817017252d42879645072202cca48953b0aa2176c7588e028a5b1cac56c874110664cbc40b80b9296a143cb2280b3292254ec2a885db05862a044298de11a3a05fc22d8eb920fa25ec4c08c4312fe24d44a789a920ea3b0c2dd864d12aa48e4296806f096520ce40b80b9296a4394287d4652c8a205c05c94b501665244a9d85510bb60b0c6f08eb115021c8428792392c8641bc9da450f90a61bbc69d919485872a0440b80b9296a214c05982c32c8a5244a9d86270bb615449978a2121ca590ca328f1b231e48e443094ac8587205c05c94b5058600cc99742c3902e02e4a5a8a8110a602cc39086272a7640647e1859701f605ae6a7920c81730b0c0b5850f106652b46f080b9265e590c3f78a13179628346438c43016605fc9678e150c563a242f58f31212e207ca328c6d02f24bec737964482d70b0c0598eb11bc202e499796430fde284c5e593d7141a321c0bf86c108fe05ac70a862b10761cac7448ad9212e24ba161c833058652b2419c0b31d62378405c932f2c861fbc5098bcb27ae28544d78a0d190e32dc68e88330e5632349108e9f107a5924b2c91ef10262aba910cde1102e02e499796430fde284c5e588331c2a28544d7872b191a2b640598eb127ae32ec5068c870fda347454087210c4e18aca9d964902c617ac0e29097103e19540bc852924421dd43ee8321247201746a55221a7ae24bc41d4c8d9bc202cc7588c1c906702e4997964302d72e0c3998ad10fde284c5e58a0d111a321c6f080b31d6234740bf8c1d259e368461d8e5522c63974175847d177620cc84b92ca81732a04b2180b9064205ac3129643107a0fa441c877501722a0442b872125e2198c6c0416b82d602e4b21499f8e6639548b18bbb187502e6059881700ba1fc45098bcb1d6237848d893d7129e23a45069239017252b454088570c861fb468e817f0e42012c37a899f060e0c7c18c8f5f04c607741168c8d0fb21dd441c883b0d8206a474480552a3640f4497832d2a09323615f85290a92151c82e807700361a740b4819728d9267e05c94ad0fe2284c5e580b31d6237848d88a1519762a0442b817f0e421f8c3ed910f0a921dd416d8303107220ec0d48e89133e51941bc93fc82d748a40e781d502d60fa45408321102e02e442b87ed1bc202cc7588d1d0e4201443f78a1317964f5c41d883d22c61dd49678ad9232a4bc40b185490a8e54ec03b801b015e18bc1f99271191a4c1a0b5ca810642205c05c94ad10ae1fb46f080b31d6205fc390816b06d60dc42129465077248c41e6854918da4bc43f1877502c654ecb2187ef141a284c6438bcb103e3074acc883b0bc2) (ReplayFast.packedGroup 6 0x1b7c83b845b02fe202c5b68b930eea23944a584a3093e1ecc3d7847917d24ccc113825f03ea0f746e946cba92e4d4c36f90770dce05fc40587790d0629a456e960116de2c545a8897717d2012c22d894b0e5e1cb48d7904f238a177487b465b84da1de40bf811b109241f22e4d3530dce1b7ca4b85c90ef22c4c83b8b4f10c24a2457d45c984da529a075c0eb028112962e78e5685a732a48c783f92b3505fe9a986df094a41dc169934f25f21b9c3bc8b51162a05fc6598aa31656116c5b085970b9105fe169877926a61b7c252934f0ed603ec97c89c1178a2544512817f1036173c8538f1482ff1294169877926a61b9c58a8b512c02012c36f90770ed605fc3198893292e11e486642d3a6a61b7c252907725f21dac37382d316f205fca4b865b2bfa2bea32dcb4f08b62c4c025859b0c66224c23c849f1296330486f8eca85a712949a986df20ee2e5c3738b4f0ed603ec97c86bb0c860b4c2e790a720010b4e5c9878316262b64550881b144e321c4d7865b2b1a21c48f782d28cb72e4c12a8b5f0302204c9c844a5a6a61b7c97c86e7094a2e5c5898b9317062db45a7865b165214c45bc8823178e1b2a411c5db0d9700cc5af465b97262db45a7853121ca2de2298c5d51036189ca0b44a5a69e4d4c36f92f90dce41dc34187790f1a1e2cb008b51162a2dbc2528531178a289440d85db00662d82298ccb315462cac22d90df0b422d82252cadd14d22a9483b92f911aa175478386270a62129451389bd03fe26bc6e391ef2872241a311c5a121bd1726405837f0ed6208c40280fb0af2507430092c701264d4c2bc837f100a1724a5d865a894b4be45c98b9b1aee467a12dc7751aa24d4a080d2ad0b3e5244405881324ee188c06a84650892288c5128a2712fe22cc74289d7135e24dc25286ca81ab4ab412985971026119451389af144a275c7428a23116625fc4de80870b36040431188170b3e2acc06a86df0b06040436f881313de52fca3b944b28d64b842e6900d18363b7496c920481ab38b440b80b91af6560c7c6825b1e1a47bc06a949729e1035622d8b4f0ef20352559c8130202205c5b08b5127262e4c970847728d627bc05c8b8514e7116c55149ef8dbe1ac249bc813010e205c224825b0d972d849c9856f019e4b84951935084b738b43658bc3151629345a28aef23de1de42b3856f0fca155406d870f21064514143825a8d972c4c7f79348894b205c390872525f22c4c7f78b4f15f61b7c02586cb0d6111962cb8813010e166c40b859f103e206c1dc8721101e4d3497c92e126a21ff478286b084a74ab42cb846516ae2dbc2528e4b04a62db44d589ee894b11945a38b6f0b2e2d5c3118a25144e3a144d789ef25fa2db2129c46516de2d1c58586230a72167c579804b1166128c224859b102e165cad48a9315922d5c956881b1c961c845b689ef0d6226b436f8e8516d63ec43bd8c9304a63384005883b0c5624ba232c623255a165c2cd859f094a119438d8afd15e221c44d589a9255225fc6438afb2376207c06783b926a2204471a44658b2e167c2cd92ad0c4612942328b1516c2189c025853112fe239c8dd900b019e0dfc9a88355077207d48df8a27135e20f432783e9024233f464f45319356288c53944658b2e167c2cd92ad0c46129455985390c4e2f944d589a912fe22cc6438975103e206c725899305821cec29885572bce154441c84650ef61e0449b8941213514c61dc80310b7a16ec0b784330a622b1484545318a723f9c8dd80cf26a22ae458180630096257c25085050965129640b861916a2561caf58b4515de14c425289ab135225fc6438fe72376207c58e88b9819e4b2a252c385094914c65a295eb16a23a845f144a58c9a14c429b8529149a2a2c2248d5712fe3f9c8dd8b1d019e034c9a88355077248c40fa91bf143a24d42dd84a509f21c846ed84331aae26f445c84b30d42257c34380129aaf262c5118e4b132622e25f1cab315162d44ac38a4d158257ac5a28aef0ace25ec621897f126a26a45118e9f131216ec32691ef103e206c8c884fd0f5e0b046cd8841116e25547d484b3001e054a559cab315e24ebcad88b08956715442b38c4312fe26a4511900314e7207c40d82c123de189c4388aa514d23b524f7d2ad0b3e166c80186231c5a2c2c5b78a5515262d1c29c88710c5227bc82e894b1166310c64389f30ace3ec4a63937c93df188c956859f0b36400c5b78b470a7219540e288170b2e56a45498b0b1c5a112422b8253164220444f7836d156600a40434253a55a1ff435888110e42206c0438623255a165c2cd859f14462894513897f116626bc7168da5192a400c0058a730aa61554af385512bd63cac8418b6f152614e48a295e50caa1ff44458bab0892115c0e286b50d62366c42f81f50e420c2c1e0825294e7166c2cb92ad010e288c4bf8a27135e369400585690ace033c22493510ffa4bea45cc6270b762f9443894cd086613f42308be30965188e2cd8b7b0c461c945bc88b90b362dec311872516f22c342cf8af50b2e2d646ab8b23179a20441b68a73010d355e2cb859b16f6188c3928b790e6a355c39d873d0e422a5c52c8acd0b3e0dfc0328811010e3e847d78b772316387c07f821b0ffa1ac42348cdf107601dc0b48fa89f5f20441bf86df21f61ac410d93352a86327c65086bf0232))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28661678a1915962dd250cca191cfb0b3c565d5f30101286664383bf18562da4469c80f25fd0b3e64383bf059e234c50c8acb236e39f45bd8f1f21e539f62f88b7495970b3c643869511a60efc40b8aca9433234c1678c87077e205c5ac8a190d2a2b2e40794609433321c1df90350e4252446638b5b0dbe1acc0fa8ea906d647fc429880f2611234e167949110aa234c50c8fc716b5286646982cf2922331c643832f0d2a4d7c5b086e31f923c6c5788a1906da2c22469c2cf2922321c469935f198e0e1442a8325077e200437186e72c020a1458a48d390aa0b3ca488cc7070a47fc19788d30dc61b9c99d48d390aa47fc1df83251f922bdca38828500a207d44698b0e859f321c9168385059d28661df832506862fd41978a1915964ee2167cc87213243e442a83bf23fe4ac49af8f9f190e0efc5b082cf14d22a942ed8e7ca563321c8df8b5aa1f321546638c8721f20e747e491ff0dc62da49af8b6ea1f32d5c1df832515e631b4142834316160daca885099998e321c1df8325213243e45ab8b69245a2154afe8af3050a3d34585522d902e545c71e50f9a132321c1df832f074243e45ad85f1102e207c85a96052a2d43e664383bf237d426664383bf102e42645308b5d153a2dacaed95ed1cfb2084395873f0e8228d448d8cc7077e0c947c284910d0a1a647cd937721ce39f284ccc87077e0c9412c868112ee0b3c5ab8b6f2132579c01c92ad1c7942666638cc10402158c1a342cf990e15445b08e3d10a6154448d8cc7077e205c192832f0742545c2d992ad075e00e41f493b92c120b3c754836d15e140b6377922c94eb00e4377839b06421694a404a35a1322b1451a8ae1190e29d456e83bf00662b346158f1f20be2b2253ac8530066325c0404a35998e0efc19290f9019e016402a807b00fa015c03c902d28da0d1c0fd8a75146a246c6439035103e36cc05c869912ee203c56485b319a24a8e4799376a35f1cd473950f9a1322b1464383bf103e173c87c502da1322b146638c87077e0c948168ac9206a207c39085cf235e43e62bf844921f215ec1b88599156146be067834703ea511286fc721206940b684c8ac5205a175456690df278e444e22490f98fe243de509894f0be5437e1b78371156a48845585099990e38f42ae8cc70bca176c5668ac921322b84a4890df01ba43869448ab0a1bf1574a48807d00f601e402c805500ae0efc1928343068e0dac8708ab10b4e3f8ca36820121bd43862ae949106da437ea878ab4a133176c56485e5159a0efc1929137153e2ac20f0c69903c11c261b683bf1186368c8898dfd0082284c4a78708a11710d484c507d89be13744105069809641748e284db09b22082804c5e11b253ebe1dc8d92894f381c2538ff69f4315dc2b884629eaf1b740b14ed58dca058a750c3bd26ed39ce3f78c2d985a1efa72bc6b128ee1dc271ac835201203e464d4d7b8d0e35de19589629acb310ca0a8bfc9aaf044c1b482471aa332a400d4cfd8b963d5c1b14ca98b3a14b2610c17502f204b25f4d63921f1267e398899e97c71cfc6bb93ba97bf096439a92b310352f1e9619585154e189caa0825916d52ace1ee918f06a2566c04c9242955f0fa4aa34aa796de189c5bd4a3381ee118a49bc087120f0efc35e4893a8ce2a9a0b5c5971b1e05aa337c1cf2ae90b3e1ce81d70856109c95882cf00ee063c33747b390aa002a3d8c3fd07f6006a2e4c3951e951196424839107ba096e212842d035e290c0ec40fd8e4a3c1a06ac0dd1bad014e0bf80fd00a630845cd405388ca525c07e960100a6434406e881726a61dd406a9393299e4a6497c93ab2b0103561c29353102626dc129817f1009014e232935302fe343c12d85c92a1e014c06a45c982fe4d4c3ba903284b74d4c0bf837f288231dc12d85c926a2101407f8c728b934db4aa18c7288cb05fcb2040fd81fa4a249a940fd8ef203f45bc885502fe307a07ec7790b922e5c321846521a203f44d589a91166321c3d8881b206a438455747b18ef217245cb93530eea1c8405987af13de3ef422484790932528207ed3532a1e4d4c0bf87750ef217245cb958d01fa525c23290d120660374589836d0f6202cc8348e7303da2f7a3d8d485146643845b640fd88ca4344ac687790b922e5c9a986bb0f662c4c1b687b125f241dc1008fbb078e0f145a7877915b2299455087810f063e3c315883701fa51bc6608c8723451ec6868877916260db42e48b9715b2299455087810f064d4c3ba8fbd08f239cca508fef044e012c250894b12a6321c43a8f311d6e098c7c787b10c56206c2f4946e8f6705fc91644658ef24d4c0bf805118ee0e442328d6516251196125817f2b1a0e4440287790b922e5ca508fef00961ecc4a5894f190e26b45f28b6d19061192411c30b0e7a373a232c6430ef217245cb941b08c91ece3bc8fef294205fc9a987751e1212823b5c38b2c651726610817f8ed61724365817e8ed705fc405865b0aa2525c365c597262d196e5b7877916d91726a4b865b02fe172486887e726a61b7c83b86cb29411ce66608c432a1a1a8a365c37f07ba28ea32dd49726a61b7c83b86e702fe202c2e490d10cb61b2c5c98aa114ca2b645b68b13169e2bec22d876b1982310c4bb87390ad61a1434380d310c6159c06d85d911051dae9a986e716262d3c32d8afb0096) (ReplayFast.packedGroup 6 0xefc1a3802d1d52078451a891b190e40d440f84e102f607a434a886701c621a475d88bd11420ad41b889770e0a0eb41d981a1016e307c0aa42b5864a0b3c4338a3503c2321c1df881f206a13846638347005a07a434a817b01c63aec87c86bb0a263aa41b582b515fe0db458b80b12cb50ad608d8c87077e207c81a84e1198e0c941a3802d02f628d40718bbf122607840f486951d76219c75483770297321c81a82cf12360c944bb804f0e0a4f02071ccc7064a0efc1a38c87103e05ec81a8ea9059e246c15a90370766068405b80e30bb651c40aa88bb122a3bac6638325077e321c48d9035206e038ca38855d0e663aa440b832f06de0b140a58afb101e582a0a5c3e9228d038e6638325077e0d1c48d8c87206a0ad41d980b7029640dc0d083e90e6607a440f817b0e42144c0678ea9102e0cbc44e836f06e20b14071889b116e05542d58c2b05e22bc45cf95169597215caa242f18dd60e8435986b1041a11ac06693cd022a2bd457d879910ae0bc244eccc7064a0efc1a3891b190e40d415a83b3016e40dc40f817b1d520b3c5b18acb01c622744898eeb809e0dda565c513190e40d439081e9059e1ccc5ca8325123640dc1f58cc7077e0d1c15a83b3016e052c0d08867019e3aa41b58a3502360db40288b171cfa1bacab8820d0d6251a45c7846b12ee1a343458bad019a13ec08a801a90cf07a46638325077e0d1c643881f02f640d42898ea903c20b3c51a891b0ac202ec4338733056a40dc1d981a10b66055445d889f01c60dc48c08b9490cf02ec2b0869502f6173c2708721019e00b41b588691d76228437d80e302360dc41b68b63162e0c84375857f08d611b402895d528d20a048878217041a215c03b8f6902ba03fc06641e9998e0c941df8347190e207c0bd85cf206a138428980cf005a3aa41678a35123602e40f485610176219c071837106da2aa45c38b63162e2714ab88b8f15960ebc7d48eeb0b5645747b44eeb99264522565c5b32301219e64383bf103e40d42708a3512360c9444d88a1116e21a415a903707660fb42d9815483d3331c19283bf068e321c40f817b206a13840168ea9059e28d44bb81e906e203445548b8721c64fea0f4c32512ee321c81a80b90df6331c1df8347103e05ec2708513005a3aa40f082cf146a246c1978acb170e2a6475d836f056a40dc162957107662e0405b868d0d16219443388bd114223dc0f48c1fa37e038a565cc87077e207c0bd903509c200b451a891b064a27142488869110e22f445088f71dd64ddc2ed8aca8a2707841df8cc71d520b3c5cc837115fa0c941a38c87102e207c2e780cf08f6371478a41e1859e28d448d8cc7190e0efc1929035103e3c7c75b84e1245a157428985ab0bc207847548347005a033c4348887114223dc7758371183e3da20f0c5131236321c1df87ad1e3e3adc40f903509c228d42f0802f110e23dc93085b311ba0c944bb804303c1144e916855d190e0efc40f903509c23adc51a8cc7065e144c96c802f2366092c1b7800b1e4e4ace3219148a367144c96c8c87206a1cd41df881f1d6e3c7c48d91b28a270e841978817190e0b3c3d68b71101e144a916cc87146a0b3c97d8a6d0f5a2d8c85f88ef116e478491683bf103e40d448d8cc7064a010c97092b3068d4bee9168c870f5a40d439a8eb7077e3c7c40f891b25b2010c8d9d2e102e2498c93081df236623ca970c02f190e40d439a83bf103e138475b8f1f146a246c1928869110e2fdc45e88dd11ee25dc10392610186077c9bd4acb990e47841df881f206a246c192856101ae25dc0aa81a115954b6664383bf103e40d42708eb71e3e28d448d8cc7064a3aa41a38371005a05ec4348887117a228447b8eeb2567158406b8977159607a61f583ed03d2539a565d3c119b22b2c0f4522d990e0efc16787ad103e40d42708eb71e3e28d448d8cc7064a16ac8df85e12ada29445478869110e220c45088f70086325c754834706e23baa64bcc87077e207c2f0903509c228d448d8325192e48b2958cf79278149861df8325075e498c1738f78a45b2fdc4bb4c1f8b9e4574ab64bf5946a321c1df9035103e178460f94f68e13321c81a855d0e660efc6d9881f0b9e13843218a35198e0c946098bf506863c9c4519149019e53dc22490110af6236c2d18c1f001200ec53d8709040d307e2708a3512360efc1928c1f192e25da60fc6910e66307a5d6caa914da2eb28a8c6eb232943e64ff8b8ea1e70b3c5368aa9146a246c9e08cd905120534a494e7d8dd60c841c08280983f246c8088705183d325e2d98cd103be498a60fcf9b07652fde15f926103c12866a559310859f286401982ce94eb16845fb4a19859e331c1df8a19183e214c73e8b7514ea3aa48798c97161943ce1b6915094eb07d41008a751619307e50c82cf183e07d453a8080983f286460f83bf059e331c75486e906d6320a60fcc87077e207c2e7903509c21c847988c2b14321eb41678a35198e0c9405c86fb21e62da452e88531d760afc1a380cf0afe03ec60f50f3990e40d405c86fb077e207c2708f31185628641678a35138a426452a888710d2214c47b88a121e607d41008a75161543ce2ae891b198e0efc1928ea9068e3bac1b68c971615426664390351f8f203c05c4a19990e0efc50c869526be4bfc5bd8c2b101e2dba565c08502a9)) (q (ReplayFast.packedGroup 6 0x1d86367847915821b7436f8ae10ec20dcc1b78ab11c0e2ae23b0cadd15c2029c05180a90fea284c74288e9129e1efc851849d0e42351a384cca506191c1698194d48b5f20745f795a507860f046bd8f548a271a049554511801232aa178cfab045633bc286848085bb470c3274281839e19b4111c79925e107f61c795ce83ef0e346724171863601da0aac0dd18ad052e1cd885306421bbc6328ec3050207b411140858eda1d849c040839a261b52006c5471d15002616781e1000e2aa404180e3005e28d448d8c87077e40d440f82bf09c2003404293c103be002412582011d761c14071802f190e40d41df881f09c20afc51a8d9b064a0cbc5fa89770016409c9594009990e40d41df881f09c2038c15f802f146a220c1678aa9064a2fdc64b800912ed0216071802f190e40d41df881f09c20afc51a8083000e0034434891711420b3c08d8cc7064a013c5fb8377068625dc2b0940c801b0b3c0f08b991236331c1df8817064a0cbc1d081690bd605c47938b7d075e0dac42b81d707d24dfa003c0831236331c64383bf064a207c00381711e4e0ebc1b590da800f321c81a83bf103e138407182bf005e28d448d832510d2220c44388bd11b623dc0a5808104962fdc4bb800703fa002400681df075a0ecc1f681548013038c6439035057e0efc40f84e1146a00bc44388f71106236c43488bd12360c941038db326ee030c0aa808503424ac2003c00700fe002454b8207185636cca7c414b81c600bc6439035077e207c27082bf146a21a445e8d9b05ba020c48d8325065e190c42b81d702962fdc0fb8977058a329c1f493c119b2077c06185b32292055403f902685bb020c0f08aa5008607f45b782dd153e2dea16ec1e100862a940fe8b6f190e40d41df881f09c2038c15f802f146a0c948db8f3111062fdc4bb82dd0d2a234a16ec8db057e081c0068011119d020e071802f03c20b3c51a891b198e321c1df832501062e645528afd008640d440f81fd06e244dc79488c3057e1384434888305e24522041cc87077e020c16e80810496144c2888c2b152e07f2288cc87077e205c40f95170aba0204125903509c2038c15f802f146a246c663832515e62d9c1b88f29118621a444182f185e222f446d8db30a21144e041808101c607d484c80511cf914461038f2b267d0bc66439035077e207c27080e3057e00bc0f08a351236331c19283711e5221a444391491d7622f447b81fb26ee3cac0aa42dd990e0b3c04183bf103e038c0fa8f6911760b7444d8b1685bb0cbc125800a8107038c16783bf064a020c16e82f115fe321c0fa8201170e331c1428b6306da0d0c0678e451042173c8ae42f1859e0b740418867162e215c1c082f085bb020c4338643198e321c1df881f02960b7479381f685bb215c197836b05e20b120fbc325146a038c0178c87077e207c81a84e117ee25dc15f888711ee190c48d8cc7068615848a481fd0b660024547870926ed052e0718c87206a0afc1df881f09c200bc0f08a351236331c192941f0f0e0dbc66c83431e4e3aec0a585610a25020e32180e3005e078451a8cc7190e0efc19281f7206a207c27082bf0106507c3c3836f1e4e1fc475d8cb70b5d020e167808314f62ba40fe8ed515e507f60718c87206a0afc1df881f09c200bc51a8c971a9d020e0718c87206a0afc1df881f09c200bc51a8cc7064a0dc489b8f2911f245244418083192d07de071802f059e28d448d8c8719820efc1928aa915fe22ec5b881f7162e1bac3728b8716a62e3c10181fb201e1a044bb8dc719a23e6c479888326ee17846e141f7859e038c45d8b71146a331c64383bf064a08041b68b871e52230c36e889d16a62e3c83e85df0096208426d84d503ee11fc316878f0a22252424e41f7859e038c45d8cc7064a0efc1008b87190e2dc451a836d1e52230c44e85df10421cc40fe802f155207dc36e8b8f201e218c479891b26ee053c42d896710be2d4c025907d0c8607844ad8a77175a4f0416e826311d6254483448bb9eae3b549d98b86913b2aa4017820122222e1c36e900f171d219e42b854710ce190c45d82cf155213ec04d80e3005e078451a8c87077e40d440f872109c20afc44e8b710bc23ea48798b951d761e6410087df06422c5a45dc4fb01c600bc0f082cf146a321c1df9035103e138415f889d1176157447c8a7b15e62fd42f08ebb1106080464b48f981c6321c81a82bf077e207c270802f059e28d4663832506e23ca43f89149142645845e583ed009e3ea41f58bf727ae29fc372894c9177038c6439035057e0efc40f84e1005e28d46638817064a582c1b891371e521fc45478b571f52458244ecf571f8d219e2a3809b10ae190c07181f5190e0efc1d0889d206a207c39085cf1e7a1f64190831f0f2e149428f85230172506443386b900ee11a445d85cd240a032c2c948bb81c6321c81a82bf077e207c270802f146a331c40b83252c1658241b8913710ba1e1c79491872291227607181f5059e331c1df832515fe22745b180dd050a0d0c58b836b0642520244ec2cf01c607d444d8b1704022e1c31c88678a8e215c4338f3d0d720c7c236901f283201da44dc32107025202433c7610eda407ca0c41e983ae07a4ae745138b664522178c3212c7210ac0e7801b056b0144a3441e98a8e3cf43f08f3f1dde23e2071ccc7064a) (ReplayFast.packedGroup 6 0x2a4560813f15c21b7c1128add00a6041c12f82270dae11e4a1b9086872f27cc3de4225827e2b8436f8c63027e2b84a988ab900562b9456080a51b1e219c2cb859f13562b1455888af22cd04fe07981f500ae01f402c807b00aa01e4099946f014e028c09f8add0ef2421c4f988e72146097c7a3836b18b504fe07981f50ec21b74079836b06de0dcc55c8ab10436084c78592352ad6358c3af86d308361ac41a9844101d10496a17821c820f27ec84340f380ae01f402c807b00aa01e4099946f01e62ae40838ae1024a2b94112813f15a108961b782011966339c851413f80ae01f402c807b00aa01e4099946f020e2b840798ab906de0494572813f15ba1b7435a810715c203cc55c836f222504fe05380a90e4a0892092c0f31572041c570836f00ae01f402c807b00aa01e4099946f014e02a409f8add024a1fc45098e85129e17cc22486b70e4208863bc87b8827f0dbc02b807d00b201ec02a807922e251b41008760824b01f403d807900b2015402b946d2282339c7324107820e2b940158add026603cc55c805700fa016403d805500f251bc11089f3137a22cc7328ad10dbe236c35a4107826603cc55c805700fa016403d805500f251bc05180a5024a112c0838acd027e1b8c429956f1f862ac456280dd0bca04b4514881a827f04cc02b807d00b201ec02a807928de029c0548add00a61eec4f88c87146a03f409f410780ae01f402c807b00aa01e4099946f024a112c05380a9072e2b7402987bb13e626f4732810715a10e5e37180a3014a3f2420e8ab1158a037409688ad188628d48dd813f957a204c564412580fa01ec03c805900aa1c847b5813e81e703cc5708c4701e62b840998125044254c456e42218f5a014c843412584422ac406780f315c2015c03e805900f6015403c813328de028c05289f313e222bc643812d024a0dac081835118e60ee41ee840515ca47fc6d9946c844304cc0798ae100ae01f402c807b00aa01e4a3780a701520e5c07b953115822b1456e80530f7a27cc4de914315a21b7c87d40f380ae016403c807b00fa0154079946d02662524572822128de1fbc4768a15077232ec1a880cf014602941b5812d06fa2ac2079c94915ca0884067805700fa016403d805500f204cca3780a3014a294c87d836b0fe61c5c50a8add197629bc09680f31561294e05380a90dba2b743928e729293245411080cf014602943f78a15197604b455883dd243124561b58db8844308848a78ae484434cf4558837302661fcc5068c8700ae01f402c807b00aa01e4a3783570772287c78f8721044202e2476cf630fdd088682a8adc826720245728133044223b457080a301521fbc5098e85129e42bc6aa86d3122a2b7249ec38f03ae21b248bc0a7015246ba476c0a701520e44a9895b3100a2b7443389ab135a22cc74287bf0e421cd456889ef11b711242f94867959a4ab47164717814e02a43b087f103ea284c3598e8511d91b66113911a844b30b43f842218442236c55c42218442089482d8ad0844b2ae44048ae5044a089c16788e5146a23e2167c201014e028c12f4225826624f2110cab90266092c03e807b00f2016402a805703ea281c38b946d044208940f6807505aa0b3c56e87952b2e1b62167c80915ca04cc05380a90e6a219c57086d50eea1ee44f882cf11f3204455e44e78e96139c7a847179572092c50388f903ea04cc4338ae113de401c38b86d491f31abc09984e711b7092c4088abb1579139e3ca880f0e3e139c7ef8d5491772ae4433c36f0ec31fc461190a282672024099444b86da4382099c05700b201e403d807d00aa1d84a3680a715ca04cc566886715c21b8c56e8ac10e6a373c4f88c871326112a433cae5082f2b343f78a15135e38b42ea844a82672b94099836b00ae016403c807b00fa01543b0946d0496028c054841715c20dcc1b78ab1157248cc43385a30fde2b045628a1308b644aa433cf0b03ae22ec390873515ba215c9ef92a715223a2c00d8cf710ce4daa45dcf0b014e02a445d8a23144a22cc74287bf15ba236c5f08a9110ce33da45dc81d10360ee496a8ac50bb6112e4078ac8882f015c02c807900f601f402a876128da04cc1b580a701521b8c56e87350f7e27cc4598fa715821684966413391f22b843718add00ae016403c807b00fa01543b0946d049604cc9db88e713e6105c4048ae4826723e457086e315ba015c02c807900f601f402a876128da029c05180a90266089c13188e713e620242258ae4826723e45708ac10dc62b7405180a9026623ac473895113e6128423c88ba922b1dd4843413391f22b8456090a303ea04ca20bc0a70152112a099c0a3014a02a46e98c9f06fe2fec0dc83550206226c23c84a112a622d40958ab10266105c60848f98ec2092c05380a30fda1fc450988e9129e098c11386f911b7028c054879511a742bc36d489d89161b6c2c5961d0b1d1d863b086dd15ba1b7c57080a70146227455c836f0fea284c74288e904c6089c45dca53210d227636f8ac10dba22ec36f8ae106e6227455848bb95ba2b8405380a301521fd45098e8511d2253c85184a303ea112447686b6913b1d841b593cb1e16226c3668245048e219c00d835506a6086c1e6923105470a8c25d871e91371b6c933836490cf1b34122824701d2006c261871f10221afc0f3807525c9))) (q (q (ReplayFast.packedGroup 6 0x21745068a15146a32ec55e812b07e2040c1b140f38246029405487f3142a26bc3298e2d023e179456240b5801a2ad4051807d00f601e402c80550152015c1bd80b501e62b34560844b1426253c2518449092651b40478ac5202603dc2bf83b907ba173c12f8ae48927003455a837b016a03cc56682191e4a56240b583b9158a2b942f2825e8897048c3f940b582462ac405280a3001a2ad405a8ad12856033c66440b595620cbc09180a300f2029402a8ac1011e1fd450a8cbb025a04ac07280b5114a042209fc21902d5048e0f48123159a04fc5728417844a105a09fc13f15720dc45588123159a0dac225811f158a33142f28abd077e097a225c123159a105e05280a91c02194a12fc0a501523acc40f413f801a2ad41b58123027e097c5728acd0fda01f403d807900b2015402b84170baa2b2476a911f28da1fbc506921320bd105e09184171599097e190908507ba21348cb842d07f249ca09fc123159a003455a832106d6097c572816b07ba548c4269197042a2ed4b1c92350a8a04fa20bce011c59097e05280a90fde284c50a894f135e17cc32a84490bca46d4562413f8fda003455a87df0fc61dd476a8e5d1591048e1b580a70152048c5588371157204fc12f8add1e461ef21ffc7672a690b3e39294b084bf04fc0068ab504be2b9416787ef0587215c1908a0d190e20ec41c83e91a424ff421281cf07721e6440e82c3072f1bac67c42cf90ae003455a825f15ca0c8409f87ef141a321c41d83e927fa10942a483b91a021f7a09fc00d156a04fc56e87751582028c03e807b00f2016402a80a900ae1fbc509894f0be6128422484790cbe25343c28ad91a7e51b422d8ac50b2a34e404b425f90ae0c840b583dd042a372c62781d5176a54d209fcd27027d048e09181e995ba1fbc5098e85129e421c09fc775001a2ad405180a90ef62b5411f88d282470dac0798ab90fda003455a807d00f601e402c805500ae0c8442b8b9f2b9e0fa41f8963907722af40f483250dd61b9476a87ef28da25345648a0d0d02246c7c283af0b6e20f2079c00d1bc22ad2047c7ef08b643da006c08f15c2048c1b98ab106de2ae41b5807900f6015c03e805500b203cc4a6824b1c0e558cb1384a7044e0fa40f6891515ca1fbc5098bcb1b4220f441d8ad90c4a1dec20b8add0b3a0032091c07900f6015c03e805500b203cc4a682cf0f0a2b640478ae104be04fc572812306f22ae428888f882470e5c55880a70146023c570825f027e2b943f88a1311d2098c1138a1519761d840fa80a51e6e2af42888ab906c20d940818123019e0ffa1cbc0a70146023c570825f027e2b943f88a1311d2098c11383831c0e331455c851115790b3e0478ae10fe220ec1f480a70146284c4748263044e4a4c55880a70146023c57087f1142623a41318227142a32ec052898d0255097e03c807b00ae01f402a805901e625340478ae115ba1dec7b69086827f023c5708c01027e2ae41ee80a3011e2b8485181f5014a0d441ab837d019e3324558416b87ba47f209fc24b065e04fc50988e9129e428c9db81f50eba42242f9413fa25e023e0478ae500562b7403c807b00ae01f402a805901e625343bd808f15ca00ac56e80a70152097c09f8ab902d60e5a09fc07900f6015c03e805500b203cc4a6813f29222b240478ae500562b7467190e51599097e047931715c9088608c88fa827f023c3658ae4811f088455c90e5027e22cc0478add00f201ec02b807d00aa0164079894d014602a4566877b210e27e44d78ac110722f942508625159211e43499490827f023c56e807900f6015c03e805500b203cc4a680a7015204fa110c08f15ba01e403d805700fa015402c80f3129a029c054813f04962a44079816b0442097ca4890152bfa38bc7df8ba284bf08840b5824b1522389480a8e2f0a4206c4a2a422181e605ac45988af15820cbc0528ab122ce2b146e685f282d722bc05180a50b3e165c5588ac506da517a09fc9f30925023e42980f3014a04fc55c8ac1044217cc224901902d62ac4562949101ba2b246a6808f2375088603c807b00ae01f402a8059027e2ae44a58953001221d455e83850be20fc41b0946d044e0b3a09fc0f30be24c341c8881721ca143c9568acd158a52447168ac900cf1544033413383da381a083c8531f3d03ce02b807d00b201ec02a8079026651bc05380a901e607d4083946d0d0604fc56e87230d4233044f88220827f04fc57080f303ea22ec12f8ae5027e2b8407981f50ec20dcc55890851016571406780f715922b34562841b8fde17442a88d8684bf015c02c807900f601f402a810728da04fc57080f303ea04cc6f5946e827f04cc02b805900f201ec03e8055020e51b407981f5027e015c03e805900f6015403c946f014e02a485188e511ce33044f9919f15ca00ac56e80530e461ee209fc05700fa016403d805500f204cca37810728da1a0c07981f5014e02a409f86e315ba014c391886f0f7104fe1b5805700b201e403d807d00aa041ca3680f303ea04cca37880110aa2b3409f88e511d633044d7936f233e2b94112c80b0c4e2b2209fc0f303ea029c051825f044e015c02c807900f601f402a810728da03cc0fa813328de028c05486d70daa11e43ba90a5014e02a44a588b3198227cc8cf87bd15ca00ac56e410781e607d409980a70146) (ReplayFast.packedGroup 6 0x29c554808f153a1b942498aa4814f023c54e82251932097c53d808f153a089454580a7153200ec0208a7f0e2e166c2cb8a97151e116c449849f1506252ca988cc1154a450c550880f1c922a4a38bc2251516029c54c825f14f6332c541836d22da2394660838518fe2a3c137c0dd00d9097e047928915390896424822515162ab40538a990e6a1eb442a8a970a622a4c7c688b313e637444078052814f0e140478a9d04be2a0ca9886df1906029c5498fe30b36203c080902884bf023c54e86df1906029c5498813150e3f8c2cd8a971a1229ec54780dd064a49dc53f880b06da2ab42f28936814f023c54e8fe30b362a5c54591ff0dbe00ec0209277014e127c7c68449154a27bca9887c1200e3bda053c08f153a49dc36f8c83151e3f8c2cd8a970ba215442d58d0914f6252c6218fe70ad22a0c06795311a86094c556408f84be029c35d803f0082023c344868115422a6407687170d8e1dd43bd8aa50dd23f3c3ed880104de36747e186b10d664cd4503871e811f097c05393d7138e273c66088750e2e200c4528a7f011e45b41b6956f14f522969eb8717153227344a8825f07122a2c12f80a7007601044524803a7ae1c5c54c89cd12a2097c053803b00822a0c40183951516229663f90cd151d200e12f8a8327ae1c5c54c89c71982029c35d837f10ce31fc0fa8a8f17e22a2a38bc9cf10ea097c05386bb007e00ec38b8a831bde29fc401826103ea219e60b837f18fe387a401c0a704be37bc1b5880110061eee37487fc8e2f273465d8717151e097c053803b007a40647a68a7b14fe03749d8471784be029c7f9425f84be2aa2249c7ef184a3e3212fc4930e2e21bc54b886707d21eec3b08ff714fe0dac12f47bb8e2e124c4378a9710ce0fa404e87bb228e29fa437c6392a59219e8b18aa118ea203c54947bb89261aec125825f04920dbc7038a828e2f1eec38b8a7e8f772a2c053803f007601043dd8a970fde284c4a78bcb09423e343648cef0d8e14a45528aa115321dd43a586eb0fb11eee24981130b3a54b42968625003632b49464761870e34ba38bc49304be0dac914449394f6124c53f837304bf029c01f803b00821fd450988e9129e2f2c131825f0d9233bc3638307154a2a8454c87750e961f7c54585f38a521282249ca7b09262a0c1b8803f00760104766885d1532284c4a78bcb04be1b245528aa10dd62a2ca1d8f5089271fbc01f804114262f2c12f8aa50d96124a053c0a7155217cc6d3825e882f0dcc20b46d786e654b453d45f3814e2aa401f80410dae17cc54c46d7954a1c5c36b8a8a8e2f003434a80a715522a944268aad10ae2a5c5168f5715162a4c31385d50fde39545068a15196e321c4d78e9f1036207c7ed82c11d751b5e0538aa9007e00ec02087ef1426253c5e5849f0d9211247a88aa08d97086479286eb04320f6c53745f38d023bf22dbc0cf025229ea249ccef1531112e3f78aa884bf00fc0208e68814f08940538a9904b2212455640a784be029c42988550f662a9454b80870ef620e431388131525097e12f8855152d105eab18a7a84bf1aec12f8a932922165cb1f94990ff652f48e59063279d097e3138ce1044b214c55240a78dda1aecaf99491152632144298a9719c62a92047c08f0d761bca047ca990d021bbc5458a7f22da0db41008bf110a643a203ec23f24be0dec56b407b96de00ac5b840799bea14543f0405992be12ca02bce3d077e288c484947080ab3c6c0a540398bda3dea006c08f15c201e403d805700fa015402c8225129a003455a825f15ca029c2cd9605007251b412c8adc814f097c572800d156a023c570839b014e2b7437788532ade3d34028814a814f2b340478ae100f201ec02b807d00aa0164112894d001a2ad405382590ef62b447a58ac110ce27d48dc425f801a2ad40478ae1073601f403d807900b2015402b802b2b6e549c4058c5315ba51b45628ac90b362b049c18acc844b003455a808f2a1e2b82111ca0d190e362c40e41e98eba2a546e0412386421d7467c8a952c5a1aca08fc549246d03ce2a3801a816b182c6be40a98b46448a052c7231f21028e3b18a94811f003455a8381016a2ae409180a3014a023c57280a90fe62af450a8ceb198a32ec08194d8811f023c20b8acc8153048c51a8c5e811f01e403d805700fa015402c808f001a2ad41c0955f129a03cc0544007800e317a054c00d156a02d455c8123014602941b1914702062ac4054812a81e7023c0068ab507d258e461b8add22c61bac19088571e7a1d2c56c40a9997a2172047c1230fea015c02c807900f601f402a946d01522b34091800d156a028c0528a0d142a32ec079808f15aa49fc081812b02262ac2047c0b515720fc455e800915ca213c1f4800d156a0e0461b8add0642023c3b18bb5152a3d0a047d6390a8e003455a832107f24bc428b8ac117aa023c2c58595158903ce50a8cbb141a015c02c807900f601f402a946d001a2ad41c080b51572047c572891701e6215c56e411f824607a40068ab50702028c0528b9f232e2ac454a812b0a921d8c08191ed1da503ce02b805900f201ec03e805528da048c0068ab5122e001c56e8abd0642109421583b923e2073c50f85490e42088c05c40a982461fcc0798ae5142a26bc05280a9044a194a079c00d156a0e0405a8ab90246028c05280f31562)) (q (ReplayFast.packedGroup 6 0x3e8435b41cb8e2e029c554807d155a097c54b8595031a2a0c3f88a13129e090c2e78ba903962a62121c71700760104a1d857883971c5cac7808f153a0104770925114fe086c1ec86b725aa11247f68a7a831b097c54b84170e2e16540478a9d0f5a063454c81cb0eea20e4312858d0b16122c368852d01fe023c54e8753091e1acc54386e11575072e0c68a9904be2a5c20b808f153a1eb438b82430c6618ec00d81cb2966147455d8811150d090e12f8a970e2e16540478a9d0b16122c29681cb8e2e063454c808f153a097c54b84170f5a006ca598a7f157609e454381f504860fccb08418d814e2aa403e8aad04be2a5c0478a9d031a29fc0e587f1141a00244db8a8683971c5c2ca80a715520dc48f48a7a81c7038c552418d840209e2071ca8b01c6063454b88570e2e023c54e85950396073c31d8679016a16342c5901f0c1e04440dc848b063e10a42388115246236c42be41cb9516038c0c68a97082e072c00d44178e2e023c54e82258c724ea20e5c08f153a2a2c071818d152e43143728a7f2ad61c5c2ca824f0a5215240e586590af245cc89341cb8e2e16540538aa9153201f4556803f007601042c586d722e61fc42bc8a0d1426173c64388e9129e206c130869d0939063654c80a715521c5c03e8aad0fde00ec0208a13129e1284294849f089223a45068c87007e072c0c6822514fe105c2e7881b0d3a491c13c8a7b236a2a0a20bc717014e2aa401e85790afe1664067924b14f5072e03e8aad011e2a743ba879510722a843228ea4831b029c554803f00761f643ee8307081e0c8453f826306de105c54140e3811e2a7436e90550ae20634ab5875301c634947fe40e38e2e023c54e86dd0d6211ac82a843701c61f643ee84f10642108403b8603043906362b8818d0e2e023c54e86dd0d6211ac82a843701c61d4c2bb8a83039656422bbc1f50e2e1d4c13c8a7f042e01dc0e5c1cb0aed038e0478a9d0e2e41540fa843700fa2ab40538aa9246247c45418a8701c6002c506885d0edd15c60478a9d0dba063438b86b108d641540fa843700fa2ab40538aa9218a073c2b880770ea603bc2bb9241246247c453d8a83150e21740718a0c8ea707d4106821314fe09e4541457781de055c0ca4279814e09e45544571839e026c42b9639285d063638b808f153a1b7435885770ae2200c2e7905503ea10dc545807d155a029c554803f031a2a1c0148a8328923b8491a8a7f248e29ea0c6c717011e2a7436e86b10aee15c4401905503ea10dc8f8818d10ae13c454b91cb0ea62a4a401c717014e2aa41b5846315060dbc1b88a7f0edf200c53d47538c4e023c54e88bb107a07cc53f44f1814e2aa40fa808f153a1b74a248217150629fc13cc36f117506362e7808f153a1c5c82a81f50dba10dc03e8aad031a431480f81cf063e5124216957515060dac0148a86831b1c5c0478a9d0dba1ac42b8857720aa07d421b8a8b014e2aa401f8c0906420c7c53f8a9100ee491c45d818d1bbe29ea03ec717011e2a7403e827909e21d4c552884d086e1b7454a8767981220d418f8c5c8ea709e412f8a9689e309e454b807d0e421d743a98aa515421de45458dd1271e3e3213cc07d0e2e213c3068279106a1d743b38c9b0b2a57da13cc07d0e2e0f7c1f0811f8b2a494203ec08f153a202455084f114fe01f455287791b32473203ec71700fa2a5c306884f04f220d454a84f114fe023c08f8a9c84f31c8403e8a970e2e18344528a8309e229fc4048aa11532023c54e838111b6283447588ed09ea09e416a927b0edd23b62bc871684f313c453f807d152e20244278381011e2a7411f827909ea2a543b7831b27e645aa475c717014e2aa42d187f506e229ea46dc71719822a8c2248a8c914b13c453f871700fa2a5c306808f153a08e4a9a44f180fa2a5c38b860d153220245508683014e2aa401f803b09e229ec1b988a5150654d41ee872111d6236c13048eb91ca330435088db83ea47f2452c0a715520dcc54c803f007623b2278ca99014e2aa403e8a970e2e2034543880915421a0c2d184f115060dbc192820122da3f0447244f18e2e01f454b860d0b46213c0eb867f101254d407b95c5071e42cc278407d8e2e029c55488db00fa29fc1b9836f14f64534541407d811e2a7411288a5014e2aa40478a9d06e201f454148db9532236c54180a7155200fc01d88eb14fe23b61008c6e91d7023c54e82252a0d236e0538aa9007600f446d8a7b210a033c92448dba29a1c5a469c449238d22ee0538aa9007e00ec63748a598f629ea38bc8a50e2e2a62452ca8f014e2aa445287ee8e2f1c5c53f808f2baa2a72452ca13129e229454548af86421b94b1748a580760104866444b814e112a401c08f153a2006372823f006a33a452f956a8e2f029c554808f153a1c5c1b9836f14f62a0c0898cfb2c4e381cab18a93013a123412283e92ad231d454b4717814e2aa43f8824b151e00fc01d8a0d142628544748cbb04c207d438b8a8322da200453d8f99150e023c54e8009157645c45564801807600f45ff4717801a00ec01f8a1311d209840fa8263056e285465d8a0d190e2a3c0538aa9011e2a7403f803d145a0de40b58aad0e2e2a4c67d8a7b025204ac06d80cf06b20ee49188d93099a17943e0c86921e11c5e5478daf237d124e8c180fe84bf029c2498aa8844b) (q (ReplayFast.packedGroup 6 0x2fec40a80750eaa11b408c86b7214e084c2748ce118ca189464f83f7261512962cb87bb10aa2d9c4248853168e1dac5798b6f0a722dcca2b880516160e446ee881116da014c64c872513e6129472d4cc990222db265ec8ed107132ae2db8aa899332db45b38b6f00a61c946e847bb8fda2dc47a68c9918ee1eec6654c9996e23d3464c8ca1810e002c64286e91bb932665b88f4d101a2dcc2f882531821325e7a38b6c87cb06441f283528ce715c4470823089cf1b7427346718ce219ccabe4c81a84e11b404b4c658d7e1c7c3669128814301cc23680a11b6215fa0e1c17b0385318e54a948298b72a5496247678eba213421b86dd152a07a43b34c4785120a1c02242d380560dfc0b5884908ca09c41694c2da13625142b84c2b80360fec8218c2b01de063c14e83b698573dfc8ab94a508e53096031893e97f716345fd8ca10b1e06f46f24c2393e62724a264c1f81fe462a60bcbbb096527864aa825e8e930fcc4f08748980319049474bf7841647225fac0930af52f561a6857e977f2ed441a8c5d063e28fa5ddc9570aed2ece2458fb6958311b45604baf8b1a493c8ab4939927201445ec8f4c975b0d740664bab80e253bc1668a6e95cb227c15b4ae181ee0df42cc846295bb0dec88f4ad9aa3a4b9256bc0f9285a01da56acc190d612b46692956b055e006a16ac2d5004a087a566c4f50d5e4b92555c59516fd001600282518ef64f2441c40059bb6001469689d4800b2a8461b81a90ae22384278895f0aee1dec555948d000a288c51289c9196e3a146d087f10f6e078c1288230800b207440d817d0566134c2d68263000a12c2550c6890ef63d1c65282e7154204c2564cca50f6d2ab60298aac958b1dd494c9352958702741c096391a292b063af86b8957b082c0fb4ab9857a2ad60be8802956302e440d4aadaaf22e522e3ccfb06f231cc1b085cb0232344c12295e90b1603fc2e38baf06a649b42ba8ee723052aa6399873104bd2a963218d491bb52a8699389f08a0b216c420416f8b8616fc45285d7056d00fe4d5803e80b325d464395171c96206c40f85bd0b761cf439d816f087214140318058953f3c445ae4a9d8dda56aa54cc5b704bd2a5e5c2802b17112a4e22d8bf10d3e0afc4e745af8a3a097a006c00d0b5d2a3e0068bac9517003475d4a87801a3e0201dc00d00763592541c03b001a409253fc00d2569288601d800d1441267e006899e94f700ec00691aa94ef00ec00695ae808b003401d804488a7003401d8452925f00ec006892e91eb003401d88f492bb00ec006895c94c700ec0068d1a94a700349e14737801a1cda51ac00d1f2528c601d800d298d28b6006803b222128a601d800d2a3527ee01d800d190127e601d800d20b127d6006803b2a0127760069198939f00347aa49a7801a42fa4cdc00d1e1d256e006902292a700ec94f4275801a00ec13a494d801a00ec518494980760034711493d801a45ea49bc03b1cc514f601d853c922f003401d903c922b003401d8dbc91f700ec0068f9a91f300ec87148ed807600348d24657801a00ec32b48eb801a478a46dc03b001a35ba469c00d00762eca45dc03b001a3dc2452c03b19a1223e0068ac2911700ec00689dc907f00ec41f4887801a41d2442c00d2175220e0068bba910300ec0068f8e90fb00ec85e486b8076409a434c00d1ffd2196006905290c700ec855485f807600344ad485b801a00ec7d44803801a45223e0c03b001a21f23b7c03b13351d4e01d8f648e2f00ec4d340138076004a36bc03b10c91b4601d885e8c8b00ec0068ff08c0700ec43145b78076216a2bbc03b001a2eaa2b8c03b001a223a28ec00d0076222a278c03b001a21aa225c03b001a2212045c03b001a022a20bc00d10d10fce006888680c7003403142b7801a220a131c00d177d097e0068d9a8487003453b41cb801a00ec44041b3807600346b6418d96222c3c12c8b14816702cc71d41739982321c0b980b3103505ce5c48b65299654dc35140e38e3e13a4acb40a7a03e5584531408f96e62e245b285512a6e3a9a03fc3b70366163a03ec0e906a50106006881f232245ea01fc03b2ab63a7caab403d8aa21744707403b8896029c554808f153a038c38b8041150608e453f807f154a01f45568a0d198200ec1b5837314f656247b081f50eda2f8454c919f154100ee50a8cbb142623a40478a9d01c61c5c0208a83047229fc01f803b04c207d438b8041150600ec01e83792b1216dc1aa404180fe2a940208a7f011e49f454e4041814e2aa41b787f5008229ec0538aa906de01fc55280e300fa2ab438b808f153a00fc01d8a0d142600244748a8704c645b418384370eda0fc41c191f103a2108a020c0a715522a2c03f8aa5011e2a7401f80411bfa491c50981f50402253c54c88d31fd901fe54581731506072c53f807f031a29ea0e5c0a7155201f4556808f153a26dc3f78a8703c228320c6c0a7155201f455685111f322a1a0b9ca8b04be2a5c0718717011e2a7411c8a7f152201fc53d85a3127901fe00680a71552097c01f803b00fe00f4516804106e6492c6fe924714262854474894f1976098c250812b056e14d40b987c081c7029c5548a8b01c6097c54b87170b2a06346938242831b2a2c07181cb06d61c5c0538aa900fa2ab412f8a97031a2a0c2e7901f04f23a4454c42798436) (ReplayFast.packedGroup 6 0xe14641859718222c045aa89a129ea2e242c5858f037627bca7980ff0f76006c32082470b8a2274a5747bb9632012c9b58f01044e112460787ba93df0fdc94a8a812c7122e61c289a10b2e2fec08c959b1172162c4f783f7252a49ac540c79f271927be2cb81191172162ca7f8385190630442e594f3003603fc780846725ca48c403b82cd197122e69348d13193d117e22f86a290ab14ec428c06312dd1fee3fd89a11fe91fee2c1859729a61bcc71945a58716169480a9239174502be2908365037a02ba2c1c5f117361fec4d0885124ee160a428cb7f17225244aa08ce08b071b7c85b8b9b16aa2c644d08b7f29ea2c0402585831d0a253c54d84a308f211247de89ef0eea48922c1c9ad16aa2e6c3fd89a10b8e160c40791d28b8f2dfca8b954110e1160e1f487fb13421b7c409880f297e160c23b946b13de13cc98f92310b8d160e36f8385100a203c2c185cd1dfe0d8c2c38c1b1f7a01c40c294b8908f31142b547fb80661fea403c62f10851fee5cd8b7f10522e44b208ce12a82189438d47f983da09223ddcb19165e4d641b682608887110c35847b98ebe50fa3d2c077246206441a9476b9e9a002a38dc6df10260052377c8f10aed19be06b80df153101e619086e500f21b4a30fcf870c3e2a9a330c46d1145187e3bd95dc8c2f121c77a40138fce0c9c19486a3002641222d3c617176905fe1b7817e89fb3a645bd44e3844e4dca228c30f07e6240a20ec2b7114a25da0bfc20118b103b603d87ef16e101ee2288b6709fa187c2d38b5716de11445b3817f161603b45b4807b16d61b8c20e8fc912162d1c5798bc504df0db4137407b89c6021c3f6861f00f62dcc1df832502fe2c2c0768b690b4e2d5c2288b67168e43ac1b695fe8c3f138c0bf87ad1bba11448728b668b4f11440198b668a1b4bc42a385490cde006a271c81108a22d9c27184fda1ca2c82271cb6d01da2da44068b7302fe2c2c2288b6709c62dbc65989c3121e26e45f9841d16d6368411383851e6d10760bf8b0b01da2da4100841d0dc62d1c5ab8fc915e60db4a33887689c703b45b4880d16e60e840bf8b0b14aa1de47328f2113722f146608bd7144a27c45ee89331c963c7c0988ffb09a60f1c18484fd04be23bc4aa828d002212c2252c5e90bd616ba228c39f16ae1144b1a8b6e88a305fc3d684e31bba11445b9839f16ae2d1c40884a489c711445b9839f16ae2d1c2528811168e05fc548845116e60e7c5ab80870a7203b45b4873502fe2c2c52a85970cc22bcc02584e3190e206c81d90970b9e17a413191450af2112425188b313e63cac6e884eb8f0215da271c04b0a72252c4d489f1094237444118fb108f214345678880894b03b45b487350f5a190c5b68c990d062a044f84451873e2d5c424880d010e1e94321817f00150e7e321855d073e2dcc2288af32a2e03b45b4817f16160e142528107168e2dac22d88931642387c0fa8c2713822f1462a8a250ade22e440f44a581da55fa228c0ed16d2167c9448f8316d60964252439f873e4b741bf864305a6475a1cfcb21168e05fc58580ed16d2224c96e8af282ff114401587ed00f60e7c5ab815f049603b45b48a550736212462991d7101a2024a88808716da05fc7588b4722861c8c4dc8cc117ae27c42cd870d17ba2d9c2698289050e14e42f3899b0f7111460af8b73255a11441cf815f2a2e2dcc0768b6904b22dbc3778851255a0e24403439f97ce549c2cb8b7322ee2dac1cf84a488a345dc5b5415f82be2d5c816815f16ae1144a938b7288a3057c5ab845126ae2daa228cb6f073f03b412c8b68872b165c8538a890c3d057e076815f15e611445a38395073e1574ad4859f2739114622884a590a62dba228c39f16e60e545b380ed16d209545a3439f9092057c86a8af2872b057c57985a7072a211c864439582be2bcca1e8b6f0b4e0e7c0768b6916e609648d68b6a82bf11445908395094a2dcc0af905116cd057e2288b21094a2dcc27584a516e61fb403d80ed16d22dac5a3815f203912965a384a51df62dba252c0ed16d2129440b855d0b363e22252c451164203b45b48c4121862dbca3c8b6a88a303b45b480dd168e39bc252845116e512960768b6901ba2d1c7378981178a3bec5b79143203911464bf8a231df603b45b48e9716dd03b60768811094a11443dd885316de21545b38b4710922d5c5b98b6d23a249dc5b544518f76214c2528b4701da2d5c42a8b6716de21245b9838504a63f8c5b591d1199103b63dd80ed08a212d63768e8f00a22f62228c7bb10aa2d9c38d862b0c5212945ab8b4710a62dbc29c80871092545c5b98a5516162a448a28a310a3a15dc5118a25144e255c4bf8e85135e195422888230382097c0e28e2f15e5114674285390e76114422b84e3178612d238dc4a50f7621545b380ed07222d1c424951710a62dbc5b988711352321c40f83b91ba608641298fe31fad03b62528b570f7621545b3885316de21245b98ca124ee2dac7f2876b0f7621245b9808710aa1294a8b8b211c7a288c4848325077e2d5c4298b6f16d603b43bd86b3157620e40fa8e8f28e21c6a3b5c7bb10a61bb46ee44a58f76214c25286ed0ff22044043876b15762c823fcc7bb10aa214c4248b73094a1b7c5b58b4716da308c64c476b8f76214c42484a50dbe1fec3fc846301f22dac3768b6f15b2))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc348868d17151fb619093f28e73075c30685a3016a433c917857a8c134d4c42687ed0aba190c3ba883507ba0f4c6ec93d300160c948ca86eb02c61fbc75895ed22d1169e9a9802b199e1c843ae8bb50b4e4b3c3048613211e1ce43c28b5d28661fee22d8d348e732e2c5af88d316d9181e426816329b6181a2f8c8570dd60c84a459194803b17a400e45c7aab624ba0e6cb2901ba2bea0a3c60312b1043e0e6810f028d171600d85470c7247ca020c9a100811186018802d0ad90dfe49a898880cf309423040598bca2ef4438404180b201042ae85e5289e17c477d86e3292201ec2a8862700ce002c043837f143a16964088ab080cf01042ae8059289e1b8ca48807b0c4e3bec42985f1070a205c2f280670c9e070495385a50ff232b464f45a580b2513c3718efb10a6219a1bfc935107a0dfc41c439f8c4e24d441e955b192616f40d0892e86ff556c2dd85bd0342142449740598082205c2ae85e500b20cbc1bf839f292201ec31382531d0e021ca2395ab1bda324c41e806707d60fb4670864f204214745349601170a071412f8741157d094ea48837f102e094c5488d0f19961bcca8f80651c3e086c35586ad25de167e1bf8c1f19b6343c40886172c72190464f858b0a5631921cfc0590aba543c944839f020255221cfd2890aba0164a8780410c4e0e7c407810100a61574557883a80b301042f2859f00b2288c513897f135e1694944918d0b89169602c8a2312fe167c020855d292201ec80585510c4e169439c40598b3e171c2d280588b8f167c020855d0bca040455888110c0a021a02cc0410bca207c40d82c10aba524403d804100b21fec5a8459f8082205c2ae85e50b8e206c40f82c10b3e543ca48807b0c4e1fec7e98b4c8ff701042ae949100f6189c2a885e50ff629a45c696012016310c4bf89a9110e324caad91ef0a391fee43889ab12fe1ce667088448b3f205c944826d0b3e54645ef94732b0a1ba66708b808b8f289c4d785c7251209b42cf951928e656ac5e388708b8f289c4d78a2312fe1574a8794910b8b01ec80590030c4e3f9cad1439d940e0eda0afc0531071052e06e8a208083052cb1d80410296205c94492c28083052c2cf839d0aba3f8c40294910dd2010403d414b8b8a2dec0af85c50b8e01ec2ae94910296203c9fc8b0d16f21f945bd8af516922dd45d894591af2376c4e092ad0c4a2544832858a8297171c03d880f0b8a2dec39c8b750e6a2d242ae814b16462de4a2c8683178a375c51280cf2596207239cc5c502be2dea2e3c5c5008301045bd45c582962c8c2ae8af5169229643d68d9d2a623bec5ba8bb129222ddc586807b15c61a0402585512a7a3a9c6ba897b130207d40fc873f129e3b148e2806f010e13164a989668297157457a8b49065e13142e2807b2922204c0439107077e17c4a878b7502962c343f28d048b8b13142a885f1029513165bd80410b8a01ec40980872a1e2aea0a5c05115ea2d240a58fd48943018ca9f40418bb615442ae84a10082288c4bf84c502be54f2262c4a10082288c2e390b70dda131458645c78bb615442e38b488943176c2a88b490942171e7518b748943128485b86ed0b4b002c7cc80868943176c2a88bcd0ad252144bf872514462de440893f48083176c40d873516ea1c842d587ad284a0e4402085c504a63f8a020c3910bb6206c39a8b750b3e2d244028fe30aba524403d855116ee2b8c3d68f8714b220e431684a1130228948dd92010ace206c40f883b0e7a05e42cd8041127a0c9c346896089431574a48807b15c615442d284a10ad116965bb86ed161a1eb47c38bcb1f563a14691855d292201ec5718551107218b441d80410ace12864bf85a480831bb45868a59089a115c3378b23098a288c40f81790b3601020afcb490aba171c586927725a25244250815e8b8f15743d6824b0b8a04061c28fe304a6203c08045c58aba52445b38b49094315442ed8ea316ea16ac3d685a512fe12842b48bcd072212d458684c504a620122d2cb770f5a3e1c2ed8a59144647548df8e4b2322337c41d873d16f2166c40880868b370f0c42d44a19e9a40642ed855112fe15a45e68ccb0ffa31da02cc5db0b3615742a885ab102e189c6718af9169a2c4429c8871009626ac4d488b300b212822cdca5919c629822c1c70d0e1e12b425784ab05120a2c143859b12c625ec2c182630bba55322c1c85f0b05166e19683a70da2160e421862f0aed0e2e5eb89630e1a1c3c1958389895e12ac1438a98811f154406a4069aab615da02ac055071601a4548859f02263fdc5d1901506ca508c6f2406980aa171c03d8b550b4a160c5c48efb2bfa171202ac5a516ca171c03d85510b0654dc5aa8b89160201440348b2f1a0603742b5897b17e6543c5c88c571686023c1138ced00aa2e6a047c3891e6d01a65aa85a50b8e01ec2c18b8900d254c44d085c480d30dfc2d28b650b8e01ec2a885832a6e2e245c886810e72271c3fd8069263a089c6768efb173501a63fd85c70b4a2e442c18b8906fe1a040fa808f2a2e166c6878c4104ce3f8403447fb8b8e16945c8858317120dfc3408e1f03ea023c4d095168f772d94a8b8eb88b8f26842d291e7231a43942d294912a62160c8c245c597362d94a8b8d190b8d1696b1a87fb26ae1fec1c28c830b4a49a436783608b4b160c2d287fb1172) (ReplayFast.packedGroup 6 0x321c1bc8a5506a233941aa92e507722cd406784cd103a207c09687210c96191c82e8449107a20e48ad82750d6e2da20d6c3792c72108cacd81ad27b5027e1bc8b0b013e404c8cd835115e6033c0fa81c290db01ec5b883792381144e20b88ca83870de403d8b7123822d1a04fc37916160ee491883cd166a21b4579809f019e2d1c26685950c861574006807b16e229546fe804b141a28546438cbb025a070405a8b6f2076364c0bb8802813f2bcc26686430aba0de4006807b16e229541aa81f5168e37f40258a0d1426285464388e919763d7c40e8d930576070c401400d80f62dc41b58cad013e00345ab851316160dcc579886d83ae168c548886c8a2732b404f800d16ae190c1b5807b16e229543f78a0d190e025c2668513103620741dc8ab5057a0d441e08219166a2da4a8489b716d5144e2898b6f195a00345ab87350e4a2da46408b6c8a2732b404f800d16ae0dac03d8b7110ae144c5798373161613bc19086cb012e2da43f78a0d0586484c3ef874f16d9269e04b860b09de215c6be8675134e100c6ca8aaf993a2fd24d3c09706421094b1c90790a2d144e0eb85a3016a21b491893f7152100362ae809f195a0dac03d8b71001a2da4289837316160864aea835116d61b2c1dc8b6f0fde1dec5068a131886321c5e58f1f155e2db4224942685c7451428e89a6801b0b8c59a809f195a01ec5b8851306e6308c5b784ef16160c8404f885705c62cd4656832f06d601ec5b88a550fde28345058cc11886321c16187e10fbe2d1c37287211dbe00345b542c38eea0b0a611c32f00f62dc452a87351d221fbc2f685ef141a282c6608c87207656946bd89cf1845144e04f8af3191a2bcc04f851319590b8e04f8cad05c632c47188b68996332b404f82e307420cbc1b5807b16e229541e683f1136e2dac6588b6f10ae34da658c6810fde283466093bb190e1cd47488cb1103a17bc15e893c8a270dac6f042e380f62dc4585837302162bca04fc09f16d232b4171807b16e22c2c1b9813316ae0dac40b951716ce1fbc5068cc11886144c662c3b919a104ce57980f72b1204cc987409f80f62dc41718b0b06e62bcc5b38cad198a0ee49188cd116ae03b407b846d141a321c04f4cd18bca4e92662ccad00f62dc41718b0b06e62bcc1b583512122084c56c8c8b80fa11a456ec4a70226589cab192691e02164a2b1cc8b06a10b8e656856316d2086403d8b7105c6205ca8b8c8b1e49158e03d82e316ae2dc43f78a0d190e310c66088172a2e32b41b5881f0772144e75f85670ade033c9a1856285c72d1c656824b00f62d9c5b88a55198a2dbc3f78a0d1426321c7428513166a025c84b903b099a0fcc48182e316d22b743708c8116d63b445b642e38a721cd47fd8dcf05c60c32662c36b195a01ec5b886cb16d21fbc506921316da33143ab4ccb9dfe4ef2662ccad00f62d9c1b58b7114aa1fbc5068a13190e484c5e590970e862db4795957116d632e634091b111e9144e656836b00f62dc47188ce507e23b8c5b481f50a262daa656c36b00f62dc4590837115e62c8403d8b710fde28340048cc51669329e17586729943189441c883d07d22e7c5b7877b239a2daa64ccb35001228340764c77801234c262cc4d91569314e0bc893c988b077433946d78dae232a620c07b0fe62dc2612c68d0c05308e83d8b46981f0edca5482a497f70fdc2144be780e6165482b4bdf8f2a1f725ecca15135e169c841892e807f32dc2d3803e977b0c842128c67232a06bcab54acf92ee0cb41c54abf8d0233bc4c886728e2f113c34f40679356288c74f864d1036207c38b84db11d5003e24392568003003c0008066955f08641bd942b019e15ac3f286c31bc2089c98e4aa7a266492a54dc73d1cd62072540c37320cd042e0eb837d079a0fc42138857021527be50681e10cae2c824acc23511c20ada44ec30d108b022c4814609993603d42be460787323d022d3ca15135e5892277c3790a92151cb1c93fc82c74d4c426816309de075c42244ef82c613bc2d385cf26a600ac667884d0eea423c303832107321f7c2168529038239343f74607a6a600ac0b184ef0eea169c303889d0c120e3c3d292d5273522769a9802b199e058c27787750b4e181c2e7861528621fbc5068c430c120e3c1a980cf0ad257b42a8878516d91826005880d27a513be2d393530eea0f7454a83d31bb213bc30893d32602423c190931482c74d4c0158ccf109a1dd43048785113a20d454a89ef064246543ef81630a5215245b6908f12b2189c94087ee913b18243c293530056333c4268bb503a20f844ac87390fda5714a1893ad1bb20dbc44e4609a6a6433c0158ccf109a18249d689ef152a01dc41a87210eba4b3c7588a3724662c9a4f7d353109a1d8c41a83dd07a637649e99315211e075c4c4c59d1af918269a9802b199e21343ba83210732502c54a87630fbe1524276908f0c123ecc5ae4959a6a600ac847884d0eea25649d683210732329ca0583e9152a3c640b18c7516d925669a9802b199e213412589590ec620d41ee83d31bb202049e94959a19e213454a8077106a1c843ae92cf1d6228dc9198b28913b4d4c0158ccf03ae1674a1987f5141a330444e8d7d18c61c843ae92cf1d62363244ec1d726a6219e4268845870639c2402d0ff189d1ff662187e525ce159c2b4908b08ae)) (q (ReplayFast.packedGroup 6 0x4e9a203c857100a20d4a0c8bb485eb27bc5b9880d0d9a27bc5b9884f05ea070c590807b16e20dbc1b88b0b15e6158420346cd966a1eb40e18b2115760e040e18b21166a0c9436b8b6d13de2dcc42787ad014601ec5b88a5502e21334308865b15922da445180a510720ee41dd83bd0a02216c3664ac98dae2db4051807b16e24a646af8b6b044e1fc455ccc331b41228e5b6807b16e22da434187231d3242744dd8449129a228c5ab46d78dae27be55c81c313dd2786877886a92b301ec5b8800d14aa20e441d89e11592256255cc07b16e200343d681c3164229545b68725130e196c5068a13190e22347428eb71e3e392c7a38ddb078e1a3c173895913c313643da495984c620fc7c8468f8e1e1c4434784d30a0e278425842f58f5a14a417a8b73130e284c742895903860bd45b989ef930e29544f78756930f0034620495996da196c76742f58f5a070c17a87f7901a377217ac2f515e6028c1c081711c261fda0b8c84f152a559421281d502e11fde03d8b7103862c841b8884f0a521eb405185430036073c404842b0fee196c1838c2e85eb213c3d680a303862c841c181d72a8a109cab283d30a862cd455d83151aa1028e03d8b7103862c8417a836b195a0dbc1b88b7316162bcc427963903ae028c5b78561080e14a42a18a9518c610b439083071ce51586427860d0c26313c30883df27a1101e0eb8ca10cf5028e42783210a8e4bc405187ec85eb070c590807b16e2101c5b982f50ac22dbc2a387b1000e2cd22b0c4070ac10bd620382f516de15866208b73038629544f7856085eb01ec5b8840716e60bd40e192f10e422ae2203c2f507d2101c4ac8b6f25e220145da8c69283125661f489588d9b01cc30888350eb2325a203c3e92c72151c4c342f5880e0bd45b786cd18450bd617a81c3164201ec6378b709847101c29482f500f62dc40e18b21184631be19085470fae1f44585801b1cb20fd45b985111669308e5b4830700f62dc45b787f114263a143df87bd0e6a196c36bc80916e5101e1f4807b16e2070c2038b6f0dae2da44c38b730e6a2ae63f88a0d190e0fc4a7d498796de25667a3901c8daf101c5b786cd87d2070c36b86cc8db32cd44f787f28daf30dc94c8b6a8d9b377441d88110cb5103e4028986880f379c1908b0b081a101c207807b16e2070c590867d0cf657c45b98fa5141a00242b0c3f116690b0e341807b16e200343f88a0d19822da46e38c8714aa2db405c8ab11b6625648cf41c38ac22dbc42b86cd001a01ec5b884ef0fe2283464381c306420b0c97887e115721b9461093f716d60fa40ea916317c22db20e1c6cd013e0de40998c2316d2019436c8b6b16ae2bcc585807b16e200343f88a151976190c52a8c1f168e387c8c5842f0096070c0fa810318de58ac8e0812b0456034c8a586d70391308e366807b16e200343f88a13129e28346218cc10ac2190c61146d98d9a01ec5b8800d0fe2284c4a78a0d188633042b086430db22da4611cb47013e2d5c0998af3161601ec5b88a5508b6070c76f856b1436005c069896712d223e41318d8d057e47aa36cc6cd02662bcc585807b16e20de42b08b6f0dba43ec0fa8b470db2491a610c321071a1092161c38d05852fd615e82b91ebd2ae61dc9231103a152439092f094f71cfc13149599b1a2ae2419ce5f122d15862b0871d85da2cd22b0c07b16e21b34006856116d61fc450a8cbb0f5a1c7441d883d0eea196c4198b4712b2497cab18b0b27aa2bca4acc3f72c7249a46038de3252a55a2419c6cd0ac22dac38e91450c8629ea38ec37900f62dc40068a5507d20fb492f85cb18e6027c3f88b57141a321c17184fb28c515863668643186e0de41768b3507d6003403d8b710fe2284c5e585608d9b2dcc0b58b7310662da44048b6d109e0f7403d8b7103ea1c7441a8cdd189e0b3410a820f049a2dbcae2837909de493487f87e306ca1b348c5471d906607d45b4880916da01ec5b8871d1056213c5da81d506f213bc953886dacba50621a7c34f0fe120ce42783dd02d6086c10c8c4f07fe54d40ea875d06f255f21ffc077189e0ffa325c6cb1615158661b877b07d20fb441c836108a3245c113955c86b301ec5b8800d0fe632dc40b8a5516ce545c03342ed90220be20e1c00d00f62dc417683e9009601ec5b8800d0fe6285465d8a1311d2283448d8c870386069c41e42ed86f20d8463982270206491c92581f5019e15847d783588387012c03d8b710aaa154c3f4800d14aa0fa41f88cb510762cd417182ed206e15c449b86031ebe0774540413380f62dc400687f314262f2c09987e51c0e044cab182271e160fa441e86250b26496423c86c516d504ce03d8b71001a027c5ab87f3141a310c0e181331522027c40b8e092a2d070e03d8b71013e2d5c5488cc51c122d9a099c569019e466a04fc09f15e62b84099409f813e2d9c5858b47038607d422892312336033c436445180f62dc4006809f16ce2c2c5a3804b038607d463786470fe6284c4748f5f05be046c1bc8a55099a11443258d930b9e11b42bf80cf2381192e183832f07720ae40d6893d04c613ec795857688a3133403a82df03ea01ec5b8800d0fe628346608a5516d2087c0ed8451143e2fbc15c895888a30aec39a84508c8f1fcc50a8cbb184220ca0e1c04b00f62dc400687f3142a32ec509894f141a) (q (ReplayFast.packedGroup 6 0xde405185612c720fa494287ad1e8e20ec41e8b6d0c3e1f0e246889a8f532a045a34759997a2db236cc07b16e2028c5b38a55001a20f43f8862b0c5228345098c871796425c36641e183c2317a2f8c5f116d6028c5b3807b16e22954404881116e62cd400686610fe228345098c871796425c7958c932b3214744428b6f0d9a2da4109874b1eb11b36643874311e919864048b73001a01ec5b88811166a001c59045f18be20fa441d877524d2378a2f8c07b16e220244088b73166a00343f98a0d00120914590856186f20d822afc7f3141a331c64389c50402097ca8188f925550c6e297877d0f690bd610c8e6d0dc21acc27a922a85a3236410341c38b2a2aba051c0a31a7a070a161c38319f9070e0e182c316de0b445b982f50e4a2db40068b6f00f62dc452a88110db10b4616882c316de01ec5b881c31642213c18d81d715e60dc42af883518c60ee41e98b35064a44dc5ab88090cc2228a2afc07b16e2070c590831b03ae2bcc1b881c10c1a19ac636885d142a32ec1efc1270206163218dc2c303861fdc42780a30eea157c62783df0636399a2afc55f109e0b0c5b7807b16e2028c3ba867b0a521fcc5098e8507021ef441d83071c7d157e42782d10586028c0e18b2100f62dc41b7837116162bcc8c4856118c619ec2a18a2b2c721ea411f8a5e85a301ec5b887ef0e420bd45b982c316de028c3ba81c31642283450982d119823a140ea875919362db45b48e651bb63d1c3d187b71cbe06a417088450e110b4639082f516e6213c1618b6f01461dd45098e8505a219ec29487b485a3213c1618b6f0c26313c3ac82d11afe2db217ac2c316de028c3ba81c31642003403d8b711c761fc45068a13190e3a1475b881d078e2562161c0a300f62dc40e18b210c86295442b82c30e421f0c1a78b73001a0bd42e785f10cf650640e78be10eda55ac3f88b6d16d23ac450f8de916d628348d08f2117a22ad419b855f1f6917c63128d3b01450d3e3e187c510ae1d8c5da8a950c260754214867b060606f4292801a85eb0034161872100f638ec5b842c3968e070c590807b16e20bd45b482c316e61b345b586810f9217c45858201115e18341a78b56915f070c59082f516d217c4585820100f60b0c5b987c916e2215c41a83b907a6412c59a45f185ea0b0c5b987c916d201ec5b8885703862c84564883507720f4c59a85f1064a2e7c579885d141a331c45783429593070c590807b16e2173c306856116ae2bcc22d8d168be30bd41618b730f922da442b80a303862c84b1c87970a4a2db42f888350806103a3e4c85703862c8403d8b7106de0dc45858af3173e075c2b096392b96103a366c0a303862c8403d8b712ad61b341b7837116162bcc1fc8b9e8d9b028c3ca8b6d05ea0b0c5b9807b16e22da442b81c3164217c441a8c6307720f4c2a48b35246e413458545f180f62dc452a85cf0c1a313c5ab82ad08b61fd45068cc1188658c46db8914881f215c79d8c62858701ec5b88b6901461dd4321800d0fe220e45098bcb081e2dac3ca82c2881f20ec0d486811c2a46c448b42f585ea2db442b807b16e2070c590840f16e617c45b586cd10ba2bcc0eb87f506d60dbc7388b0b18c60e5e19083968d9b028c3ba81c3164201ec5b88a13142a2f2c65d92e9187611e4366837118522bca366c22703862c840518c2915e61b3408187c91abe2c2c0258129115f033c00c8c6c8f93215c181963906b6597428c858b2be220d43a6c4030cf51b362c98369060659722f8c1c31642203459a832510ae028c03d8b71115e45c43b3956b161607d41b787f5141a331c1a28f0b18d9103e17a8b6d10ae028c3ba807b16e2070c590864314aa00342078b6b0dba43140cb81cf10721fc43128a0d142a321c0048cbb1eee2cd41fa87c90cf61f8c2e78321063e38ec40f8b0b203e1cc41dc83c716ae098c21388c70392459c1c18af2881f003403d8b710fe21a2405187750c86284c5e592e90d8211fc41c883b03520e76175891685eb01ec5b881c3164220245b9800d15921fc2051c1c31642103c5b980a318462db2051c40f16e6261c366839d16d6028c17a8b6f0e9a30bc2f88b0b081e2dcc0e18b21141a284c0048c6f979631a63c486892362458c72a8c33835224ba1cec0a305ea2dbc3a68c2f0be22c2c2078b7310ae070c590807b16e21b7486287d90fb6152418f80770a222cd40ac839d20a91b3603d8b71081e2dcc05182f516de215c3a68c2f0eda075421487d106321c8400686cd1c7530be2078b730c862da45a38c2f05870b0c5b64c2f83862c842078b731847261c564ca0d00121d5a4f7c0cb06d11d362078b7305ea2dbc0e18b210e9a15248f88c988e9b0ee43a68721081e2dcc006807b143e2dc23a6c3b905ea2dbc2078b73001a215c03d8b710fbe106418c8d930d9b173cb2e867a881f0bd45b7885701461b5c3a68b690eba103c54a85490fbe0c64b2e440f8eba215c366840e8e9b028c17a8b6f0dae215c4f7874d0d9a198c3e884288e9b27bc17a8b6f10ae028c03d8b7103862c8440288350e421d345da8b6d03aa1a0c213842906d60c848828b0a93df0bd45b7885700f62dc40e18b2107720f4c54a8b350a921d8c3ef832118f22c2a36bc8570dae2a5430885490ec619ec20c87de8daf215c20386cd176a1f4478946cd8a92215c72c8c630fae) (ReplayFast.packedGroup 6 0x33045eb8a2513e2469c40d92ff0f6e0a0c2e792ad07720c1c03f8a4b0af5057e313815e8cc300cc0f5465f902202e20f5c811101a01540208b5f102626841c295a11bb62d8408381ea8c3f021c5a04359895e12ac54c42ef863a0b620d8c8ef12aa0a3481f8710828f0d9445f918a827b098c8ed41379b4208c40f180111b51028e08990150b26122c76b8ff706d23b7409e8bad022e344a04fc37d1c364244ada407b8fca1a6c4cc4069828e12c200ec3290c05003609b8b7305de2db404f8b2100f6028c5b8800d06b22dac0d887f3141a002459a8cc100d22dbc00e878d10760fa47cc89b7161632cc5b486dd15a2356408c8edd022e03342c690c70aea403200ec0a316ce01ec09b8b7316e200341ac8b6b0fe62834643809f16420bbc7988a5516da00747bb806916de098c0048b351982187c0cb89b7161632cc5b4865b8dba2b4230fc5f10c5215da2fac62b291220e2177c09f0cc101a609b8b7300f6028c5b8800d0fe628346438b6721520d645b580a300d22d9c315813716e6027c590807b16e200343f98a0d190e3adc8968f3100122cd450988e914aa098c2bb8783194a20ec17589b71f322c2c3d48af280d304dc5b9807b01462dc400687f316ce28544d780692296330c5a3406980f6028c09b8b7316e200343f9955b013e2c845068c871d6e2d9c7988a15135e2954034875304c617a4326406981462d9c896806883630bbc0d881bd01460d645b5809f164217d459a8047010117d605181370362065c3128b73013e2c845b38a5510222db44c385f1941a321c0e5883885df027c590813716e6028c4c38a0d00122cd46438b690362065c3128b6714aa385c4e28f3104be20443ac41b18c4a028c32084fb03622da41ac8b6b00f6028c09b8b73001a2dc404f8b2116ce29544c3883d107228341778cc1190e00244e28e171e622cd41f989eb136e3e645858af31966157c3c941b181461904292835916d6123427d81370c4a01ec5b9800d16e22d9c52a94ed26d652ac5a38b6f1882089c3708cd71c0a2834509883d10722c2c0bb819b0bd2321c47482ef153616ba09bc35916d604dc04f80a30be22dbc42681b10c82187c19086e51e7d06c64268137037a06c42fa83211b0117d604f80a30c3d17c604f85f10f5a1fda2f8c7ad06b22dac2f885370cb517c62f88838826f027c2f880a30c3e0d645b58381047e557c5a38b69107a197c6cf8051026e40522f8c6250be20d645b5809f164201ec5b8836f06e22c2c579823f02264a4c93485928be3028c312809f0be22d1c2fa8b69202e014430f865f86b22dac0518b6700f62dc429b8381047e2db49528b6f0cb614e453545f58be20d645b58767013e2034aea8ddc8be3027c1ac8b6b014620245b685f10bea2da4023861f8016203459a45f596ae01ec5b8809f16421fcc509894f141a331c6218cc106b22dac0518b6714aa1a0c2fa8b0b136e2cd45a3904115063e122fac683198e310c6608201205e1a8cb1196310f464d6c4fc45f1813e0d645b580a307d220ec3ba865b2c7212341f8865f00162cd229bc23f180e58e48e644a38d861b1c345848086b30d645b9880d0a6d127e3408a0d19822fc41008a13129e331c621845b093e01341b893711b462a0a24fc681141a33045f881fb04063634509894f1886116c251849f09b611f448a866f0bce2a0c2b5403b88b61a043f785391be22f445068a130402080c0fd894f0076128c5318869253514de59a835916e6027c5a3880916da01ec5b880a316ce1fbc5098bcb141a2234344800b183a1e146d08c3b22c65664795824b10be19cc0f1847d12ae36a21acc09f164232640518b67130e324c5098bcb07420d64315881116da458c6d083c985d624ba1acce5519910be6aad8bd882cb0f1439e816485bb1df44a441338a6e17d2076c2c1124a259c4ed83c900be05e40ba87450ade116c16e409f8d922dcc366813316de03b404f823f0c3d03b6364813316de028c5b3807b16e22dcc00687f1225a283464380ed16da29545ab95170b4e0b8c3ab41338d9a1b245b980ed16da0cbc051807b2ae2027c09983590c4a17c42d482f90b151b365b586cd0e3a2dba366c5f116d60de43648b730d9a0fa41f883f7166a1b645b486cb013e04cc3fc8e1e8d9b1b245b9898716d6028c5b38c930be2284c5e58a0d190e0de403d8b7114aa558c1768b35212e3cac3668b690d96027c70f87f916ae02741798cc503591c763648b7300f62dc40518b6714aa29dc38e46c981da4072325c5e90e6238ea164c7330782287a12dc2132bc60d4467282c881db17c4113825b08f20be45b580ed0d910be61bc848d09160914123925d022a4f6a076cbcb142603b212dc5f10df60be4051864b047e091c40a816b07ba096c9218b6f1afe1f0e1bc956318e63ce4211425b814617c411f8b0b048a089c426816b04b62bccb138e250f364e6ca76821e84b705ac0fa83dd06f2028c03d8b71023603b41b98a1311d20974183825a8c972dac2f88227157203b22f8c3790ac258e41f4836510761dd42f88b6d22c62dac24692948be3028c5b3856107d20de479b8e0701da20f43128b351e56284c5e5894f0c3e2dbcb1c928506ca1f0c5b585f110122dcc36c8b690c96028c03d824b013e3a722f8c4fb15e611e424380ff168e076c2f88b5700ca2da44668abe8c3f)))) (q (q (ReplayFast.packedGroup 6 0xe1600a8afe86eb005437b4317802a2e3a169c0150de10a8600a8b868537005437c426d802a1bd2110ccc10af2112457341a390620fdcaac41818232347a060c5bb0b82068c0604153965e175459140fd82a616fa07dc015173a2e5c5c48b9b16ca54dc74c40879d621fc4506888d0e1e2c4c5c18a37165101fe00a8b9d172a2e1c58b8b7d165a03f45d38cb280ab0ca41ac405381ce0332020c4f113d900ce15083fb062d00ae2b3856901b627e200ac041006600ac1c88c8300fe005438d94d30de50056029804100fe2e34019802b0c462ddc2cb913f00aa005436c800d0baa4aa45c58181010e0e5417688711352321c4c98b8101f61adc109859e830301fc019802b0722320c020807500e20f6456c8f1d0de5021e0198391010e13cc3d24087806600ac2cb913f00aa188c029807f16ee17540208b8d002a1b6475a80f910e201dc4d4846d190e264c5c0407f80660a6c0154015808200ac019839100fe18940438c830c4e00340c088b90029021e01580330c46014c14d8b7680a70104019802b0c460e4403f86bb010e092c11086f304da014c31287110d2600542cb8f870a56118c07c883b07d22b6464f881500ea11b43aa922318c9014e019802b0082021c12586bb04421bcc03f83910b2e118c07c88390eea014c41e83e915b2327c03a846d0d7e07ac853426d805600cc424825387ba0f8c71a4221806658fc01540878442010458a86bb010e3382110c6bb010e00cc015883d02030fa4b2840fb8dda24e2043c03300560e44043884918fd021e3128041006600ac311839100fe165c6418015178e172486e40418066143c015c03300563c5c01592dd0056010494486e6808300ac4d08033008201540438ab7096a1b7c1294087a03200aa020c0330722212489f83dd2b6e463c09d8352805726840198391010e010402a802b1092119407d95b7156503ee4d08033010e010402a880b001a212407d8b752b0a392437440fb8066021c0208055101600342a886d907ba2124015839114761a0434180fb0c4e17447248dec81f726847b740878db22684019832f00fe021c5288b5915e203ec01588531b3a3b0ca988055153e2d6c584949116ba2b8c00695a11a16019c4de8dc7187e040451389af107a50e442d410180fe021c13a883c81f7268401980fb00aa0b4cabd40fb93421b649d78b6115e22d64528803300fe021c07d800d1b4a14c44d589a90e6a1cf439d88b3190e2d6c84b82b7288e24ec9418b0881f752444d086d9275e2d845ac80330722203c9fc805316be1c945e18e5b020227c490992be8067268407d807f010e1d14019410787720552019c0fb2a1e041c019805500820e12083c0fb0dc63214019802b00aa010458f80fb020e01fc1cd8086806703ec9ab803282ab28fc41a403380fe00ccb2340fb80fe021c0aa949104423bec07d8a75001503ee110885301f609b43ff40fb82aa0884a488efb00fe021c13680fb0bf2002a136c1552922088477d807f010e168400540fb82aa524411088531f2e202c2bd857901f6299c4078773233908860aa880f27320554a48807f0c4a0054b204155801a0dd4313815504421c740aa8221163e015413683748e3b2d740158ef88c0b3304663897d0f46230c6d181fb15310e1603f90b484db01fc04380091352190c6d28efb010108861ba800d0db201fc04385970c4e4c5c98680550baa08845938f75171908861ba8597262e4c34321807f010e09b490684490442300427d838528ae002a1c2c00d06ea01542ea86270db201fc0438e27291e181463a800919c2288c4d48a69170a26f4a1c8fdd0d021a8c101885a84db165c986800d19c609b21bac15513422d642cb807f010e4c5c608930d2586515c3d941558db201044d08055005605545bd8b7700fe441c5918849001a1544043901915ea2f3462b8b751e9a20245868b7900960db41c2868927fe27fc45589c702520dd49b94155801a010402a8849134201fc043862702aa1dac37441558c4e1b642e8804100aa00ac2a8807f010e3ae462189a910e22e34b00815516551ba602086e9152d1b6636c8b45008201544d0802b10162d44006958721a601fc043871d0db22d1402089a100aa1d16a4e800a8e3b1b645a2804100aa202c00689a116922124abd871d169a3f2c724471d8db22d140208055134200ac5a8880b001a561c67046e780aa01049b046d98b2e00cc5a486d90a1e0e4489f8b5119061b9c5a695ab0ef61c4441c471b8b2e0e44b1b47118c4a189c38d800c8dcf1b6414dc3911906143c373829b11711bbe3148a308db300cc58e86d91092214c1c28c8300fe021c040945315391b6603f8087163a00cc63f839b8736020214dc07f010e3e5c14d87b28ba723ec0b7c16f0ba616fa366c5d12a5119863878c470e190ec60a783b0858f07bc16344f78276566a146c6ef051913a6077961a85db13dc83c41eb89ee13a438f407f902601fc406805480ff07ac03f838507e23cdc67582ed0d9a19840f88f990b2e0464906846d23e20edcb078183030e3ad2330c38503d61b3403f86611e6e3ba41768249013a02647cc859718024832366c1eb2c6a01fc3308817178e1b26408939882bf321c783407f80fe20a40f5407f8cc200340f5865f05da26dc1c283f11e6e041c408805319061b3c0af8b7b16ea2de4a6e89b9178a) (ReplayFast.packedGroup 6 0x51c1b286dd24750dfe1bf897a808b1a5431180450c37203430f46158f1632422e9c57712ae1a0c5e98da9087230ea2dccf030b2d16ce476883a8adb213494840a381460abe282879d055d011634a86230b4201121d5c90910d2098c1d590e703f621f2256c627101501e61cd858a808b143c34a862300f20e9402283910aba12b441e45058c7e18f400d44ad87d2497cab1837918e654542b04045808a20f2153c9b917e20fea022c72f0d06165c29883eb07da202c2a885d107620e142568fe7008a0a9a256c5d10aa20eac4c5906a87670dac1b68ff707090ec663d859f20de0fea1d5c0df12fe24242b6869d21cd0e9645c850e83230db41c24151909a0f748cd816b106a204c40581910c3601d4907821f1c0e4e8203cc6951156188c2878721072a2134406861f0b6601e441a8c5d063e054419283a482a31a5445583950c462134390850f0b6601e441a8c5d063e05441d2c39125aa0de40aa41518d2a22ac311884d0e42143c2d98079106a173c1ca880d0c3e202c2d0872f0e5a14c41d583bd04be05443c58701115e23b442d898f029e248c1da4151909a20d462e831f0c2a05443728c0882a314c4406861f077a0cbc426883518ba0c7c2e7880b0b42143c34181db02a2247c4eb8715095a14120edc3a31085054630f850f02a212b45e989d912e616fc1d2884282a314c415b825f0c3e143c34a885b076a05440a7851d05b64b6c0ed88a506b22f4cae085ba87572134390883518ba0c7c30a85cf101a187c40585a10e5e1cb434185970a620eac1d8859f040216e41a0890b120a275c48c89350ba612b438383b28b730dac49243b199fe210a1d5c78b0e0222bc94583b280f30e54406861f10161684426872f0e5a165c29883b9105e0f741c8832507561dd43c58701076624844b983b100f2167a1d9c3b3075a053442d43b184021e2c192872f0e5a1a0c45785d704be216c1d885b912390eae19283950e5e1cb4341853110860fac1f6927d0b3e08042dc83ab123a262c49c45b9937a24243518979068d0eae192814d0756105c02288a10e2a27544848ea9068e0db48be45b38d2a188c4558395101a187c40585a10a1e1cbc34185970a621c8418b80150ed60ee41ee8391064a210c1f483eb07da16cc448896512e6275483580450e2a0eac2e145b38e5e1cb434185310aae15641fd85b3138e307490b82270486357c2cf45b392ea22344a485b90b66174a4a4c975123624e61d98707051605ba3b5c015109a20d462e86150ed6026caec854b20351dae426883518ba0c7c2d086950ed63cf449c8155070209b249cc383124b500c212476b909a20d462e86150d2a006c18f884d1812152c13687df24ea465c17e82730ed522fe8b183169173395418b48b39cba165a2e9c7150b760a2c2ab85d2915f1e2c3c686ff0b7e053c0a685ae87631c041d888ec9157143c25a8723054102b60568b6091474a542c947ff8ffe2c0218ec50f0e4a12d2177c4811286251c368822f09e10aae375831d04221f6c155821705dd0aae17e82aa913728345678a0a831f0cbc1b886f900122c020a1c399085a063c0a140af82262e8c057901485f70c9417d4885848a446a42cc7b709b61ef217fce0705fe558a384d65d2a590c463848310902b00944424003864e000a060c7e90181204e372885889cb1f9c272480f8aa254e2002c725000916ae2d588148c8316ac32046218b56188230dc5ab0c3518662d5960e804716ac01144cb8b561862263c5ab0995059e2d584c682c316ac0b3400d82c200320aec15d00191306260800c8c031804006415b82b6003225ec4bd001918fe31f800c8c6f18dc00646358c6a0032319c633001917fe2ff800c8bfb17f400645fb8bf600322fcc5f9001918f631e800c897312e4006480b901600323dac81300191296407800c859f1c943bb85390f6a27c44468aa1107218ac64989f311663444a4682cf0566129472d488586fa2b72178c01105e1000e0018a348f971f2c92a4871902e360a42cc38d1779114e763845290a756fc1ca4849a572187a13ace1704e91eee2d587ba8b370f042cd4845871a269a02bc32500ad10462028410905301ccafb454fac2e153a3ffd60d08c51fdeb0384628f93166487a440b8e56102a3e2d4eb0c3d1ece96084628f535304231477d8dd653823b9c3731a951dae03a8c5a8cdf00b433744a786fa129a3acd369062d19a633495f08eaf00bc5164755909e39c23a9c03113f11d1601789ce8e3b1fbc231471bacba4c4a161d63905851c461bc93da84fb0dec13e44c98ec21322385c38d25391be6a09861e8def110495b42c5858a167a01ad56b00691bd63f78e0519ae283450a85eb0bd2321c4d78eb72ab6452c3e045cd8b9a00321c3d52d2cba08ec1c34135826a164a1c3c113070e0d92379c4b50b2e46e41fd42558bca0952378c3190fb9014e9e680528ddb0d841bc83810015005600a8cce8dd3005455246e7802a431a371c015151d1b7e00a916e8db300549904027802a009a349c01529c50b5e00a82d68c470054a5a4475802a11d22e4c0152659170600a92f481630054058404f802a013a2d4c0150e15168600a8d488b3f005458b4597802a2df2298c01514d9143e00a8b94896b00545cc4465802a2162231c01517390fee00a8b52873700542d44395802a2d8a1c8c0151659)) (q (ReplayFast.packedGroup 6 0xa6414e839303e103be1f88857084a0e041b58429039e07540e080ef036e4bc42a48077052a0edc182802306ba198c3ed86dd026906de04e8ad305fa0da41db81598046032a077c59f0ada118c1f888570a1a006c3cd85190a4a092433a836907f6040c025812b0b2a22b41ca8c432275008602287210ada188c0648321063e0c640db8021043a1acc3eb886c804306dc0ea831901920fc4374801b02b20edc0ca82c700421acc35b857501dd1ba62a3886c836f03241c883850642167c1b68319063e0fc442b80770a920fec02586e903e20edc30c81b72c3d07c61c282c703e232fc35b8369072a112408180dd0aa21532374c21d054a415435b83b7049211a44f740c987e2215c1bc83cd07ae3394213842506a6086c10981cf06320a941db87b50046032224dc5470c6a19ea08bc117037d11161c283952caa0fea1d7c31d008a215c05c850f0a621c843ba80150dba43143ed87d9032e0c7c2a488ed00ee05a455441f38dd6215c19081cf19f255d20f7c4450935053e48e83af075a053c0a687010512097c421862d0a3903be42b831f0fae407c65f81d50cfd028e7129389202d01261be9441094d011602282a10e4207bc05183910092084c82a831d02d6118a024c50f0b2e012418e84b50dd2118a024c0450092143c077839503de028c1c881f30e420a8437886dd0d62349475685ab055e1c0c37b8d530fa618fc00685cc8e07525408c87108de30a8439086dd0d62112437885a11016154438185668de3165c2f285d11016118a0f9c0ef072a165c3be81f30bca1bc20f9c045054207bc39088270dba1ac422480ef072a159c4bd80ef072a01242cb87b50c4e15443bf850e814707cc30f80a3104f0c74378c80d08c5028e0f780450a1e012407781f30c3e0e543be80a28a53189431f85050c9a55ac29486f0855f0abc6ac40a38b2e028c37ec6270f69028e2cb877f12f60a8436e839510721bf437f897112e6209c6c885bb01460e12413c7210b9e17942b684628eff258c37e88388e07413c4bd870322fd07ce040804503de07cc25a850f0efe3d1a3d3c23f0f4d1dfe1f48047054107ce02282a103de07cc3bf47d59cba1ed23bfc32105421c843708d2510761dd4a6245b98dd63af20f7c5b90f6a187c02282a101de07bc2dc850f062e1a2400a83950b2e202c231831d0bca1b2c1c885c90efe28942aa8553107220ec4eb862b0c521e761f585c789e21b8c4af94428b7316e428741ef83de167c287831701de01242cb85c70c3e0e543bec5510f69171e3448e5512ee18ac31489c722c61e2449741ef8a1e07bc18b85a11ca907be07783950b2e143c231800b0e620de418b8531192621fc2f2881f0b36458a077c0450542143c39085c708c60c74399873103de187c077877d0dd6002c57083790b563d8438acad908da1804911857f0e2a307a3bec5970d6211b43be800b242a56423bec3170a621df40b4826322c6324c42f40ef886e1b743b5879d0efa3af407786dd1d7a349444c961b00351e7682a861f0f3a084c005479d8dba1dac21b861f0016024c918919a83df171c231831d008a0a84390879d086e1b7482a91f10ed634943d881ef0faa2b420f7d0550dba08440f78d6100ee05641db47d58132045c16383b68fa755ac378925c8f3b143c2dc87b4851b0b9c14645b98b720c5a3b5c46b0d61171e02282a10b8e0c5c3b38707955a22cc40545c79016165c781850e8997012c34488ad1296271c83986c11b42210c23e822714a60fa44c6439380960fea13cc61f064a1b2c1c840498a1e012413c861f0726165c1928391243e558a1c9c3250722044cab182ff0a0a381c78583e924b222fa04fc38307ba05ac04f83930426322a23bcaad1cb909e67cc80488397189c03340498a1e1c1c2318733070a1fa42cb85310092173c0e58391064a0c9c194861f0f6a189c3b583590b7625d44d491ef2106171c41e41cb80921c1c231831d008a0a842cb850f0e420de408e859f039609e47b095910f4a1b743008f03062d072e2e78463070a1fa43f385970a1e14c4265839508ee1ed43d2861f0f72380c196832b07f61b744d489c7062e00548f786c10f1228a2024c70708c60c741c287e9008a0a842cb850f0a62072c1c8804907720f341ec923107b6187c196832b07f61e741ca85e5103e288c4bf85690ace036c2268caa8f3b11b45ea8cbe8397143c2318733070a1fa42cb8531064a0c9c194861f0f6a1754313876b06b216ec4ba89731352289c41c91ef03951dae23187e91e5e287441c89352c9901263838463063a0114150850f06f2466c1a88213009251443b5879d26da1f4c1eb85aa8fa72b642349183221604642c3950a8f3b0de467585aa8ed71c8408e83790a621ed430f832d06561dac56c871526da024c38881470a8a1e6c36e87d88e2b11a48c184bd221610dc22385872315012602282a106f20d44109919b0e0e118c18e850f0a621c8438a85ab0c3e0cb419580490ed705a4ade8aa9085e16da024c37906a2084c08e919b15b21dac8c1936d06c6051c1fc86dd00911dae10980932b2212f43e980bc8e2b466c1bc83f119d60f5c9b68ad908d21ac43ea87c28e0f0114150850f0e42203430f832507220f742d083e3106a21346ed84b487c705ac10d8219042642141bc83dd104e0f8c1f287a502aa460c279936d0d62) (q (ReplayFast.packedGroup 6 0x3cf41d78009077e0c9418b86eb138e053c34488430b3e1b047d5878912ca18bc2ac8a288193011406481d510ae00841ca81bb02b6433c2ca8d1c82b7011406481cf10ae00841ca81bb0e42188c0db85950b1619d4885854708e5032601083950376011442b85950cf100860dd804510ae1c840c980c9106a118c17e867b09de15242a383912c7210a4213831f06320dac1c1807700360e14010861f0232293c0ad81be85fb064c390804510ae032441a8623037607540e781d7070a008430f81b7060e0fdcb1c840d0812443c2a392f10dd6147c17e839106a202f456c43078aba215c183839118421462183c1d7070a07540e08857106a118c00488ad072e167c8b383fa8193064c2ae81bb008a215c28785cf019217f462786110c26154418f83130382075c3368385080e0c1c212836b07020de42cf839101ba1112183c1cf2ad60c5c34481d7070a15741f883f70812187c1838391210a05ac10a8ad927421fe49268364860f154406e8306862701140648c4f063e17f42a885cf0326215c28784291b9610b41f8963907220e0c30f835d070a0c5c06e8689060f4ffcad3412d90ae1f8c79e866d062503260c9855d0376011442b87210c4603241ae86dd218a58e40e793bd084e0de40e786dd10ae04646ac8edd1aa6049435c40c98c46064c0dd804510ae1c8409680c90fc6443c3368bfa8193173c42b830706420c7c54881f11c1203241c2412d8b9e215c3758a911c120e140968307063e07c4064c3e7072203242d543e78aa2167c1fd804b0a1e0c5c344846301ba0db417e861f07e246eca95897b130207044b188e9084e099419b8516825b1bac2cf83fb152238241c2804b0aba0c5c42b850f018e03741b682fd0c3e0fc421481c10cd604b47be88b085fb167c1b680dd07f6012c2318009077e22b42b440c787220de46e583510426466c33580c683e317ec2ff8076832706ec022872103e257bc31182fd03260e5c2cf80152bde118c1dc83fb152238241c2804b07ce0f3c1ec861f07220024292836d115a0fb40d3884287cf15740c98397152238241c283170b3e0fec00a95ef08c6173c1dc850f00ee17ec20985171c3e0e441f380dd1e6e46ec113897b17e64ba228bc551009614c41b58379072203748dd8a172a5625ec4c28329064e2fcc45a8789187604a40cc8a2888270e5c5488e09070a118c1dc81f50826145c1b583790722037451791ba8a2f15441cb851707e216aa28bc59f07f62a4470483850096157442b8519085603741b681c12a55104e18c841308021fe42b08f3707cd0e5ea9683810dd60b1c0288f2d00ed0bf602295ef0c461c8417e41f18aba06ec02288570e420e5c2c281f115a20fe40e78119008e19ec6398edd1ab21524092896c83e316140dd804510ae1c8428b81f12a5a0e04190805128d2443a28bc3f70802443a0f8c585008a215c39081f10fb21f6c2a38319082612a6254801a83e31c84022855d0a320cbc2cf80150772576428b831906022b2c0f883850c3e03741b683250686241429289190db2501228bc1bb008a1c8400d90050042145a2c2c397077215740dd80450e421b74375859f15220fec70483850042012c30f85172c72146419280dd06da0a144868cbb0ad3459c09481990a4b167c19282851216275c5e5850f062e1a241fd83d30aa215542a993c50f1200542e3451990ae0e441bc84ef2746158414c87f88a2f187c1c2850f062e1a242cf83b910ae151ca0c867b0806105420c836325e2306c28f85cd0aa20f4c1c883dd0b550f4e06e836d05f50e5e0dd80450e42188c15083d307ba103c30f8391039e075c20183850dae0374ab583fb062e315c1c9c55110150d76022854710ae1c843cd88050fb21b7431142fd83261b7482a87b9269506ee022872103760bf43114313ac7210a217ec8572cba0fdc18c8e1305fa318c2a487e3049e09b20ddc0450e4206ec077c8572cba0fdc18c82fd18c620d42a480ef053216141b084151af90bf632e882f085106ee022846303761b7418b86eb0b3e0bf431983f706322b2c1c283fb0c4a215c3908313053213bc32c839106da0d72189c46303761b7418b86eb0b3e0bf4022863307f60fdc18c8acb070a012c312856107220db41ae85cf06260e5406e85510ad249e44c243138c660c4c2d5435d87220ebc1c2850f0e621ccc02285310042187c0048a4f138e210c1ca8c3b278a165423c885b22ba163c0b4915685fb597402241bb808a143c39081bb062e1e14390804510ae0bf4b1c850f08c606ec18b86890e621ccc31285310c76006c18c8acb0fc60e1427786590cc60fec1c8802123124a9c214861f0b3e0dac1dc8009138e4ba461d93c5108611f41f6885b0c66090c06c855905f50bf62a385250fb106ee42b90c51432073c0dd8c731dba0bf409286b285fb08fc4d9402180421ed2077c54910ae0d8c1b48413082a0a64077867a858f215c1cb40218e4215b431180450042215c16395d50dd60c84709910e858f47c42a4856d01920e442318857070a167c1b681f10532597433d8675038216541fd839500960374a97429986320c043ef41f1a3e215241f888571e6e0da420a8d7d0b0a19ea0dbc6dd218903be2a48cf90fbe145c36e87aa80430114390856d0c4603241c883f110ae0e140108429084a07540e7836b0702167c0778619076e) (ReplayFast.packedGroup 6 0x97a413c5510bba4d123ebc5cf189e0c142b382ad08aa19ba3e9c0db10a11ee65af868316b51eae582838715d91cde39b83508eff06a41e447778c66162a39bc215189d1c6642c871888bb15dc28e82630e6e117457341e583ca08c2146ca0d1426330444684911d0a1e8c14647519982310c4bb8d9717e11d1629a84e10f7d1c9e00e83408c6f18dc00d471990aa1ef2389c5511f9901060208792808f1b8494c804706061e9a381c5510c5a216c380c5dd2c511bc64e987f0851b376c7a387791cbe06a4146401d864e0072330c531008a143c3bb86608d530c9445288fb11e63a8415b46098d521822146c28d17b91ba661886a68a9f13b42a746d996ea2f445bb46cf86c6494c08c801b1b2a06d655780930aea161c657416180e62fdc2bf846701fe480c06681b502c102c672a80b08d73075c2d180b48cd72bec0e68371136113f65bc84fd16e9184637d80450dc6199c1458611138d199e7d586e28b7b1fa41d485bc87131bec02285310e1a0e2438741b3872a154437d80450a6225844b2884313ae262c1f6870f0cc217740d94611911a52322fec39507a735d41fd41938df601142e785fd0c1a0e542a8819305420fec16b8d7114e5064e1e983170c1a313c3b2884b1cc2064c37b86590cce162a1e9c6bb018d0d9e35b8f0506ad031e42583170f0a1bec02286890a6218441c283fb06ce173c2fe860d189e57bc1ca831f0aa235d4150880d0c3e160c4ea8965064a031a1b3c84b07a619ac5da83e103aa0d9c1c88dcb09de0c64436466baa6a15b41c883250c3d0f4e308838510961a2437d866b101a1d74405861f18c654d441a8549058e0e441dc859f01de19dc2ca83950aa20f4a335c66b0d720e4c1ca46b98cd60fec15087850df60114298880d1016187c2ca85590aae15e42248c71154611e423f89b90b162fcc312965d1c263684421859f07da090a335c2a10df601143448e0d08922a3416b46119096184454a81d70cd620d4ae687d10a8e2fa2335c1d710cd18460eb86111311198e6e883fa8c9b31d44054607882e265a263c3cd076e18643da4443a8fe110c0398719098d171e231841b16fd16262ed8d89101d16160ea840d286915a62fd81f124620c7c3a88281085912c6389870f0f1612c22a6d2270125149e70b8ba71b8d149604486308a3f3a141bf44eb8f0613aa28cd65d2935145e72e880a84e318342d18270895320e46fc864c891f1a7c3538687057a1d121f3c321176a21341f3446fab8e41ea186c7830619104e15c899b0622371c22c88ff0d0e537c35344098a72074c3f78e730f063a4450685eb0bd2321c4cd82b910390f9e1f08606879f4e0492843af879e0f44928437f8c5618a441b87bd26f2329444e403f8c4e175401f42ef8ef61fbc61a8fb519c2284c2a985550a1618ac5e582ee86bb2e343928b9085530cbc1b782c4841b321c0c7881b165d07865c981e1167901163908045004222ac18e8463041a0e54306859504e315e42368c62842f180c4b5414d8bba05341bf8566841b157401088ab063a118c022850f0e4209c431c82a906ba2e842c585930c3a0ebc99a86b7041a085c07f8c4f24ae318a1d7c021063a118c02287210c3a149c2a1866718c50d762cf850f008a0084455831d08c609c41548639096a1c9c39083fb06ba0ebc22483932a6a0e44204810302260e1402583e701ba1532204c6390b250f9e1b683e6875f0fec2cf87210d6e07d42c9810302260e1402583af07cf54d41c843af86da03748498367864a186a1aec3fb0b3e18e4627835d0d6e07d410d8391185220342c983850c3e040c025836d01ba0c94849435d8bfa15443088c4f0b9e0fec31c84fb0aba14c4224933508de10bc614880d0b160e14782861f0cce159c2938981130a18744a7890f0d763fb4242894310ca0e4410d920a860b173c89885fc855311e42468487062e477c1fd8317187627344a8872124ca167c1ba886f070a3fb422486b084e30084455831d08c60114390963906ba0ebc1f3861d08e630641ba80250d6e09cc1388267042e20341b382a902320c1400d43e7808e1b3c2cf836906c2355c2c48587101615441c2836b0aba213c1bc911d0722070420a80dd106a173c22243af87f611e456a80470d62167c2248d57070a202c2a88397108e03741bc8390872f172c254435dac720084022831d08c622ac390835d1522167c1fd884f101638244068551070a187c0258397075e040c08c801b048e172c2b0836b07220374192854d1a8e424a1d7c59306d2091cb2e43978b3e0fec025880b0aa20dd435986b103ea0e5c38883690722089c1928c7c872f1124081811900360e5c1b583790a9a03741c84397a2120d8460f82f308d22a54212435d8702384c254431384320dec98e43078db64a546f191272ad10bf623f83fa848318cc31c965d0c7616548ae8579221630640519297048216ac2478213185506ee00d956b224d064e36e935d20a9053e6bb8952819311cc60c8ec90afa086c8ce4021808a1c840dd8021072a0324306901f0c460c7c0a78acb032606de307860b15b216542c695670a5a455c0db90b08327011401083950192407c0dd88570e42151c80d815b8a46559a0a7c021072a0114064860d0c460fec307860b15b20e4428784630e62407c18f82ad0bf2215c298872107d20fc4b1c861f06ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4c5098bcb141a22345c29353171a40e4add93552732324c17581a90ba6078c33941ed814a009c26b8b7a814b2024052837902d60f74013896b03da2e0c7a383e90f860d84179924283db009c052816b03ea202440682cd2672256412681ed0dd90b36052896b06f2093414d8884849b009c05283dd02d625ac10f82cd0f860fa440481f5049a19345bc496b9012009c4b58b7520ee145a4b5c809004e0294842816b041625249a981f51016093472e8b7892b3093459e4949a4be496c04a823f07d234ac9b6493985fe1fe47034925ac7233f2391d21f0ac11bc61f482270ac11b668c18c1e814b009c05288090db21bc483b8b831f322ce40058c7b1702044c41887ef1cba284c2828bcb255e164a378c6d91012029401386f1001631ec9a984ad822620c43f78e5d1426141480b84ac8de3202405286f11f324e4458d92eb0d061c8c15489ba8de31b6440480a518f64d4c3788b3d0e46074c59846d9901202940138b7516f223545db8b230d0628dc5868c7b2c9e166436c46f19f320292256c1131796253c2c98479095918161b88afa89fb2bc41b88b1e895b33cc6028b5c814b009c0528b7510122e0c2568dda814b009c4068809014a03149c8800b25d64452052c4fd004e203440480a526a6145a27ec027101a202405284d78c9a0fa48e640a594b22de457a88d5176e2cdc59186f1220e0dc43f884fd014a283484584d70c0a248e1d18f4691e718ac49748ef832e24ba378cb7915ea23545918bdd06e21bc2385c0cf0e1523360fd8fc0916314e41bf486397062d3c0e690c08db32ec436c461d90c61a7a304c84f0c1a23ca0b8ce132cb903169df82c4815b1834a9a82ed012d009e056880911621874405880d11de0ffc01380c51ee642d49c8868919c21fbc2a88fb50c4a18b43178a0d142654b4aeb8c431d0a2f2c601878926aa24bc55d88cc818b2d845c98b8d167e2cac2a8832505524822013c3ff1012202c406824b0702384c062802717724d5431283e906c605c4007d2030232003c00d40279c260e049a9884f14d22d845c98b8d1656009c2a8868912c225c44eb8c550e12249457e80dd0b060bec1828608818b2cfc58d8b3d16762ccc3448ce10aa21fbc7da862d0c5e284c1938bcb018a329c9aa43ff827e0ffa48fc19910ca3d9a458c0ad1016213c406880911de57541ff8a911c1222c43f79391216a2834509877918863a14474883b1072300c0d4862d119a2aec598892f160a2bb465282eb150123363bc8b0316362c7457593bf0e5257d438148b1952238243218a6916c22cfc5958b51124a2c5457e85510fea03747a7804b141a28542ec85dd198e32ec432913522cd0ffe42783dd02d60de410d957d03aa0ffa056c80901590a365758b03119a2c72056c8ef0c8602b45ad8b8520ee2e0c4588b25051a3ac45c087ef186a33845098a0b0a162f2c0628f4705d606a449789170aa24ffa146c0ad051a22c60568b83170a41dc4778b5b14ba202c40690850aa22ce406788b11d622e044cc8fb5186a3384195832d0a1610c4368885f1e8d22c684280cf0fde28346218305123e54d2056c8ef0c8622c43f78a0d124602b449c8eb107262234660892116523e144068b3c9273190c49180ad07261fbc506888d198224845a78b2908b6539433580cf03ae0e0c0898c7b298524863bc824d1b5a24cc7a38ddb17ba53a40ef82e705620e9c4ae40ad8fde28344468cc116be525c056892114d624cc7a38ddb166614042da81a907d6245a491c80b210a05ac06781f5049a2d7c2a894e5169d22c6477884f16c22e4c3418923165624941c988b0924b0dc41548afd03ae46243844923901642140b583790aa2033c0fa802712c626e44bd86a1060a1c84a9a492196be2c7c4e592ba91632d84595892117250a365c28b2520ee20ec1f4880d239a22c2056ca0b16be02b458f868327fe0a32490c68316a21fd422d875114191a76390869d1bee20d248fc37902d63b6c14d891d910a562a479cbe724a2326c9f648ef909e183400c88b9117e153e2ca857917ce153c33a867f0c72075c60c8f7e917f165400c860d2a6a05ac07c82ed29f922e611296390b2a14b400d82472526158400c884f17ce455c1b448b195764e4459c8d0d049918263908fea84e308942ca8bae815309c42d18609015122be9b3870e915b10bc37148aba01e30944bb407b8cde01ec1a244338ba210ca2f1c7ef0867189c2a88a0d141628542d38c4312ea236c4d785e30ace16ecaad8cdf0866305a450c6810fe6283464996311f6a21f42bb45e38bc62f02448cb59286239721d8c3b1070920de66088370f46310c34196311121227643682ff0a092246435897706521d4c2b5833b257907fe341872f03fd21fe7dc8b7883ff07fc350486d9c0e044c11394090b2520de6db883690d31744018cbd918e900be018802d005e46a45224867965239fc591438b8aa21a247a9845b1aea1a7c19685dd071626e242cc457089a21560a7825e90a336dc3d1904110d6097a425c3290ea6365c35148478402154434187f51cea283419383291982310c3d186a3104e1d4a1bec785141a284c4ff8bcb06560cb43c48c3b14520fb44034359aac60df405742e58f0a15443fa8a0d14263304621888d12ee58c45e587a3104e211c1948da106b223bc1728bd2908f209c38988378f46) (ReplayFast.packedGroup 6 0x1bac769808f109a1d7479e8ffc811f21343758122808f21341ee838d1842319c52181af176a0d4c41a8351042a313cacd84f706b1003e00c819b011e003c19083e70b320e64057884d084a10ac54a882f1f6611ec276812f0fbe22a46a0400f814a0064405880d1012011c0cd8e1307020c8442681070c4e397441e877507d210942158363152a0f847ae800e820f0c844268b7516462ddc5bc8af5220e21741b88a0d142633046638bcb1b42089c8b581f517de0d043908106814b023c3528019008e023c4268809033600541c085a106423b0408c80a502aa10b48cb8a3f0eca2ed40c4835f248a4c148b540a587c20764af0408f811e2024023819b02c6029428b8b58814b011c047813f033620240b18f9910163974052413f9012006402380210a1e165c1ca82a107f60b5c55189c118aa37ec40540a5814a2dd206ac4330fdd02962a88b2316ee2d248838b370d02315c8188961067a37ca047c08f101501a6758853105420e441fd839505ae00842878385062e005455180d501ba19244dc89c10aaa154c23f8bf317ae31546d0870f0e1a39bc0f184d300d1023e404804703360064047880d014a2242047ceb105420e441fd83950042023c1c240a5814a2c8c59288d3164d02962a8813f014a234c59b8b49179a315a023c019109a0b44023860d0b2a433c0b88d5d1a390b460eb83e7073216743aa8d7d18c5011e40581710702066c00c8809018e3ac40288321109a011c58f89cb16b62d7c5ae84fd16661fd41928a0d142633046638bcb1876368423c82270b1609dc33481f50d461a745f74047909a0c841c08253018e190c1688e13008e006c36b8547100a1d342034047870220342a880c71d620144190824b0eea0d3c02382cd0df20c94196832b164a291458e8b2708b60e2c396872f05ca271c6608c43152617742b342e58aa230ec6d0847d044e16dc13b825f03ea177411940478aa20e040638eb10fea28345098a0b19822f2c630804717022e0c5928da127fe089c79b8b38808f031c3fa8a131796283466085510642011c1bf87f5141a310c3898a0b0aa258c49ff87d705ca15b459d40479652011c5a742d18aa23ac44bb89631296271c50689b912f61fd463082cd05a22bdc42e8b2485a31eb412582d106ff2c745938bf11b4207d4113916a85a31c4c3d1882706e2098c5778f0d28010b363028b28818f031c2874253839e0fe4215419ba4fa0062056c7b10851011e22d866a8033009c0cd801907ba02b48158046815b165405640478032011c013880905420c5c4058aad0a1e0114406861f072a14c41c583fa808f0e341ee8edb0e6e54d200cc027096a092c1c881ed00321a54404880d101601142878aad0c3e0c9412683950aa2011c18b868912ca1fac0d988af13aa243c316862f05160a2414386610aee0b44873404780322024023424d8b2a182200cc809004e07b400c824d11720e52126c019004e1b7c02282a1072231ec1fd8385011e202a00cc0270a1e0114150839100320e54406861f064a0fec7a9880a803307b4427860d0a9e00620f6c0270337202438340a596ea2d6c0528af6827f2ddc5ae8af9014b17447a7409f88d60572013c0a5027e027c013880a82ef28e45914027814a009c0bb8b7b0c4e066c12682cc8337009c0bb8b7b03362d842e886fb0bc505de09f811b004e07b40058809047a05dc72e82a921a108f67cc8b3683db04fc0528027101207b45628e5c83db2de43f78a1317963d1c1f48c7b09c64a4a0cdc6a5027d05de3138e5d0f061e04a508cd71c9e20f40cd81770edd04fe40581ed15fa029411e813f162a0dcc0b58213210a033c1bc802716f600f45b082531ec2174a11ec80b004e07b45bd8afd1656217450a8cbb06e202943138c751072556c4048b93158a1e2c58a800b16a2481c49741ed901607b411e9085101a0294067813f004e20241bf8e5d0836525a1bfca5916f22bd446a8b59161a2cdc2a883731bfa383c41c8a130bb23a1439487031e8d08f64058027047a002c404880d272239fc59b42f386e22ffa177d1030ce508f61e480a510122b14125802703da014411e87ef05e6284c742880d26aa2ee41bf85391fde4ebc5268b1d16622d34192868905dd0f260528809004e07b45628051047a1fbc72e8a1314162de45918b5916ee2f2c6ed8f470aa21a2466f92e90c5e4ffc1e441ed814a07b409f908502d60de41298f610426174e412959115b2024c1ba84d7976612dc1ced639072d07b60f6880a85e72de457a8b2316922ddc1b887f5186e20e450981a917964dcc9e2839c83db0bcc0f686271012009c3268ddb225a219caad8b4f157624bc8a58cd685e707b43138809014a09365628838847b0e04370823d0f4d07b640480a5004e2c8c1268abb03d9093646a8af516460dc45bc824b0702011c3f98b77141a284c28188390d1230dc4468bcb03520fa49b98e2b24060bac33984791f6e24bc145932883db203459b40a5814a2e140f6824d07ba05ac40492d503ea2e4c5b086831be22d42126c0a503da09347cc9392849b02940f680271012092c5bd8c7b049907b605282f3162a2bf40f6837902d607d484280cf23822d42179c1ed02d6421401380a516f6092c10588091292093612687ee83db02940f682cd901a4e4a0f6c027014a2dec57e8b2b10ba092c40481ed049b)) (q (ReplayFast.packedGroup 6 0x161c36d40ef87ee0d6c934965d0b25031e1ca838501ba003c2cf836d008e00044058551109e203430f83251012143c02285310c8620d463183b9099a0a14486890918aa32ec1fd804b1a9a3e5441381290332072422488c70d6e098c0fa830b050e2302053c0471012029c28780c70326011c000875d18c6152442788350dba093c3f1965d0832103a053c00f008e2a447048001008e1d74405884f101a003c06280a716362ccc5828aed1662154406e87f51e9e28342e785dd0bb2310c66388350ad60ee4226834911861d5a053c001008e1d7400780c51016213c4068809014e2c4c5818b092bae2ba42a880dd01de0ee441a85cf1e9d03be17d8f950d120492053c001008e1d7400780c51012029c2e795ef189e0ab418f812d0dba1fd45068c4301de2d7c0e6830481df003c06287f5142a32ec98d880b101203bc3f48551168a2d74a1880f081df003c06287f5142a32ec98d8a0b141a202c40480ef163a0df459340ef864a4ffc90487fd1699029e00080470eba003c0628809109e20d41dc80ef081e10540e784030cb60d8436b822706021fe43ba86b70fea11245068a13198e2f2c05386c325d24b9c59483930cd5029e5938b5d15f20c941424001808e000445f80470002202c09183950aa2029c406861f109e2024556800f0dbe143c02282a10a6205ac1bc81f5231e1a840eb89b9070a2f5c2c140a7808e029c0004123808e000401380a7814e058ca9a834f0245029e1ee800f0c1a37048678bb50ec603e405382d506ad048e1ee812309de0fdcb2e840682c7184cae2800f024642141bc84ef2c724e848c1940f100a1e6c8c54001808e213c00780010c1a202440681630b3e0e441508cd30dbe187c100832502e212d44058e651cf226e44e18bd7121e45745568933019e2f742da81db068d05c6023860d101a187c192800f0b3e080440480450e720e141b6915d019e35aa0b1c0470002009c306884f0b2a058c5da882d03aa357433f965d0fa22fea0b1c60d0b2a15e48ae90cf0e72213c41a8c6307c202d468e8f7f082a100c31c8a8518310006404800082ab037443b8c4906090006000802705420e541c886df004e12d42878393001e167c73289b927fe186a000c80900020a8436f880b072a0e442a8800f0b3e186c10093ff054d0006000880a82a31a0c3fa8a0d1982331cb1888511f0904fe10086831982331c0ff86a31d520d1422c83bd15ca5032000c001020b011c0078c8c8003003c0628001161e2c4c58486830aa22e9440695d68003003c062880d00022e0c5af8b29167a2bec10083250fea2f3c43b4001801e03140008af115d6211c57b4001808e203400780c50c8604fc52e8b2516b62ce419280dd0aa23d3c3fa85dd0bb2283450a8c43198e404465d856b1fb20d144328757118e222400081050392459a09fc7ad008e190c00780c50fe228345098cc11886331c4a781ff005e04fc58f8b1d0aa236dc22d804b238a1f4c2b5413f8fe2283466081ff142623a466386830402211c09f86a3168a368c22c80a4827f1fc45068cc103fe284c4748cc70d06205c42382010d462d1435092471ebe116422782df061e277400e8900824b15045884107820e143a057d35b106d023e31387f32ab621a2023c00f03da213402383dd02d60de4057808f072a165c092875d0426086c41a83e30f4a01f42798814824b202c40480210dbe0a846b983fa82470de40b583dd109a003c2b08425063e483a047c1ed008e0de4057816b07ba2134007808f0eba20d41f189391e16196a057c3dd109a4b547b08bbe811f07b4023884d06f205ac405800f015e24e404794510ff21c8a057c37902d6003c0a887cb1239023e0f6884d008e202c5ac855116ea20245bc8683001e2c341bc880d166e29640b5908507ba24e4847814715ea49341b993a10fea05a41f28c0b1135011e0f68047101a02bc30f83910b2e003c2cf88090a1e0084405808f0ece0c5c00a83fb0d4a0e14298862709960db434481230ab23e12091c6890c4e14c42658cc7111a368c387828b0711023e057859703da011c40586270722203430f83251012143c0478107862e005434481b2815f20340078e39015e07b4023880d1012202c00781230ece041a091c809101a202c007808f020d02be0578b22820f4c549e98e5c815f20240f68047101a441c59b800f161a2964154880b16f202bc3b3908f16ee2d24078c68924121fd42ac855714262f2c7d586c10f124f143688a2910be201a057c80d220e003c154880b16b21544047920916ed023e426800f0cb645c41fc81191dba08740928f0b00e23d743734047901a003c71c8047001e202c404808f270d02961f9804b12064402047c00f0552205c98a8627167229245828b3d25d61fc43418839141a28dc3c6878b0dfe331c4ba872d18ea277449787e90342170a023c80907220a8436f81ed0b2e202c30d862710120084007859f064a011c04783950ba215444f483b0811f1aec007859f0402202428780210a621eb41fd86a1137227044e18bd712a221d4487808f0f1602941c28113200a49a46a040a586da012c7e2910111fa23fc4a088650a66426a047c32510861c3c1f483a307660d02023c3250a1e0c5c00a8e2113722fcc5eb896310864f8407885590aae0fb43084019893e21f443d400f80320c84023800f0eba) (q (ReplayFast.packedGroup 6 0x2ce464385a4815f000402681890fe628345098cc11886331c4a78bcb02aa02bc22d802f00f62e445bf86811c2a1d443f48a831142179c2d34155809a06240aa807b8fe628346218cc7190e271403d8cc1005e05c203dc7e700f5055602687f3141a062493e8154831300045978a4516462c742f287f31d26116c5238a0d142628542d380b90e821cfc6c987e50aaa154c6218bcb135e37c42b7908302f223d44458b272ae22c0a0a8c5e5066a0cc466a8e80815f1eb43f98a0d1886321c66380af138a05449ba807b02e306243f941518fe628343f387e901dd02be00087f3142a26bc5098bcb141a331c6608a7117222dfc34096311c2a02bc4508977239e18ac8a585a710d63eb42f3825e815f00045bf8c930fd20c940578b430df63e640b88b0080f71f943438685007201ea057c0010fd21f9c3f98a0d198e310c660802f01de2dfc0578b9681bf215c0eb92a70e11029e19280699f32187a026c04d0542029c18b8681072a0e441fd82d701be0544ae485510c6654b4252806882a3000418b868108c614c432187ad02a215542a981db03c607ec30181e9040606cc2f682b683d30f1c2f7898283c730f45f841db80021eb4321853108c605442a8863301ba54b41c241518d021d4491f815112c638348bc894b138e17b44dc874101ae30745f881fb0151037e340839501be07663f48333066a314206fc681072a1fa43a889c7183a252c192861f0f5a037c4d18dd718a2167c390804503ea0fc45cf80f281bf000419483270fd21a041ca84630a62190c06f833b067208cc7d185ed1446271405441b38aaa21ac3a9825f0ade31349dd419b8bda2f8a0c9c3c70bde037c35e4163878a080c7dd4151878e17bc06f8a1681df33046218c872c6225dc4e291e11095013602680ef16b504a64e582a881df00043218a51163e2d9407787ee8153018c12f896f0b6e14fc227847d0931013600087ad0252013452e8b890152054457b40a980022e243f78a0d00122ce462180dd015101363d68643014e04a40c9804d0fde1a045068a131982253c6308163190e47846218cc12c621244154837115060e1c577404d94c22d3422d87ef009a28343f286870d0a33046218c8729ca3b7c4e2866e8327000432187ad14e22d54a9b8b910d0201363f78df1141a284c10081fb040633046218751129e1fa4541886b00be21e44b38915238a05f489b804c83132834b18816282e300041b887f514262f2c5069631198e310c660868101ba29c45d2921d0ad60ca422a801d0da2277c46f894317d633bc4c881e5220a37fc160874682c71fbc5068c87138a330461c93bb04be21ac7da83290ea64b248f541298002029c3d68b2f148a1fbc5068163023604a20b1cb27163a50a43f78a13179630745928df102c62c7422d8bd10e4207d40b880f3018905c60008b2f163a1fbc5098bcb1c2a116c5e8873f0e420afc0fa87ad02e203ce42b83210702094c8b58799047603cc978417180022bac5978b1d0fde285465d8a13129e2834621845b148a190c581828d03f2448400b89fb12ce18cc28e914b1945048e09187ee82d7454c41e416380022c945938b2f0fde284c5e58e15141a46846439429148a02e46ec8ab12a12207441d8839186a17bc15e8882814f029c63d8c8c82ab00046638c4319822e245aa95372c6201b60008b1926b201b48228bf12142120c72184e1058219ba0a8c7ef141a04a651081258c6654b2091ca2114190416319858c814f029c1ca8385020a00041fd83910542118cab888110b3e187c1b68861064a0efc3f28e18820b029c02280a7070a0e541c8810506da011c2cf41058722037400084630b121ed434940c780022d9405c8b5b0f7228dc584912513962cca053c0010c86029c0638a5116b62bc45b2885d01df28344fa800916be204459940c7818e55c406287f5141a204400080ef167200245c440ef998203bc00492eb160a2bb4598902f10c103be0008b0116aa09bc58c40c78002003c5c48af701720dc406e91250b1202b63da8b38801f02b405c800f15f61fec577400f81720dc442e8a1f141a28541e283c71982310c6438cbb10c6007c558931b001e097a056c00114e22e5c580837101ba1fd40a88a0d1686310c054c80f0f69029e00086bb0c861eb45978b25163e2bac58e845b0fde28345098cc11886253c76f80a72ae21e54581828d2242005c23c84ff12ce1b6c8938de3128255a4242842f01fd029e0008b25165e02e486b8d8c81430f44056400f8fe628346638c4301ba26d4435856b09ca003a023c85706420e041298034804f0c843728d66801f2e94b15832706521d4a000c027008e00041ff800e804f003c1ee804700021d74a9a8c4f063e086c0fe8366801f011c0008027001e07a4126400f808e000401380a90c1a003c0504027814e009c1c880c7008e57bc013884f096a03bc0eb8383084e21bcb1c40ef872a0e1406e800f0b3e0db40238c4f055a000441585cf10161544406861f064a14c432183fb088a012c1828a1702aa26044c283bd03ea253c45a86b7025211240cc905d039214d428940c7814e009c1c881050002202c01383950aa2203430f83251012143c25a80c7193605a40778317020e1a24317896513aa1982077c0470002009c25a80c719360754427800f0ed220b4191882901de10a491d913d06d2) (ReplayFast.packedGroup 6 0x5ec0be83488143181c2fb406183aa028200cc04b003100e60008b25165e003c2ae803917521fc45068a131982321c742806101ca00045978735103a29144db8b1b228a0594377912d04ea20f20b2c001136e2c6c8a28b2f0782092c0be8735148a29fc3df8413163903960008a45165e195c4db8b1a80c30004007855d165e291459280391606059403087b51c710186000800f0aba2cbc5228b25160605945d487350fe22834643881d02fa284c74287ad0c862c7414d817100c2348c3c080e482e32ea40be87f11426253c7428735156a29fc26e87451ff61ba412b87751e1212720b2cba90e6a1fc45068c87103a05f428186571326177c49e80e58fe2284c4748e85141a330415e830b0d4e1efc1328497158d00e6595927d00021fc45068c87165e00e45918e3901ca055678387b481cb000432f8b2e8073000458187f11426253c4748a0d190e33045958b25148a2cbc007855d0c8600e471d881d0b9e05f458e8a9101ca05440b28aeb02aa1a9c7af84590572200a0b2c8570706075c2d192a70936043c00d415582fa0af434d8a7f20b905460be86a127ba0af440140e580022c740be86430fe2284c4748a45165e177c7048aeb00962fd400c40af8632006a01ccb2b1606003c3908a91007100ee00681be80732c742ca82251c1214b40dd8aeb003611e402585f3049d006650a8cbb04c60adc463889f1f160392007c001001e0e5423182a1003212d401c859704aa0fea01cc0390002003c1508463003212d439a8395072200ec51189bd12fe02bc3f282d70d3d02be1ca82a107f60b5c237403b8002118c39a91d5007500e600782a1072a006401c84b4809b15dc2758ccd1ff500e6000846307221cd401c87b50d26033c06e8dc5070900ee000846326be031a01cc5510bb64754a428a23137a25fc01c856708aa253472986a1078a1a1c337400f80020064007936100020064007804d00762e2495f8b75164a2e145c087ef02ca30e45068c87232202ba07dc551115502be0008b85142a26bc5c48a0d190e206c52e826305ba250c5098bcb1d0a169c61b912d28da0bac652807ba372128a01dc019001e0134057803b02a201ea01dc00100320134057800f14e22dfc5cd8b9100762d52007c0010d76003c58f8b6501f600040078b6516b62c7c00c8b61009a2d645d487f10baa283400487b50f89003e0008019009a003c5c48b2502aa00045c492bf16ea2e143f99159141a1f146438c4b1d6e464489685a728da1bf4aad4155855226dc63b87c48253052c506407b80f602be0008b2f164634cc595404d800200640269361000201345b28b5b163e00645b086bb015e03ee1b78c77247902be0008b65163e1cd4528864317521fc45068a131982321c4ba800913ea23a44e2881d16660f1c4e58b092772468c51b93e51006098c12f87e50fce1a1447c85030aee2554044c17f096601b605b862f0b85013600086430032013403680af14ba2e245c28b810fde27dc6708c39141a284c6218c8700123a145e58eb7232220ec03183f30352269449883ef107606a40448ca505d61ef436186c7087a176c31840af800201b40268019015e0aa41b88387291d03be0448ca50e3102be03d80010fe228346608c6114262f2c6638fe117362e4441d94d510724cdc70a81a90a161174820892e80db00043218019001e2e240268b4b18722e143f78a0d190e3adc52e919104c6231c7c580091672285465d89b71f322c3c8b38af6801f013403682a90a6e31ec007406d809a01ec00080190fe22834b188cc71886330407d8b552a6e14dc036404d800200645978a45164a2cac39a8b1d0fde116c7488a0d0bda17bc6608c8720f6207415e848f127a092c53e4019800202bc00c8463072a01342cb85e507220a842988155062e1a041fd82d71ca20764ae487410e7e15542a98129049603bc1c283771f32244c30f85c90756288a077c0010d02324c23185e501ba39bc4bd898118862fcc5e289a91c2a2fc48f781fb0dc502be0268019072a0fec1c882a102aa0c5c00084630b2e39443a0868127e217942988129015e064c91f80ef04be0e144358f9903f600a430f40af814e02bc1c24155809a00641ca82a107f60e4493e81298b2e167c04088930c3e3e641c240ef8002118c2cb85e501ba27a435e83bf018f1ed430f40af80020e0434084630bca1fa41928327065203bc30f89a9138e0fc484191ef1c2a22b490140198002006458f8b650fde28340048b330252006458f8b5b009a2d645a287ad018e1bec0008b65163e1fbc5068c87138a3cc45288e1704c6279c47f82b700122ccc50a89af142623a46638cc113962c249dc910127ca120c02587c1003a17d42d383411032388200cc001015e00645c48b2506e22bdc3f78a0d00123e6459c4019809a02bc0aa82a9003249f40a8c3710fde30e45068a131982310c004894f18c200d42f281510d2e2a0c5988f9915dd00d611e8af480330004057804d02aa0dc41548b01006a00045c8868116aa0dc45808b7f2a6e29c43f78a0d1982432c7cc81fb06662d0c00c95c8806b08fc01a83f914bd05560008b2f148a2c8c58e85e508b61fbc523840b141a284c50a85a70fca2ca46218c8717fa2f2c4d7819b0ade207c3a0908302f224f447a800b2ae22c9a057c001009a02bc5c492bf16ea2c943f99159141a)))) (q (q (ReplayFast.packedGroup 6 0x3824575801902d22f84a6d807680db00e40088643001e157403680b91d621fc451b8a0d148227d4589406d817200445938b29160637643f891e51072021c506822d04563304643888d15ce280c40e8bdb10760e8c4ae401380022e5c5c88e210e5a309c53888e917961c1421881e3002500e6000801117221a0458c8b2f0fe21ea45068a131982331c5e58e15236201b401c8b9b00863f8461b8c33107100e60008b2f16322e449ac8c2709be1bec3d680a1000229c401c8fd912b501b60008b910d0246c470a9303107220ec0d48787125d00e61de8c78802300e403681e900221fc4041ca0d001202b2008c039002207a40e9808304961cd43f88a0d1982321c0049583016e10244db8b30816f1cd405b408380da129432181d303d201b400887ad0072003c2ae808314ba41dc00087ad25f21fc471d8f91141a13646438eb7156a4bfa041c0010f5a4be43f88a0d19820024ac189f50105074e03680110f5a00e455d80ad043a00e400881e90fe228346438eb7198201b4007855d0e6a2ea40ed8ec7103a2ad41e382b704c624ec0ff840903a6157c275862b0de908760f4806d002200e432184a500021fc45068c871d6e33043d6800f0aba4be497f8ab12b060f1c55a8a7f09ba3e44765907683d30044036815f8fe22834660888d022b12940008b890f5a2e5c96f8e891266376c7a382e70a0e13440d48bba811300045aa406d802200e4007855d00da0454044815f16ea17543138e4f1695057e39a8ba90fe217545068c87016f26dc9b140898fe2140c10a8a0d1982321c7978eb702be1cd47638993016e27d412f80891619057e3f88a15135e283410a8a5d16ea098c2ea86271cba057c27587af0ca102de4c980b6822b000403680110f5a2dfc3f88e5d0a06284c9a78783129e2e5c29b800116fe189c3d686bb16322d5470294f519ae175c8a58c2d0edd01b601c87f1141a0454004806d03d226dc59c41e980da004408a80390fe228340048cc10c86003c2ae87351d8e27d429b8083936e2cf2036c11500221eb401c800f053601b400887ad0536045401c87f1001e2d2c04181e8842b1cec2ef8e3a83d329745098e85141a321c3d68b8320ee4bfc6ed8f4722be04c43178ca5111d01b63f88a0d190e3adc66085030c86157439a8ba9016e3b1c2ef89f500da020e1128595010502264aa87f1141a33047638a1311d225d41008a3727ca120c3f287e711f2022428e406d8fe228346438f2f19823b1c12f8955142623a44ba8b131d96080451b844f27ca1f943f388f9096651bc036817e822b00443f8817b0a6e04520d9d65d0b1505ee0008b89141a22346608b971266376c2da8920822b00045c480110f5a1fc45068cc10072003c14d8b191cca2e5c000864315560894041d54b0a5a1e8404140b78fe228346438eb71e5e284c7428cc10a061cd45d48ec70bbe0fcc13182b7120625a449d853b1dca3fec3df8201061902462ca81148023004401c927d016e1fc4506800902f500460088039012200045878b890a2202b2048c1b30016004401c81e9001e1fcc5068c8703da206c2e78cc7042a1ba46f484490fce024210ac7b51a1907fea518ee483db129405c41e98002002c008803916324d640f487a9094a532a0f4c0010fe2284c4748a0d198e33045a18a71094a2e5c39689dd16aa120c0f1c00114e200744808f991602012c7af82bb2201076e70b91a3161906ce00780110bf206cc42b86330b2a162c2c681d98cea45d433c848b0a92075423891570b0106ce00881718f6a4e4a008c0110fe5045637295950f2a35547a28e8324ba597408a858c802305c401c8a0d0012004493e817a831328544d78a0d190e3c1c2ea8721095105ee4db8b3e82e3004405bc00124fa2e6a008c039001e004405b8001161e2e145c48a5d0fe2144471d8a0d1426285459c85d50bbe178464388e919762dd440e83b9078a2d2c1f982631206231c7c5822502ca2bdc0258773067e44020b2c85703ae09a46a840b780022e2405c8b0f0a2200be4088b38802300e40078011005e1aec2ae87f11c7628342ea8cc100123b1c4fa80b7027f2c144088b1281cb215c9f3965c816f38ec2f087f1141a330476385df190e271415b893b07e6240c4718a1311d2331c001402f8002004401c8b1926b21ea43f886e90fce532c34186870d0a28340bf897d01ca00043f88a0d12362c6405b802e81cb000422c8b54816f00041dd80a190222d0a017c00102f229c41f9825f11ee24a42db83cb016e1e1c1da883b05d20a3a008c0390d76003c2ae87f1141a284c6608c87198e23a401780a11e5e02e43a0873f00120fcc15b88e3120624ecb01800384024f94187825d046a004400186871ebe117a050c0010fe228346608cc7005e4d6405080e500162dfc31382f918e903960008b190fe2284c4748a0d141604fc5aa8a9102ca039415d8f5f21b105960008a15197628346638165069205d43b990d882cb000406780d91602168c67b413f80022c6426f84db16aa2a4489090d881cb00046638cc10aba256c1f982b70d06240c8808b550906012c00e89dd027e258a050c00126b21fc45068cc1198e00bc4ba84e10142002c5bf8b4313ba189c72e8c750fd20ca4aad80e510222e5a072c6270c2a1bfc45d40a180020394270855d0c862d5424185f701422654160872681cb) (ReplayFast.packedGroup 6 0x21c31986790cea45d40ea8547183211cc8ce85808027000c0098b748067189c0c440138002000c5c487ad00222e045928a5d0fe2283450a8c87135e3cc40098f07222e3c0c54584db17c9004e000800317121fc40418b2480070004019801100064b0c71387f1141a321c0098b91171a00244c987b5290d004e0008033000600443f88a131796385434091b11c4e4b0c00993ef107220ec3158039074224ba01cc0010066004400187f114262f2c34091b11c2a4b0c007855d1c4e004c9f788390c56112c72e86c325e6092c177805e802700043f88a13179628346608c61190e4b0c00489c51e62521c65c862b0d91000e009800300721fc450680090d02330464381750022318450a89af1416284c5e58975198e00cc007855d234246c470a80bf1e6232e415b83f300c6105c12f862b2296227c470894511ee257c41e8e5505220fa40d080fd016e04f40bf9103102208c405c8ecd15ce10ec83f848082ff155c2ea84b30b7d04f659e813d160902de3f4817f016e503209ec381240610bc25984a50baa16fa07ec00f00661fc40088a0d198231843408c8702ea00248d08a0b14262f2c8d88e15017e3cc465c862b22960adc4708a15135e1eb44bb801d026e03f412581e51d9a11f409e865281fb20f41f48c610f5a1ed407e41378baa0e7a07ec2b7003a343480284830a7a2bb205fc7f1141a00242ae89f5166e02ee4088b78816f080444b8c272a0610d42db40398026000c01987f1141a3304643801118c22c8c01c90970bd6169458d403996461a043f88a0d1982321c0ba8a13179632e43158f2b10722c6c4088dd88007004c62f8039001e15740088033164e2ddc5308c871c2e271479882b71276097c45b826313ce23fc46f841700122cec4ba8cc719821eb43f88a151976000c58880b707020fc47cc920315f2553c21781030ab602ec4618127077207049de40b78c4e397490885590baa556c3c98509291203f2001c7f1142623a40014039802200cc5938b7714c21eb43f88a0d1416321c0048e171e62271459d826313ce1ed431392110baa17d446d4013800200cc008800f165e004c05b800100722e4205bc001168600045c887f10d02284c5e591b11c2a2dfc795808b11ee112c5068cc1198e017c3f491cf0496285465d888d12361eb42ae80e50df602dc8818abf051e11e421d8e250ab62c0405d80c3017e230c09383b5077207041f493bc816f155c05b40e580022e448d8857111c213c44af8b9726063c0c09b405f80022e443f88a0d0d023e145a1803987023cdc11391e510224c0a009c00100222e4401987f114261a045068cc719822cbc53887ad001e157458c93590f52002c97994d709be2774408801280670004008800f00be00cc71380010072157432187f1141a330463089f50012521c12c8811172500e6000855d0c861fc45068cc118c227d4004948710222e2a019c1e303a600e402f8011001e1fc45068cc118c2129434087f1141a3304643817514262f2c8d88a15197608840198f2f11ea452c317883d07d206944088595173e215c5768127070203040679203088215f2019c2210fe21a045098bcb2362285465d8a0d1636076c57581ff01ca00cc47a41758e82207415e86a081cb16542f08d93077205e40ba80e507bd00ce1908857032e1e64019850c84431fc45098bcb141a07a410ec3c3201107a664387430d0246c48d088f510b600da0f1c1d30fe22834252805f00222c9c0e98039001e002459d81db15f2321c79789c5198e29845a6859503fe07a410e881b0bbe097c47c81e32a05087639f869904be540c47c41e980122cec6608a611b8e07a415b41ff8b2a2f8430781d507a203943e741e983b6330453081e912ee233445241e994c2007424181e383ea03ca0edc85703b506ce2ca8e130365076e3f686b923e1074e02f80b9001e16540e98e3b0fe2173c1108a0c83a7017c008800f0aba29845938b8b0fe2283432189f48317003c1908381244203048b5852b03ea28047468bee818316542c5965d1c3a462205bc001198e33043408a7109e215c44f1801d12ee473c45281fb124e2fba043c5950eed017e0008011165e00e400780010c862e443f88a131796021c2ca805f17363f8467980a1ac2a20e202fc00116aa129400087ad0df62e4434087f114262f2c8d88e15141a331c660805f17de1a8c241872109be02840cb862f031602b441e827304ce0fb479b8b428143000453884f10ae2278c00e80a080bf00043d686fb12ea33045c8868114e207d40fd818b089615c405b88bd114a017c22c93dd12ee3e1406084d50d3d062e000832110ae18bc41e8387070203cc1f4874f031502de000820303f633045c8868114e213c42b889e3114a1d1c4bb8717003902868e78746810f00043f88a1317964c0c382883908f21894555858a80db09b405640398002004401c806d010e1fc450680a100122044a4340a18022003c3f88a0d190e27146608c6114262f2c321855d10ae028434091b1234202dc13680ad0e422f8471d8bef103a05a440181fb066e107205bc595190e27140cb81cf0c7623d433c8f2f0bf102b642b87990fb21f6c2a380ae81431fc4506800910222cea043c0010072004459387f1160628346608c3f2342389c036800f0b2a14b43cc8b03148a190c008855d10ae09b45488b1d2aee)) (q (ReplayFast.packedGroup 6 0x4f8a13cc04f0dd61fcc13c816d1022079478187b484f30c8401987b483b30764591813d000e2cda0ecc20103b209e45228b1f03a62c9c58d8b290fe617947498a0d196e019c1648731190e18a484b836790b6458a13cc24b04f2001c0b681e50d120d9c3f94279847a02fc5248b3b167a1fcc2d38a130be22f2c31481b283b30c8402786eb040209e40e981d90fe509e637d87ad0766001c13c818887671bec3d68b3304f31fcc21984a484030804027839104f2002c30f8811002a187c3ea859684f30b842cb861f03b63cac18b8c93077e09e42ae835d0a1e00843448e551e06458c81a83e907d6288c2d484f11212259493288c3085e23421aec6eb0e961dac1ae83b18c4e12921b0cb7716f231a458642018402002c1b0825d027a05b43f98a1317960eae6498393902206cc0f24361809e0d84408839316ee2de4586839f8fe231bc5094393809e0d843f9838985f21ed21b0cb3700632c1459d87f114262f2c6348b3d0e962cc447483611d92028c57684a5009631d421f803086c31fc450988e903ea4f9425280318baa00c217ccc750c4e175417c420184022c9c59181d3148a0c8402786eb05c22c6c3f78033141a321c84b8c931e5656642bb836106fb129459443618592192c13142018402013c09e83210dd60e0417080bf06c211ac93280a300a20fa4b1c8e7d04fe31d431e86af06be164c09a8ed886c305b4375824b1ea20d840f281a10d1221741b3ca0d142622345e58f2b2b3203921b0c5991512516a100c04f04020b861f883810dd63e649018adf1b2a20443b58f350eda0f449de8eff076d080619086eb0fe22834509800917962cec59b8c9303662cf40ecc033094906ce8b18e550efe36820b2c1b307e20554243926482c70edc821915c814b003c0ec8038809f000c03f864307220a840ed8531001e157402780450a1e058c4fa89f1014a12d45568ddb1e8e1edc7fd850103520b8441f851d07f623f48af831104c608041e38fba814b003c2ae8003072214c403f86430542076c28789f511ca01140b187ad03f608940ec83610c3e49f42cf820119660fec7dd8bc507720f1c51281651d4a0e142ef80a486c3000c1c882a103b60efc7dd820106cd076642b800f0b2a17e4319877703b204120fdc55d072214c432181db0a1e27d44e38595062e30ecb0a8e54809f000c0278255102214dc2e0404f809e003c03f800307221294150837f0df6076c29883bf03f63eec18b82010122167a0fdc681064a00241df9035138e3eec5118a1d2362385410181fb137a259448c836127ba0e22027c00f00fe000c1c882a103b614c439a84b5094a0df4048859f06fe08040048029009e23942f0883d107632d4017862f213e15da1bec00303b60a84252873f0e821bec1c883170d020df4408839103b614c430f85c9064a00a45118a1d03f6259448c83898aae1aa21bec2a1062e076c39f87410a621784017837f0d0200244e391b11c2a216c01b857686c30c946ad88a50c8a4a8a05bc9c51c2e3cc4131407f80060a8405b84b504aa165c1c883610c3e0df41c4807f0f690e262cb836106ff204430f437d8542165c12a8361136e187a1b0c1db096a1cd40048a7913e2167c29b8aad0cc50d7641e83e924c90556aa78e1328c502de00185970542003c05b831706c20114287835d00060e4415081db02aa288c4de8cb306cf49f42cf4155800605540ed435d80060d721b0c8110006003c15080b7062e0d7630f8241a4fa002a000c00104810836000820c86b700041ae43598002171a1abc0010ffd0d3e00085aa86930004310418f8002063a1a0c0011fa10cf6000948682a700040a9407f800201fa19dc0010f750cde0008aaa866b000438243338002395a0b9c00102e50cc60008e8880bb000402e4329800229f2187c001269d0c360008fe0861700043fb430580024b8a17dc00129e90bbe00095aa85d3000440742e5800254da16fc001250d0b7600094ca85ab0004a6442d180021f1215dc00110910a9e00087b285230004865428f800252fa146c0010c450a16000944a84eb00049b0427380024b0a137c0012835099e000942084cb000478a425d80024bca12cc0012605095e000871c84ab000423a424d80024b7a11ec001270908ee00092f88463000498f422b80021dc20ffc00114e107960008b9683c7000423241db8002118a0e9c001165d06860008b00831300045b2417f80022e6a0b6c001172104f60008b7e81fb00045c440d980022c6205fc001168502de00085970722118c35d80b7008a143c00a8e5d018e1a041928009077e3abc4e38fbb2362368470a8f2b03f619ca05bc5970aba1bec40880010d020e4423185310c3e0c9400483bf138e46c470a8f2b0ae2022c2bb889f11ee02dc05f881d0d263eec5118a1d1ef2259448c926302da503205fc3bf064a1d040178f310bd6287435e8d07123205b47ce40b78002118c1c8861f077e14c4009802f103a1a4c7dd8a2301a2080c4de8452805f1d0453d4013877e0c942f580d90d79000e0018b250022004c0008b81170a2e243f88005005e2e0a03dc2b7194a0bac4a2807a80bf00045c48f0716e9004e000801300062e24008805f259e3ac45c180b901071fc441c8e3b141a16b49a3405f8002000c5c48b250fe200be5068009005d004e0098011001e00e62fc88570b2a) (q (ReplayFast.packedGroup 6 0x2414484850f008a00544eb8a230d124ffc38685b110410386014850f008a0054083868913a10006010800d009e000407080f103a504a680f831f0c1e1db43b587e31e7a1964239956681e31fc450685cf01e209e42a88f4f1c1e06840678dc481e3215c05f85950c1e407c3b680f1077204a43758a9101b21e1c41d883d1c121dd4312901b2ace151c0644129863e04b2078c60f0eda16543f88a0d12360c9484e80cf01e21bac06c8787107620f41d6877504b2189414180e32acd038600085cf0042003402786950f5a03845228b2716362c7471d8d9300761c841e083c316522a2c42b87992bea137c26d9151163e2c0c80f912120362bac32c901681c3000401080e1001904363078a6e81c3001c07040f190ae183c80f857d0eda0c7c3f18f3d0cb24a82070c8570b9e013c3d680830c1e407c3f88d930eda0c7c1dc80f10f320a0497880e1085103c6155814081470e0cae7403b8fe238ec6c98a1307862f2cacc899e80030084006804f0d2a1eb442b803b148a074c5938b1b163a1fc45068a13190e2f2cacc8001163e57d48ea91bf07820f0c4cf8a8a800316548ae85792216295c60c846d02ce0214000858a807700840068643009e00ec0ff816d017e022419280a3031215443fa9031141a28543448c43198e32ec0f2882700521bac54880d91c12068406e937100961dcc22b891f05e5028e0b68089064a07fc42b859522ba15e48858a57019e306423681670036021418c825903ca028c02881a110ba283450980f1198e2f2c06c83451b421baca2e40a38b2a442c051403b801a00843d6803b019b001c041ca49019a2cca01dc857009e16548ae85792216295c0678c1908da006c0b382db007602140418325077e4272041caed10ba28345098c8717963cbc04140858e961e6438f829f252d020e5248b3b27a62cf4344899f010500ee2ca8857010a075c1e781292c3219fc10882930f8e1c7c0e84021801a00ec01041058b3a041201dc04f0dba3494319865b2c720abc0e781191dba00ea082d593021a0412100cb09073e2d7a010c7b50041035e8d881b280732d3c9258afa804300e400680d70041067642b86eb0642094c0144021872a18cc1c881db2a5a0e1406e8693094a008206bc00d0c86129406b8b2716362c746ec8b290d1230d423f820081af013c00684a50072035c0ff816d0312022405f825903ca1a2419287f5141a284c50a8cc71f0a2f2c65d85530aaa1b0c60e822704ba2a4406c82431c120fb40d08843033a459a12ec8570c661bac190825d03ae16741cc867929a207c212ec051034226fc13d4201907220ecacc83ed122d035e25280d703a31fcc0a0ca0d142600245e58b3b160a31a459e40d7801a215c027832102821c843b681d501ae1fca0a0c321009e1bac0068857232a443c1818301173e0144aaa4129810a16e4b0c40398072003206bd12527a6088a02dc857093658e421540298e9602b2006c00d00b6013c01485970c4e49f400582010a1e39743c5878d107a23bc32d405b801a00a493e800b018d0036014804f001a016c93e800b166e08045bc80d70fe62d642a8813d0bb6283464391d523ba189432d8f9902321b9a06bc00d009e00a402d927d00162c3436e87f3142623a406b8d25176640cc235844281af2d2436e865b006a4a140258227048a098427481f514dd03362ed85510fe604a4707405b801a00a493e803d80161ed459b400d8052013c00681d300b603340c4803d01ba0684047880101010336006805b0c4e013c01487f31426253c41c877524fa2a4406c8089086e1b746928ef729da3ff423c8bab00ee390435a84491fda06842cc81d101ea04340a0405b801a00a493e800b0f6a02fa006c0290d761eb400680410fe500363da800d01ae002c02780290dba1aec3d68b33047a1fcc7498a1500821c844d785290cb6046478586e68083175450a89af197632dc313803f1072556c2d3908300b601042f88066801b013c01480d700161fcc17c86dd0cb6550c15781190c7e3b742c6900d001a15d4066420189ce281c82d40d7a4fa00a61008029001609741ca859703b60c5c1bf80d684bb00a4005825d166e1fc45098bcb10220d8212ec02900161fcc5098bcb067e09741d5816c867f0804014800b076a1fcc5068c43196e013c34a87ad0bca3a4c64a833f07661bf403343b3941a321c2f2881f0582310c64a8cc70d2a1eb479883b3077a2e2c5888f9915522be406e89e12b850ef65068c871e62179440f82c1142a26bc8418c43192a0ef42b78f9903990ef65098bcb0d2a137c0d98a8a839b284c5e580dd039a0eee6348ae8867f1fcc5068c870bca207c74982c1142a26bc84185a7188632545098bcb11d2002c58290ad163631a47988a8b09be486c2b3856f0fca037419f89fd0edd0ed65ae8b3303b32c243f88a13179631a47784029840207641ca859703b60c5c01483a11022035e2878021002a1a246dd883b144a275c3878c931caa0b9c47940298b2e076c2f283170722013c375861f0b920c941df80291446289435e81f513ae035c7958c9310e6143c00a86891e06458c838879c87671eb437d8a8b09be1df42b342798312002459941d983b208044e5827910222de48478a59027a2c8c43f883b03521fcc5068a15190e32ec8f0801f1eee105c46581c907423e64aa78035179a) (ReplayFast.packedGroup 6 0x14c040408d8066165c18b839103b600041b5800f05421a04046838506da02d431383fb1926149c05b8f370162030e408850e816f189c0ed85d5070a0e4429886f90b9231d419283bf1c52288c1f583ed038a0484484851d04be080c1a340b5872200041c2836d0aba165c29881db07f6031c3408c93064a00241df89c71c2a3cac2bb844b11e202dc5118a1d1212259448c9103157e19cc5148da101a2030c1a3820326ed02361b590171c4a14840468641037a3fda046d0170a0a01860898f990346187a019c00101c2018406286eb0642023405a81d300662c8a05ac08d00020184083408d81c2018404680b5164d044611b95fa816b000406283210dd60dac028827f0fde089c5098bcb1b420df2046c0b500c30384000836b02263e64030808d03a62c8c71c86eb0642014c019c0330fdd02360008f9902260184046811b01c20dac3d682a900a6044409e8a5902462d62088c7ad022205b40c480d59cba1e1406a411198ee043617c87ee80a71d8419086eb022614142c98ff72c72148c24385150fba1db40ae805281c303840868a4503a62c8c0a986271a5a019a086c0e10002003c046810786e22bd457c862701ce3954078c81115f5039e0c78d3081c303845228b2503a650a45918b270fde28345098cc1190e2f2c0ba80e30f6a2c6a071cc87212e3cac65c40e1801e023405ac0010fde28343da818e811b00041b5927080c320c40d182a9163500b62ea8b588043176c708400d808e215c0eb8383254e003404d82c2801b1b74ab5801b0daa53b42a3824509121f649e6876d01ce530a000c04f00021b746928021001a00b403081cf0c7602d40468395070a076c1c88a4f01c2187a046c00d00420004027802d0d2a1eb40468a4503a62c7458f85db0aa21fcc7078d93141a282c0bc8c43190e28842b39201103623ac160885913f61a44545408d809e018431d81cf0dba349404680e18f623564066c1191dba045a046c04f00c21b74046876d0c76073c1fc81191ab23b740ab81be811b013c03087ad0dba00b406681890aa202fc19280b50342317c06e8c43198e15ac0468876816b1b7469296390169018601688570dba349400d94951ac20bdc44c86f7201900b632d859510ae1b740e7863b0cf2163480f810d037250ba000c02d072200040108061072a3e641c2808581ba020e408805583b646ec4bd8bd70aa20c5c298850f008a00543448dd512c61c341e283c7064e0152030c04f001a00840008857005a0c5c1c8853103b616541d788110a1e011400a868900c2173c307901f02521db418f8e9b0cba02144e380830d8102161568689190e331c4468821291a1c341e38283095612bc16c82b7003a07d43568e0b068901862ca83af010a215c8ae8a570af2006c3d8846d063204e40308a5b02c5028e08c83fd06c500b60008021005a074c52283a1001a2c743f88a0d190e03841fa8085016a028a070c1d3001a2c743f88a0d190e29141d080e101c6028e58f8aeb0aa246fc8ea95f52c5623aa016c00100420034321804f0d2a00b40cb81f307ea021405a80f1034207fc04480d90312217406e8551141a28547a79371198e32ec2ee844d21de028c8b340f1809e07cc1d087ad0fe6283450a8cbb263603240ec8b5c8193310c0a591ba816b18ec0e788570b3a04448f98679037e15240c38348810b18ec0e788570b2a02d433c963d2ae900b60008021001a190c0278695005a07fc0b68089010a06242a887f5141a284c50a8c43198e2f2c65d88271f3201440d080dd26e2113406480d922ce012c87782f30332028e0e480a3003a2322064c6eb064200a40f28da1044e5552042c16d10ae190c19b83af010a204480f81e5063e03240d08e9b10ba19745098bcb1876020e23c9566805b0004010800d01c2038c3f98a0d188600b457c913b16b900b601688110fe6283462183a1010607348dd40e390ae16740eb85c5063209a49f483b925ae35f2016c7ad1396176c2a887f31c1e2834016814a81c3003442b804f0b2a0ebc042860f203e1db418f80c91d36197433692f102b606da064c85703ae573c1348429003659740cf40858b2a0ebc42b8a57221615ec00d87b108e60c6409c80611efd020e1d089cb04010006041861f07220004010800d039e215c31d808501c616748f98111191a19e42a4832102860d22041c0010042003402786950f5a020c52281d3164e2c6c0428b1f0bb62c74afa8e3b0076364c1e083c3151502162ca852c8107000400681970042190c027869501060c94042800703fe05b40c4855101121fd48188a0d0d1a310c41380a319520682051c7f5142a32ec5068cc701ba4dc443b834308ae0af413183f3118e23740e49167040d02163218007066e14b2041c7ad017e020c05f81cf10ae026c02787f10c7616545068679190e173c307901f103e1db418f83b90146351406485908003000430f804f001a00841c881db077e0c9418b8085072a176c0718c8d0dd60382071c39503b6293c1c24085801a215c027802107220fec0ed8009138e0efc1928317010a173c09486eb0b3e038c2878045002a1a243c493c518762744410847d1086288c1f689650ab2199a071c60f0eda407c2ca88570f32406c2a3865900360a5c071858a810b16540ed83bf064a0c5c8ae85792216295c067846d08e6059c1a180851216))))) (q (q (q (ReplayFast.packedGroup 6 0xdc43f8830d1072000c5098bcb02da2044030800c8007001c0018001046100361d08a1317960e4c0b6400380060004003817f02da074c00e81a106e21fc450a8cbb14262f2c742800d061a20e441d81a910760fa41d0838102aa05941b18d5f09f606240818227125e0bcc3638dbf092a0222001c00703a600740d08371000205fc0b687f1141a331c05f8da3142a32ec5098bcb129e3a140018695001a0c3441c9599107606a4312824b0c860224052851d0116231447e88e31f1602c465191fa814b07fc6668e5f0a164f1424c937909be1d2200ecf990002001c00e823080c3142c16f401d870e0032003c01d001a001c59382a906e20e1c57c401d803a01840028b291022007458d801d00c2291405286570fdd029600e8061000a0df200ec007003a001c1b8836f014a0032058d37906221ef2052cc770f5500761b88061000a3e640784007803a2c9c0308007000a2044594408597162ee41ad8832803b001c1d08061001a00047cc801d15f21ed40108b5d02ca20443f88b1126a62e2c509883906b63a14281862f0f6e4d54023c309125d00862a88020803b001c7cc800d00060e8434a80610c861fc45068c871d6e00740528f2f042a1fc45098bcb11d23a145068cc70ef630dc66f88390c5e24bc11782eb0d861f9c3458c1304be24ac042804715d102963da800680f73adc8c891e104c5015e0d4892d133a14941f7401d8fe228346438eb7142a32ec7cc83f124ca059421789cb2322478498d82b7003a015c3da4007800e0184593800516521fc45228b1b0cae1292003c061001a001c3f88a0d1426321c66380091d0a23a45e58eb7182a2cec582807b1e5e0854131892d0c8602163bd8c37107218bc1f78dbf045a03bc21f84950d8d01ee3f884a50281001e03d8061001a001c3f88215141a321c79787f1141a331c60a8c871d6e098c47f8a1317963a14004824b00061a543bd8c37062220e41f487bd0f56499441f842f045e011a03dc07b000f001c59d407b80c2000400284a503c101860008b8d165601ec15487f114262f2c58a8061074220446348b9280f70004595808506e22bf403d87ee810b00045348b2b0fe628340048b3f010a272c06487b4810b000459587f3141a002459f8165001901ee50680091f322cfa023c3f3056e237403d400d808e0004006813d061a1f54118404784960034023407b840e540c301400d800200345228b23164e2cac0028a771652204458d400d810a0294000800d02ee2ddc00280ba801b0214052800d0016000403d8f7307121d6203dc0c50fe21dec61b8a0d1426285441c8c871d0a2f2c65d862b0c523adc7988133263601ec49740a5801a0314005800116f61fc417c808d800205c2042c001001a02141b88afd28f62be457a8a3d0ef6023453b86f8811b2bd472e8080810b02140468b770fe200145068b790012204459b408d810a000c006808d0eb2001c17c808116750236001824b0fe21dec61b8a0d1426397441c80091d0a02044588b30810b000c006800116f62bf442e800705f22cfc040c3f102aa499431e84c1090e3edc03c40699f3208c2030cb3f0a222c52006cf99000200349c990ad221a30da02bc5db211a03ea029d08b09650036029800d16462c9c0008b2b148a3e6453b8b1a801b014c7cc800c80a7092c023c08902da00040bf813d0fde0bec18283410a3e284a006c00d0002044c4188047158a014c5bb8b79000a2dea029c0010fde397450685050012405c15d40478fde283400484a500670be459b400d80021fbc506800d00123e6419e400d800209cc18680fd095a05fa000c0530066000402382c5001a01569df819107210036000803300a6011c42b836b001a075c00792a70b461ae45488149021e03d4ab5801b00ee151c18f901b0cfe3bbcae7405380a60004019927d058a0e441b68385048201a2029c001006649f41548b2303a60b141b9800b16361fbc01f87b4806700cc02b839100020dac42b80df070a0db42cf832104a6014c375819d058e04440308051072a51a479680dd2cba006c03b80550a8e07c4a0c4053862e0a84000836b01be0e441c2836d0b3e003c0ed81fb00020dac06f800f02ca1be400489c700a2014a02bc03300020dac42b80df018a0c8402b81d3164e0204375819d058e376402894691e5a443c03b87ef0e420754111408183a62914000836b01be031400780a5164a059437c87ef141a284c6438bcb03d201ae1e1806a80af00041b5803310ae037c062832104a61eb41b881a1147a015c37582c70222018427e805128d23cb4b2e801b00ee048c2a385ff2831018637582b50e35015e000803306d6037c062800f02ca039a029c8570642094c3cc80c108f214ac6778227031609dc5e28a01144a437c38f4033800200cc1c88317011a014c1c2836d0b3e015c03082e1010a272a030c0330b2e0c5c046805300ae189c0ed85d5072200041c2836d0b3e1724511883912fe00547f3835d0729015e000836b07220e141b6859f06421bac2cb81db0f6a1be403083950bca015c0fa948080c3076c7958c93077e0c941c2855d06ba143c02280510d12458c40e8e7d07d20fac51181f524ca15c44848965068e10bc06888ce80a70234019831707220004029811b0b2e3e6430f808118ea092c1f583ed06ee324c28e891080a70dac7cc80610c3e) (ReplayFast.packedGroup 6 0x2402189f107f620e4458883a800f000c03f859f00260e84034804f0016001c00084b503b6015c01a839510220c74287883923aa20ec316862f144a3a140238130806b000400183fb03b600d4408831d0a1e08943d88595075e0e840008003096a076c296801b05b6091c1b480830b9e396c41d8ddb0a5e30ca041c59522ba442c0b1829d26d9015e001800100ae004a03fc013136e002a009c04f0026002a034c00b009e1ed4009c001000657542e0400b800601a400084b5062e1dec1c880130016167c3da83fb07420e540ed8f9910720e14316862f01ba012c8dd898111d220ec21f892e8017004c0018069072a0e4403f800b070901fe1c380068027000c03483950002001c1c881db0b82187c1c3838501ba004c34985db00f7129418e40698002000c25a81db000e095418b806100d2167c03d8811063a143c12887b5070a0e843bd83fb06ea012c03f85cf1c96376c41d8a230c5e24bc473843e80ff0fc42ca83af000215e40b1846d140e1acc165822a80f7001c7cc806080d3001c0b280618b2a000c0008255096a0c5c3bd85c1107220ec1c383810c4a0fa42c59203090e11ac5d7857c80af204455640078002000c00385c10b2e204423b87b4800f01fcaea800680a70e54005c0dd01061ed2003c0010006002c2e083170002000c25a8597000e076a008cf990b81002e001831700fe165c1c881db00160e542f28011070a0374009861f01023f9c2a8813712f5004e19289068023000c2cb81db00160e542f2824b000212d418b877b072214c408d80a703260fec29c8ce11cb618ac39d873d150e098c32a88ff135a3a14058400b8006000425a83170b2e338c0018317000212d41fd85970a72092c3bd83910a62076c00583850022187c009800913e21bcc9bc8133228a266a008c07f0102002e0018001096a0c5c3bd811b0b5220e2003c3fb059e030a001c00703a6000c1b580530551000e0018001000e018406c87f1142a32ec0e98abb04620044005803d07e20684044804b00ae06248b382f30382040c76e8369048e55a4b2e848b019a344a02bc00102fe165411288110f6a14b40f2850300360c3c41c8f4705b6069c497403787da00da003c0010016000c003836b00a60aa40628f99007a0ca458d40538006002caea8387047e003c2ca82250a5a58e400d92031b2a0c54245916b0b16464c5618665084900d62ce81d7044a0f3c1d78a910f621464038829501320edc30c8023019603aa003c0030022002caea8035007a001c5228b030fe228345098c871d0a014c32b821516362044522800121a244e416a8d230bc224f2029c7f1142a32ec509894f11d23a145068c87148a2bac00886950c86023458e8b1f009600840d390ed0c62245c4ce878327ca08a446c8d2304110086aad8839107a1e048a982e3125d001e001800b002200f401a95d50c86015c00380530042294458487f1141a285410a8b45190e32ec0258eb71e5e0adc20b88a711963e2c3b9812b01a20424317816a80a7575451e8ae915e21fc428885030aa2176c50682151b2638ec6218975078e0f143928063082e257c45e91bb1cee39ec19c8052800f015c001800b002200f401a95d50b2a089429687f10036283450a82db190e002465d8eb71e5e01a403d931b000e18bc3f88a151976001c41e8ddb22a6012c09f407b800229345988007102218bca50883880d328f45768007102218bca9040578006002c008803d006a575400086430fe228345098a15190e331c44680091d0a32ec75b8069011a4c6c05280b501ba30e403d88c701762c1405b881100ae3d1c58940bb81ba2a9c8b340b7918e1fc450a8cbb1f1620e441e8127034a13aa05ac00100060044aea800b0fe2285465d803d011a4c6c5068c87006a190c85a881116be525c3928e4b1e3e31647c840a59d6e190c5988b07168a037461c9191102243bc12f8b4f294221ac3928ddb01de4dc472f81b0811b18cc00085f904e24572034c03d0f6a2bb201ed5d5191900d600180112baa00040058b2b27262c547cc83f115fa1ed40108b610b2a08945a8852d0fe2006c5098247129e0da49c582710b1643f42be400b8002002c0bf813d03a600d40d0885d225a285465d8a13129e3a14001837100221aecaea80d901120bec0258dbf2136251c278862b02d500d60058003000231ec034401d9e0e02da005c0a50016007415493eb01890076052800b000200745228b2316562c6c58187f1141a284c50a8c871d0a26bc8968f9915d62c7429c804b10463ec432388810c56003200ec7f3142a32ec05a931b00020294509894f1d0a2834643800300221a54005808d1d6e007401a8b49166e2c34025803d1e5e0854010806304c6204449f8b7911aa3ccc7a381311bb60c2441f403d814a00f200ec0b5011a285465d931b014a26bc5098e85141a321c00582f90f6a44b475b8aed160a2cc429c8fb1003a18ac440408d8006029400086bb16f6010404640b5814a002c05a87f4816f47545ac40b594263a145068c87023600047cc803527262c145248b310a721bd47d8862b00390296000800300c20dac4db8c7b0a6e557c37c82cd04761fbc5068cc1190e0024106958325fe4d8c59585e9225a166c7a3406180065754008401d9d6e3cc4006d12d0aee42a413140078a0608542d74003800e00040e9801d0342)) (q (ReplayFast.packedGroup 6 0x1847d8862b0096191c006406395c20002030c77b23e900c600086cb0061014e00391bf18a646ea026c1f900de085c00b40218002001c1bc80df034203f40b6868103fe190c04482e505220afc2528259066a079490b847d0e5a07744a988d712ce005c102400b8042002c0c480bf00a6000407e816d009a0c348f286f110750136000837901be06843d6816d01fa1a043f88a131796282c8d8894f141a33040ff864301120b941488d8d03ea1c8402680d920ba01bc0fc84db098a14fa026c00106f205b419080f322d60964a0340218002014c321800b00422e0459c8a5d16b61fc45098bcb2b3201345c289f70cae30dc41c83e907da11442b0404d80022e040268b0f0fe2566450a8cbb1426253c5068c87188629741bc86430f5a037c42b84ef15ee018471d91d5103a173c2f685ef0c660f0433d8063169607044b7807f8ee6159400b4061970207b48df8cdf0aa200dc2ed83c30782159c26f946c809b1fc4acc8a1317962974321804d170a195c61b8ce107d20fb42288d5e809b000470987f1141a321c52e837910ae0c84129806d003638ec8ea881d09f617b42cd84a525ed0086005805300c22cec5ae8a610fe228345098a15190e3a1465d874300fe2c440408b8d1752195c8a291910bde04941318af9169a013402581a70041020600087f11426253c5068c431982282c53083790c861eb406f8af9005607b45a68e3b0096116c76f85ef094100ae2a885db237635ec069802a80ff01fc39a8b8d064201b203fc00704961fc45068c87198238ec40e85ed0bde577c247406d800213bc42b837904a61c8405c87990fbd01863f88a0d19823184029864300164684030806d00021a041bc833d1666037c70f81f517e22cc2030c7f1141a46846608c6100a6190c005806100db08840f687f1141a33043408c8702ea282c71d881d15ce0f0c55a845504be56940a7406180021a045098bcb236228346608379067a2ccc0d9885709de0c8459e82530f3249bc59840538016014c05f816d01fa04f40c488d300c2129412c406782da03f40c48e1300da092c07e816d0d0211e43628abf011207741484053800e1fc45068cc118c2321c65b800b00a62dd495f806707622ac2029c7f1141a33046308a131796321c005805300fe099c5bb8b5d0f5a3a4c840843303d901fe643874300c2038c11084a5211d01e6b1c86ec80db000444e850500f1014e00387f1142a26bc5098bcb141a321c621833d16762ccc59b823d16721eb470a8dbb1926364c75280ed0b4e1472005c00b00a603f42ca87f100d2284c5e5816d061a0284678406990ae00042ca958f0a5a01a4b1c83f70c72295c9858d1d0c16083c9724069800213bc1bc85952b1e15849fe807505da347414c965c80a7000400580530b2a14b403487f1141a3304630958f06f201fc32b808117022e34909806d1715020600087f1006e28346608c610cae013c50988e90b2a0884acc8cdf161e2e1457b851d10ae13bc47e808107d258e441d86390eea4b3c2c2867c810300042b082271ff2012c5a5407f8002284c5e585952b1e0cf459d8b0518d22cf4036cbe100d901a600580690fe228344468cc100021654422808100f704540bf40698016165403d80690fe228346608c6100fd0206000837b0b2a14b470980972cba006c30581610b16150c24386770a9901fe32b800100fe08844228b8480ff00044228b8c80f70004422833c80d3002c029c5950bf215ec2bc86330a5a1ddc93685cd094a3ab425c81ee8017002c0b680bf01fa04f434087f114262f2c70a8053009e068400080d902da03f43f88a131796385409e8f2b0d0246c404589030ae225144748a0d12ea33040ff806104b21dec252862718ea0fa42b082271ff23b340258beb05e2120457386a3201e10e415f83a902dd01868f2883b00bf089c1f486ec80a702fc3f88f2b14262f2c506888d049603940008047894a040463a400b80161fc45068cc118c2284c5e58cb7008e00cc0298057800e2dd402ac5d50395014e32b822100822dda023c011008d013e00089392b1100460008cc118c2321c1bc84a501723ac45588011103a2e045ba8b8307860f048d885e906cd011e59d8043960a00d66348bf8801700043f88a0d198231845098bcb190e0dec007803300160ee41a9854d006a02e4758801100bd00d6000809708ce185cb1c9650801f003c009c00119823184643837b012e133425280b91d62004440e8b8117060f0c1e091b106cd00460008c871982484c5c58b7902ea038a007c00106f62ce49098bf880171fc46c98a0d142617542f08bcb16ee29640f48b74800f0cbc000400396f21c945bd40018002002c0038003001e00f4aea8012801f001c000800b06d6003c004c225073900060018007002201542cf838500160e44000816500a500060018317000212d43bd801107f60e1400586430722076c30f806100120efc1ca89f101ba20ec8a283ed141e12d43bd883903b6245c03d831a802300040058003070e0042005c003006a002c00080072baa167c0088054806b000c0ed8001096a0a8439a800b0b2e001c1c883fb0a7200d402a859f136e14dc30f8aad077e3bb201ac00b0002000c63d8010802701542cf400b80060c5c00082550006165c0ed8001096a1dec1c888b30016001c0018f9900aa02042cf400b8c3e) (q (ReplayFast.packedGroup 6 0xde41b28c730b260fe468940398002497c1f48c0d01a900ce00d801d0fe2283466080b91c76173c04c83b9000a030c000927f012a47f48cd8097041606d200ec01b01961fc45068c871982002c05c9583000a034405987ad003a00e42ea8033008500e6002801b01a21fc45068c871982002c05985cf00720376000863310ae0de4277867b039e55ac06a839727fa12e47ad40d5a4d2228a00ec0b3152202e406a8e09003903562e78039020a18cc135403981721fc45068c87103a0f041e18cc12b064afc998826f0d0636340a893dd0c2a3cac01c825e81a3032c00d80b90fea28346608a1f0772030e00092d50185032e93e8004818700041bc91fd233607d40678091233e2d2c58791c115ed02465a78afb23822c4a005c0b92b062ac440e817d167a2ce434193dd001500ae52880c28037001400d802b053601060008379110a550c639839701fe1e7c819402b8a6e001200dc00100361d3c9188be1012200143d684a506f200ac42b81d527fa372c1fc87cd15a1006e000800501a202443ca87ad094a0de4015885709de037c80d87df049e006c1a890b9080231ca00dce47043e1c7c0c092ed003500ce0038a0d190e176c2f085df168a2ccc5ad80cb161100ae00286bb0fe200745068a0b196e00cc6218c87005a207c16080410aa21184091802b00ad01060208b58805b176c01640d18f2a1b941908d251d5655cca5b4091800202443a78be12462033607c919a81233614252800501220004352855d000a1eb435d837900d21fc450a8cb7006632ec98d8057019a207c40d83b9078600bc1a988c7019e285465d80411f162c3457a8773169103360038a1519764c6c2ea85e10bbe2c3457a8b4901971d0c00c40918dca0c840488d2517be55cc2a540c381862cca064c7791bb63d1c1d1868e818f2ac497f82d1257e09948008923234d031665b8055166e195c5bd40c38cae2d82060d449000100763f98c89003901261ba804881331fc464492fe8103000407b8d69261d010e0918af08017001c59c817512790016000800b000a05b40218081061a05fc04c8c371cba0fa409e8379016215846398227217207d410c83568177397409e4081800a05b402187ad00160204014818901aa04f2040c081008700140b6800b017605fc0218c3707d200ec0f180aa8177002c00280bf001a021412b8a13179605b4252825903ca20ec02f8da0816f00041bc812500ca18cc10c942b1c260c4c97290b9264a55a42fd852b0b9902d604d8635240a1732057c0012b221adc10c8374814f000442b837909de3d843b68ad908da182c911857f09f2024c25b86b72c720d342138425039e02ba050c00108da11ac3568030813f00042fc81d507b603e40ca857f20da027a039c00110ae0de403981d50bfe4ff424d96388073166c2d940058016001404c80390142029c1a780b10fe2285465d8a0d190e1a5437d931b0cae2d445b095f5212a46fc8ea83c1151502c61c38c8c814f078c05383e9015700041bc807115b201d42b0900518e6046485c959b04325672053c83b18ea3e1a050c03901321fc400580a100530004365837909de037c03281471c3e307c08c834f0e9600a43cc86ad25e2185c05740a1942a32ec5068c87188632dc00080a1112202968df83b92bf2466a050c00106f2007439086cb0142019460f80a526360f6c02a919b2bf22d62052c001263601548c18b592a26466a050c00106f2558cb1389390f2e10441a840398132002c01c80a1007700043198379024a019401d807307b617fc8cd902b264a56f41ba85cd094a0ccc2608eac80770004092837900ca18cc56c85fb094a4d541f48363007603fa050c0390132002c042c0010d9618cc1bc812509de051c70f8065183e086c0f8941915b200ee60d84bd0b9900e604c87f1142a32ec5098bcb1d0a283464380050072000401d931b094a0e6c9aa935327320fa41f683eb0c4a15842c5822708f240e436386ef010901c6000837900e20f6ca08902b064500ee000956307d212949aa40398132001400580010d960de401c8b4d16ee2d7458885e51b260ee48cd8351019e07d449c91c115f100e600083790d961fc45098bcb007201cc3af802500ca307c23484bd23061294223919b08f20ee461d80aa804b000403982ff2c4e24e42538f0b0a0a12e435b8025240a354c2e6403980021fc4acc8379142a32ec5098bcb141a2234643923115b2466c0b49091019e051c98d8103094a00e401d87851caa458c164899f0d1e0e8c40e403980722c4a04cc0990085018603080008133002c040808d80020de47b0808306ea58841a7408380a60d3a040c06f00150156003805480df000436583791ec22b643b6807508da488c60f876b069e12fc30b8c652c721582021c00b001a010c031c37500020de47b0944115b2307c8c58601221612f42c38fb680a73204000404380020e3410c835525ca320430093390d9d003600086cb00c60de47b0876d0e29001652487f1141a310c643800d166600142ed91bf23aa1544160805309be39da002c00b1676010c59f800517f1010e00087f114262f2c59d86cb00850036000800b001a2cdc030c5952b1e494403a8ad88063024c991400d800e1fc465b8a4900aa2cec598800d22c62fe2006c06315da1fc45098e85141a321c5248b3b00622cfc29c8ce11162) (ReplayFast.packedGroup 6 0x44cb1389390a0a089c27d85930fde11e45068a13190e2f2c252800b25ca1d7c012400f8002001436587ef141a284c65b8cc1190e2f2c630800f00ae01ac02a81e916ed006e0008599012e46f427991b4801f00043658003000a1fbc5098bcb141a321c709801706420dac282800f00320e6c2c5858d090e480c07f835f041645aa00cc0011c26141400b84fb1c0e044c113859308f21294005ceb100161d6a00bc00128c61c42005c0b9212e2ac440e85e5200217a41e08f2b14a2006a002c001166e2cec00286cb160a1fbc50982f9179600d2002cb370fde283417c8cc1190e129400540038032000c0028017004f000417a802724d20fa441d8c750eea0c1c09e40178032000c00b817f000a000417a84a503ca35fc013c00106f231cc2b095630206089c1858db506ad0066001801702fe1fc400c817b000a007e020853705350066001801702be05fa00bc0050072000c07e80bf000a007c0c480890fea28346218019067603f404482e50aa2286c3fa8a0d18860ba46fd95f51426253c66080b105ca022407e87ad03fe068402880d3004e036400b896712d223e430e8263057e2fc200cc1890fea283417280190002215c621837901ba15a42e785fb02e615bc9188daa803306243fa8a13129e0b940448019022604640d080510736009c06c8fed08f206ec31e858a803f000c07e80bf000a02243f88a0d198200c401e801f0096190c2fc84a503ca2a8c22483370af1012e000800701fa1fc465a883b142623a4506888d19821eb435d813d1e5612940f282dd1a6a23b43c686a10892116422788d7011613c48da88e312be06842588287051624dc1028235150100f663a8069027900c600083e9239a0de42b08c73048a040c0408a11019e0c2a00fc069000602fc07e80890fe204f47958a15197607fc00284a503ca1cb4397861524fa036400d800106f204f405f87c900320684081804b038a04aa00dc25f10b616ca00cc1a30a0a010a001c0cb00321fcc5068c87003e1c8440d80c3003e000439080030032032c002801b06f22b349ca87f103e22834643881d0772466c01e8351264a019435584a5050a0a3c8c185cd26da2864639401f8002032c00d80051dc21fc450a8cbb14263a145068c87000600641bc802b094a00c440e881b077205f42e7919b06a2033c0fa801f078200f498d809100fa05f4506888d019101f65a88b1523822bf201ec00106f20d44109821b124a02cc91a807d0d5a12e4a4f401f800e2cfc5998b3d003e1de48fa92d28063000400d80cb0032000c3f8802b142a32ec509894f141a321c321800501aa4c6403f8a6916a22e4c5b08b1500621ccc84a881f082e0ee4465803d23363e2c9cb80cf0ee501fe06a87f1142a32ec5068c870c861c9439e8b4f14ca2c4c5af9095082e232c7c586330162010c8aa8afa806303543218a6916a22e4c5b08b150e66425413188c712d23e2c01e807f272d00ae0008a0d190e310c052802a8007032c00c87f314263a145068c870036078c0018721103608f49988265006209bc0388dc880631de46ed8f4710a6374472f83ed14b20b8a001c0010196006c00280190fe6027c0f18a131d0a28346438071094a2b6426680031c762074800823d266209943bc8ddb1e8e374472f8a590b35000e00081e300e22b6403a84a506f23b84018800300ca4c241dc919b0646460cacd81af26da31ca04fca0d188600ac60180c4806300041bc8925013a3c2c0f1807115b201d477084a500064c241dc919b06a20c8c109812f027649742c740198032006c04f800106f23d846e4834e8033027c1a780010032006c018800501963fa43fa8a0d190e02f471d881d0b9e0ee406640198002001c00d8031014200140658fe90fea285465d931b013e190c2ae80e101aa4c6432b8b5117262c5457e8733043a0062070c001014202f423680e1203e3c14a3a40e1800211b491880cda3360004236923108d603e42ba809300ee084c8fc83510842107c82340bd8002488c35886b720c6407c2bf857901262b5c1a5834d097e02f2050c001071e168c519409f8002006c0508acd0002032c00d80051fd202843908e3b0fe22834643881d077200c404f8dc90bf24e7c50a8cbb2636284c47486430aba033435a833303ea133455a83c105722cc45828f5f15d9028600080310bf2006c00280cb1fd2027cac880a1000215fc2bd86ad17d90286050922308da4b1a050c0010bf2024c0508ec922162b5c1a5834d097a02f633880bc81ab1cec3988b92806300c406587f101aa046c062803f14b1035650a8cbb01964c6c06240cd8d5647f2018c001019a032c00d80050fe203845068c87103a0ee4071800101a213d423586af0061033600080cb003600143f880e11c762834643881d0772173c06680d501c7084c8fe40d5814203542bf40e180021c8406680e10426488c23692c72645038605080d081ab00040498ad7097a2eca068c00103c60de40388ad90c0215fc26b8092819b00040f180712b21032e002801b00731b74019c00106f23494aa18396803b000421b92310dba030406680768037006c05c801d1c761fc401980390187176c0154039803a006c01987f1141a321c4468039018d02ce0008379124a3c2c28d86350b9a49b41a94039800200143198379016200e404cc29b110a025692680438002)))) (q (q (ReplayFast.packedGroup 6 0x1e003893c812b484c00040919a7e0002046d30f0001022e56d800081134b940004087a4620002032c0650001020600388ea80ff42e4000407d87ae000203dd165000101cea20800080d73d8400040679c62000202ecc730001016e1bc800080af03e4000404986a2000201fc3cd000100b61ec80008057086c00040218426000200cc2190001004e1bd8000801f284c5e5800307422c1c5a68c69169d00167cc80038002004c00180210092006401f800f06d601940168005073a123431c85930fde42e407f802b043613040f885cd264a306c0c2919a80972c241b98af080931fbc00c800300260084007803f005a0014015803a807f000c00280210032003c1b581e3007e0e74055848d07d220f41cd9612807f0004001836b000a004c0078019004201940f1800100e22b640558c1f112a58e2010c00306d600fc00c8013000a01240004019801e004c002800306d60064010804b00a300041ce8639013100860588019800a004c0078003003200b43f78a0d013e321c44684a5018d0066002800f0fde284c5e58a0d190e004c14d800306d63fdc1f4883d107618943ba801924d21b4a00cc001000a000c1b58ff707d220ec133886d13ed003e000800306d63d840108ad900ea047c0108003002600640028001004a0dac7b08ad908da00b43f7800f094a018c068839d048a027412d40218026000c00c800506d6012c0048020809700b4a3d83730319011e04e879f05450066000801300060dac54880f70b320512009c013008e0002009c0010032012c81583d924620f6ca15821900260014001836b099202dc709931d2742460c85c965d002e1afc90181352ad2101420184790a4619ec3f781eb142600ac5e582df02d90066000804b205648c41ed83b90026190c002846d003202bc3909061066d012e002833d009609d43f78a1317962834660824b1c26005c27d805102da03f4044830d06820a441829599242e06a4622405184ea13ec3f78a0d1982318464382ef00a21294438935525fe17b42cd40518bb6154432b8a471709012e0008005002602c404b860b05a6014413e81c2802700040098047a4be49fc1f4883b0eea49a494a401988da0bb405740138002004c81592312856086400c800503c6000c1b58e13002e026c9368047073602ac85c83e918d5011e00b8005011a180425c85050b99004e00c8005067a000402882d304fa09cc3f78cb7141a3304630804714262f2c70980170a0a004c1cd80312681004e4468cc1002601ea023c62700aa0d0200cc001000a000c1b596271fee044c3b083e900361fbc41e8a0d142618946438bcb0b2620ec243830d01d2027ca158019067900ce3cd85450fb90016002800306d600cc020c00101be01a493e839d01361e6c24686390cb6378c04a4033800a000c1b5927d007e00b4002927d000600cc1b5803f004a0e6c3f7800f00820fa493496131079010600083970ac231cc018824501fd00fe0008ff71e16381c08983e9107a189492c4033a4fa00cc35286dd00430094010802d81b20dcc0d0402180021fbc506802d06d6003c90984a527b22c4a002c00306d6001401f81a106e6036402080010d9605b4044806903120b94190885704a613bc32180fd0d02068405f81ff0f5a384cb2e801709f600842a8804703ca09641c5872f0e5a012c6788da108fa089c8b581f5052208cc4dc85dd10a9012e2a88681138e2734621897712a20ba4196832b01b602a2023c8570f321f7c3908be12b5a35d2010c00100d2062436580fd017e1eb401a84a512f626040f28bf3178a253c0108aa280830004002808902da000c01f81a106e6036436580fd017e04f43f78c93141a284c6608c4317963cac020833b00cd01060008005000600fc0d0837301b205b409e87ef14262f2c506888d0d9603f43408e15017e3cac02380e4807f02c4000800502da04f412b8a131c0e558c5e5822707d2368463a84a503c900b6587837315ed004600084ef10ae075c95380110cf617ec0f89231063e07f2008c6350c6d00160008011000a215c00184ef00d200fc014826d0fde00b4390805d00da1f6418c8797002d00fe0008069010a07b4136863300e613bc42b800306d61fbc5068c87103620742e783b90cf600fc18c831f081a005c03b8561097202d4124403f8fc247dc212403d90ae16542fc808714ae30642bc40358002384c00b965d016201a403980350b9e17ec3858e6e806b0004039832100b600d425c85cd264a306c8cd840318e500d600092311e3a01da008c001000a01a419086cb00da00443f7802d941a284c6608c871796318440d91d50bc22ccc5ad81e916b9004600080690d960c8403688570fde28346608c87103a0ee42528c211d620fa441d8d29259e3634a19400f996e00fc02a83731481002e35f916a800b00043d68003001e0014005806f005a004401287ef141a32dc643881f0772466c067841b14a20152008c00100060dac49c8562801700043f78a0d19823184005811b009e558c51083e91e91002e3f78a0d1982318465b805500490016000800f000a000c1b5800b004a004400684a500ca307c1cd87ef141a284c6438bcb006258e400b85610632089c0d683b9103e40042f28da116b900c631e8ef280231fbc5068a1317960042012cb0d06e62bd2005c001001e001402782ff1c0e) (ReplayFast.packedGroup 6 0x4007800b072a00342ed881b144625fc001800100160e5400685db05ae2812007c001000600140058007051a0b5c1fd95710b3e0a8439f87410e56016c1ca800d0bb6154435d87ad013e0e74408859709f6187c6fd862712f62604621897f029a221c49a894f135200bc42d895513ca21042dd864f118e522425981c708723fb2006c00700b6010400080030542002c1ca859705ae102c252850e8017001c00e800b000e49f405c87b48017002c003805b00d60e7404d879b091a378c046926d012600341a78be10c2e130c233871f1c8e0222006c63d006213042b985cc801749f4003c0010016003c00a8e5d0b2e001c0598011001a004e01f805b00fa031402540118002001c005800f002a39740308596801f2044006c00100160034003800f002a39740148596801f001c005800d005200140018001000e1d2c059800b001a0e542ed85510b2e01544bf91bb0ace033c22480bf1ea20364000861f00b602d460f8087097e185c6328078801b002c037800680171ed4000800b000e0c5c30f84a50a1e011400a800d010a165a006c001000a000c34483950bca36ec41d8a2513ae1c3c649828b074e217c43e8d5a80170034003c0030002001c00783950aa2176c18b82a10016004400c801b008a004a00dc26d00b601f40518be1015900660018001062e20440228165072a176c2a88013800217f2008c0010022001c007861f001600040018005062e0a842cf83950aa2176c32186810f5a02c41fd82d7070a004c1198a051aea0cb44c0873f129e0132008c001000e003c0058317000600041ca85510bb60042009c001072a48fc1fd4011800600041908395054201b41e9400f80d2002e00080070b2e189c00788110002001c2cb800b072a0fec0008003000a0a846fd897f00a9002e003800b0002167c2cb83170022013c1c240119cba0004001861f0c4e1754150878f00221d0439f883d000a000c42d859b038a38da008c001000600143c8878f0542189c2ea86811e0e288c50e89bd126a3cac41e8bef0b7a036c2b8400b8002001c2cb86270016003e00083a48017025c3a7807500260c8400d8e13002e1e5c25d871f03ce002a003c7b50002187c0078007062e1eb402d8011094a143c02280150032167c0008003000a0a841c283950c861a041fd82d70c9229cc17e847d137227045f98bd712a23eac5ed905d12a6133a00cc00100b60e54150868107f60b5c74a8034801f00f4003c7b50002187c0008003062e0a8402d84a50a1e005404a89c7242e017c8b14005800214c2001c1db0003000403b80328003001400080330006009c3da40018066001c001855d0001001e00380050066000c05380bb10220962003c00d0065001601980770066000c00280e1000e03740104007800a1574024400187e20002002c0070066001400183a1003201f405380bd004a10dc086800c800f038406e80050fe2285465d931b0046003c04082150fe2284c7428a0d190e000c1d0805d1e3e392c3bc817d000d02060508b6080bb1fc45068c87000a000c1d08b9315f62d7c10a91bf00ba475203bc003007e001402d807d016a01942498cea801f008c007803301ba1b740608003007e001402d83f1016a01949928c0e804700cc007800301c2037403b8021abaa00fc02d83f100fa02d4055805719d6172c010924326da0a9421183b70356008a03bc0030dba10dc060807d00ed001e8fa800680bb023c040400f801e00cc2ae8005000600fc033805b00fa012e05a80650db1003e0078049806603749aa83e9000303740028003007e019c02d807d016a017406580490096015c05e811f24760084063800103c628fa03dc595014a047a02bc075005601ea00cc0190dd60354560876d00ae022a007c003001e1eb43da80a1800a1fc450a8cbb263628346438c4300060e842ed8551237e048c71d8a052c56137c040400f8fe200cc001806701ba012c0028a1519764c6c030800300ce028401f8cb7001a02ac02d80b501c607d406791c1001d02865098bcb000a000c1d08af907762bea047c5510e0100ce05080fd00060e8406e81e5006605fc15387ef141a3304446824d066224cc6ed8f4705ce0ac40ef895c806702bc04f80a1000a0684019818900060e8409e8257142a26bc07083590c4e023c2e891d8815f02840b680dd03ca028407e868100060e8412b8a131796035a019c0e1014200cc0bf80c301fa000c40880af14120792019c0e1019a037401980c281b707e44528962819b038405080dd04b201a405d80a181420384061c003017300fc03e805b01560fc467580a31c8e0edc06d8158814302e44db8002813f016c0204033800600fc00286e50186025c04f8321014200cc06687b110ae332c60740b981c2037475880b900060e843f79061141a3304643888d18c22ac42ef85e101bd012e00280030742012c1008b5c81c7015458640e18f6a000a06fc00702ea0acc5c08b83259e523206ec811000500060da800081b7131c00040d9a446000206ac11d0001034e8158000819b204c00040cb8ac20002064c25b0001031e0d68000818b042c00040c3957a000205fd063000102f656c8000816b466c00040b38d960002057c1f7000102ae8fe800081535884000409381260002052d58f0001028611c8000812f025c000409f87aa000204cd42b0001)) (q (ReplayFast.packedGroup 4 0xe7431e848d0086162c08983fb07360b5c8a1819b1af226e45e28cc10bde2f5c51289f10e1e01443a181310512092c4cd4009801e003400080070016004c001805b05422ab4004859707f614e47fd809513e1004e00780010a1d00460078003000e000418e400f9022004c00a800d00b60044058839d00ca02743cf8639091a010c88c800f0d5a01fa00ac00d00b60022009c00703c6001c000800300160fec2cb801100e212942ea862700260e542a886cd00b226ac1dc897f179202d2009c00d002202f46e4805b08da03641ce800d00ea011a008c00d000e007a007c0ff0c2e005a006c00b0002001c12a805b062e0034007877b1cba165c008834f0026015c03d4011800e0004001831d00ce026406980cf0772020c6ea8394801f001c000805b001a095400783750022001c000800b0006001418b877b07f60e542ed947d06ea01cc2cf86fb183e2044217861f19be20ec01b885f05c6255c5118a25143a12cc4e48e85126a323c7d58d2311f5004602d806b0151003e000800300b6014c04c80d301220e5406783b9089215442ed8cf5237d003600380010006002c12a800d062e0fec252850f059e165c03180130075003600380010016000c18b83fb094a143c167859704aa034c016807b016d002e00380010969001e00380390006) (q (ReplayFast.packedGroup 2 0xc00689b70171000e3da8001801e0d3c0008003001a016c1ce863d091a010c2c5811300ca01fc07f802b073613040f885cd1836060c0c280b48007001c007800d00b601ac05e807508da01ec1ce80d1013a091406440018002187c004800f00020044003800d0006002c009800500b60e5436f82a1155a) (ReplayFast.packedGroup 0 0x1e001c0068003000a008400040058002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472424 : (runProg 6 (evenMask 217) (s2472424,get4 s2472424 0) p2472424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h107 h122 h125 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472424 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3100 u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3837,Z860,Z860⟩,(R u96 Z1615 96),Z2360⟩,⟨⟨(R u7 Z293 7),Z3373,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1003,Z3946,Z1003,Z1003⟩,(R Z1768 u43 43),(R u57 Z2490 57)⟩,⟨⟨Z472,Z3547,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1967 7),Z2704⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4147,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R Z2169 u122 122),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3875,Z895,Z895⟩,(R u96 Z1631 96),Z2380⟩,⟨⟨Z315,Z3417,Z315,Z315⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z539,Z3595,Z539,Z539⟩,⟨(R u96 Z1207 96),Z4054,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u71 Z2002 71),Z2753⟩,⟨⟨(R u7 Z700 7),Z3754,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2261,Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z935 91),Z3905,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1670 65),(R Z2432 u127 127)⟩,⟨⟨(R u1 Z385 1),Z3456,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),(R Z3991 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1889,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z575,Z3642,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4087,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2036,Z2771⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,Z1490,(R Z2301 u61 61),Z2887⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z975 u52 52),Z3927,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1716,Z2467⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4009,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨Z619,Z3675,Z619,Z619⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4119,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2124,Z2792⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1523 96),Z2339,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z870,Z3854,Z870,Z870⟩,(R u96 Z1619 96),Z2365⟩,⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3952,Z1019,Z1019⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3566,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨Z1170,Z4037,Z1170,Z1170⟩,(R u7 Z1974 7),Z2712⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1410 91),Z4151,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u107 Z2214 107),Z2819⟩⟩,⟨⟨⟨Z35,(R u125 Z3188 125),Z35,Z35⟩,⟨Z899,Z3879,Z899,Z899⟩,(R u96 Z1637 96),(R u63 Z2390 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z3973,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1858,Z2579⟩,⟨⟨(R Z551 u44 44),Z3603,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),Z4058,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2011,Z2757⟩,⟨⟨(R u7 Z706 7),Z3759,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R Z2275 u100 100),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3303 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3911,Z947,Z947⟩,Z1693,Z2444⟩,⟨⟨(R u65 Z399 65),Z3471,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z579,Z3652,Z579,Z579⟩,⟨(R Z1295 u58 58),(R Z4105 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2051,Z2778⟩,⟨⟨(R Z763 u32 32),Z3787,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1502 u32 32),(R u125 Z2310 125),Z2895⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3931,Z984,Z984⟩,Z1725,Z2473⟩,⟨⟨Z450,Z3512,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4015,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4133,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨(R u1 Z811 1),Z3823,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,Z2343,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3861,Z878,Z878⟩,(R u96 Z1623 96),Z2369⟩,⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3958,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1800,(R u57 Z2506 57)⟩,⟨⟨(R u107 Z507 107),Z3581,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R Z1189 u32 32),Z4042,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1979,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3742,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1414 96),Z4156,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R u107 Z2221 107) u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3200,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z919 u27 27),Z3897,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1644 1),(R Z2404 u43 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3436,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1874 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z555,Z3611,Z555,Z555⟩,⟨Z1270,(R Z4078 u100 100),Z1270,Z1270⟩,Z2019,Z2761⟩,⟨⟨(R u71 Z721 71),Z3763,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),Z2281,Z2863⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3307,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z956,Z3917,Z956,Z956⟩,Z1698,(R Z2459 u64 64)⟩,⟨⟨Z424,Z3479,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4001,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),Z2639⟩,⟨⟨Z599,Z3658,Z599,Z599⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4109 u100 100),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2783⟩,⟨⟨(R u96 Z777 96),Z3801,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1510 96),Z2330,Z2901⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3935,Z990,Z990⟩,(R Z1742 u100 100),Z2478⟩,⟨⟨Z457,Z3519,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1947 70),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z642 6),Z3697,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1391,Z4137,Z1391,Z1391⟩,Z2154,Z2803⟩,⟨⟨(R u65 Z830 65),Z3827,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 (R u91 Z1561 91) 96),Z2351,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3178,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3866,Z886,Z886⟩,(R u96 Z1627 96),Z2376⟩,⟨⟨(R u71 Z311 71),Z3408,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3965,Z1035,Z1035⟩,(R (R Z1820 u44 44) u52 52),Z2548⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3589,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u96 Z1198 96),Z4046,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u71 Z1994 71),Z2729⟩,⟨⟨(R u7 Z691 7),Z3747,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1418 96),Z4162,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u107 Z2253 107),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3901,Z928,Z928⟩,(R u1 Z1653 1),(R u107 Z2413 107)⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z565,Z3633,Z565,Z565⟩,⟨Z1275,Z4083,Z1275,Z1275⟩,Z2028,Z2766⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2294,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3311 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z965,Z3923,Z965,Z965⟩,Z1705,Z2463⟩,⟨⟨Z433,Z3489,Z433,Z433⟩,⟨Z1105,Z4005,Z1105,Z1105⟩,(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4115,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2083 57),Z2787⟩,⟨⟨Z787,Z3808,Z787,Z787⟩,(R u96 Z1518 96),Z2334,Z2906⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3942,Z999,Z999⟩,Z1746,Z2484⟩,⟨⟨Z466,Z3530,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1952,(R Z2699 u100 100)⟩,⟨⟨(R u6 Z650 6),Z3706,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4142,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R (R Z2164 u105 105) u122 122),(R u63 Z2808 63)⟩,⟨⟨Z849,Z3831,Z849,Z849⟩,(R u96 (R u91 Z1566 91) 96),Z2356,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3101 u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3839,Z863,Z863⟩,(R u96 Z1616 96),Z2361⟩,⟨⟨(R u7 Z294 7),Z3375,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3947,Z1004,Z1004⟩,Z1769,(R u57 Z2493 57)⟩,⟨⟨Z474,Z3550,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1968 7),Z2706⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4148,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u107 Z2201 107),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3876,Z896,Z896⟩,(R u96 Z1634 96),Z2381⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3970,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z548,Z3596,Z548,Z548⟩,⟨Z1212,Z4055,Z1212,Z1212⟩,(R u71 Z2003 71),Z2754⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,Z2262,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3906,Z937,Z937⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨(R u1 Z386 1),Z3458,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,(R Z3992 u100 100),Z1079,Z1079⟩,Z1890,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2039,Z2775⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,Z1491,(R Z2302 u61 61),Z2888⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z976 u52 52),Z3928,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1717,Z2470⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4010,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1926,Z2678⟩,⟨⟨(R Z627 u69 69),Z3677,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4120,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z2126,Z2793⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,Z2340,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3858,Z873,Z873⟩,(R u96 Z1620 96),Z2366⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,(R Z3955 u100 100),Z1022,Z1022⟩,(R u107 Z1786 107),(R u57 Z2502 57)⟩,⟨⟨(R u91 Z503 91),Z3568,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1176,Z4039,Z1176,Z1176⟩,(R u7 Z1976 7),Z2713⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1411 91),Z4153,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3192 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3881,Z902,Z902⟩,(R u96 Z1638 96),(R u63 Z2392 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3432,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3974,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1860,Z2580⟩,⟨⟨(R Z552 u44 44),Z3606,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4059,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2014,Z2758⟩,⟨⟨(R u71 Z714 71),Z3760,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,Z2276,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z161,Z3304,Z161,Z161⟩,⟨Z951,Z3912,Z951,Z951⟩,Z1694,Z2450⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1902 u69 69),Z2626⟩,⟨⟨Z580,Z3653,Z580,Z580⟩,⟨Z1309,(R Z4106 u100 100),Z1309,Z1309⟩,(R Z2059 u100 100),Z2780⟩,⟨⟨(R u96 Z768 96),Z3789,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1505 u32 32),(R u125 Z2316 125),Z2896⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3328,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3932,Z986,Z986⟩,Z1727,Z2474⟩,⟨⟨Z451,Z3514,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4016,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨(R u6 Z635 6),Z3691,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4134,Z1375,Z1375⟩,(R (R Z2141 u44 44) u58 58),Z2800⟩,⟨⟨Z814,Z3824,Z814,Z814⟩,(R u63 Z1549 63),Z2345,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3150 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3862,Z880,Z880⟩,(R u96 Z1624 96),Z2371⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3961,Z1031,Z1031⟩,Z1803,Z2511⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3582,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u96 Z1191 96),Z4043,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u71 Z1988 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3743,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1415,Z4158,Z1415,Z1415⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3204,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z923 u27 27),Z3898,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u1 Z1647 1),(R u107 Z2409 107)⟩,⟨⟨Z368,Z3437,Z368,Z368⟩,⟨(R u6 Z1065 6),Z3980,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1875 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z557,Z3613,Z557,Z557⟩,⟨Z1271,Z4079,Z1271,Z1271⟩,Z2022,Z2762⟩,⟨⟨(R u71 Z723 71),Z3767,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),Z2283,Z2869⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u96 Z3308 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z959,Z3918,Z959,Z959⟩,Z1699,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z425,Z3481,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4002,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1914 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3660,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4110 u100 100),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2784⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,(R u96 Z1511 96),Z2331,Z2902⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3936,Z992,Z992⟩,(R Z1743 u100 100),Z2479⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1949 70),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z644 6),Z3699,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1395,Z4138,Z1395,Z1395⟩,Z2156,Z2804⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3828,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1562 96),Z2352,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3868,Z889,Z889⟩,(R u96 Z1628 96),Z2377⟩,⟨⟨(R u71 Z312 71),Z3412,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3966,Z1037,Z1037⟩,(R Z1821 u44 44),Z2551⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,⟨(R u96 Z1200 96),Z4049,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u71 Z1997 71),(R u125 Z2734 125)⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1419 96),Z4163,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u107 Z2255 107),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z929 91),Z3902,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1655 1),(R u107 Z2415 107)⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1881,Z2594⟩,⟨⟨Z566,Z3635,Z566,Z566⟩,⟨Z1277,Z4084,Z1277,Z1277⟩,Z2033,Z2767⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R Z2297 u61 61),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3317,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3924,Z972,Z972⟩,Z1707,Z2464⟩,⟨⟨Z434,Z3491,Z434,Z434⟩,⟨Z1110,Z4006,Z1110,Z1110⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z610,Z3666,Z610,Z610⟩,⟨(R u91 Z1354 91),Z4116,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R Z2086 u43 43),Z2788⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,(R u96 Z1519 96),Z2335,Z2907⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3943,Z1000,Z1000⟩,Z1747,Z2485⟩,⟨⟨Z468,Z3531,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1958,Z2700⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1403 91),Z4143,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R (R Z2166 u105 105) u122 122),(R u63 Z2811 63)⟩,⟨⟨Z854,Z3832,Z854,Z854⟩,(R u91 Z1571 91),Z2357,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3102 u122 122) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3840,Z866,Z866⟩,(R u96 Z1617 96),Z2362⟩,⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1009,Z3948,Z1009,Z1009⟩,(R Z1772 u43 43),(R u57 Z2496 57)⟩,⟨⟨Z475,Z3563,Z475,Z475⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,(R u7 Z1971 7),Z2707⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4149,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u107 Z2203 107),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 Z3186 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3877,Z897,Z897⟩,(R u96 Z1635 96),Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3971,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1852,(R Z2566 u58 58)⟩,⟨⟨(R Z549 u44 44),Z3598,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1223 57),Z4056,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2004 71),Z2755⟩,⟨⟨(R u7 Z703 7),Z3757,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,Z2265,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3301,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z939 91),Z3907,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1679 65),Z2437⟩,⟨⟨Z391,Z3469,Z391,Z391⟩,⟨(R u70 Z1086 70),Z3993,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,⟨(R Z1293 u58 58),(R Z4102 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2040,Z2776⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,Z1499,Z2304,Z2889⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z977 u52 52),Z3929,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1718,Z2471⟩,⟨⟨Z446,Z3509,Z446,Z446⟩,⟨(R u7 Z1122 7),Z4011,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1935 70),Z2680⟩,⟨⟨(R Z628 u69 69),Z3680,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4121,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z2135,Z2794⟩,⟨⟨(R u1 Z806 1),Z3818,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2341,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3859,Z875,Z875⟩,(R u96 Z1621 96),Z2367⟩,⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),(R Z3956 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u107 Z1789 107),(R u57 Z2503 57)⟩,⟨⟨(R u107 Z504 107),Z3569,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R Z1184 u32 32),Z4040,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1412 96),Z4154,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3193 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3895,Z905,Z905⟩,(R u96 Z1639 96),(R u63 Z2396 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3433,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3975,Z1057,Z1057⟩,Z1866,Z2583⟩,⟨⟨(R Z553 u44 44),Z3608,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4060,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2016,Z2759⟩,⟨⟨(R u71 Z717 71),Z3761,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2278,Z2859⟩⟩,⟨⟨⟨Z162,(R u96 Z3305 96),Z162,Z162⟩,⟨Z952,(R Z3915 u100 100),Z952,Z952⟩,Z1695,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3475,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,Z2627⟩,⟨⟨Z590,Z3654,Z590,Z590⟩,⟨Z1312,(R Z4107 u100 100),Z1312,Z1312⟩,(R Z2060 u100 100),Z2781⟩,⟨⟨Z772,Z3791,Z772,Z772⟩,(R u96 Z1508 96),(R Z2324 u105 105),Z2898⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3331,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z3933,Z987,Z987⟩,Z1736,Z2476⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u6 Z638 6),Z3694,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,Z4135,Z1389,Z1389⟩,(R Z2142 u58 58),Z2801⟩,⟨⟨(R u65 Z821 65),Z3825,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1550 63),Z2346,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u125 Z3155 125) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3863,Z882,Z882⟩,(R u96 Z1625 96),Z2372⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1806,Z2541⟩,⟨⟨(R u107 Z513 107),Z3583,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u96 Z1194 96),Z4044,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u71 Z1991 71),(R Z2726 u61 61)⟩,⟨⟨Z682,Z3745,Z682,Z682⟩,⟨Z1416,Z4159,Z1416,Z1416⟩,(R u107 Z2250 107),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z924 u27 27),Z3899,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1649 1),Z2410⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3981,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1878 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z560,Z3620,Z560,Z560⟩,⟨Z1272,Z4081,Z1272,Z1272⟩,Z2023,Z2764⟩,⟨⟨(R u71 Z726 71),Z3769,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),Z2287,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u96 Z3309 96),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z962,Z3921,Z962,Z962⟩,Z1701,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z428,Z3483,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4003,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1915 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3661,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4111 u100 100),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2785⟩,⟨⟨(R u96 Z781 96),Z3805,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1512,Z2332,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3939,Z995,Z995⟩,Z1744,Z2482⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4024,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1950 70),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z647 6),Z3701,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1398 u27 27) u32 32),Z4140,(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,Z2158,Z2806⟩,⟨⟨Z845,Z3829,Z845,Z845⟩,(R u96 Z1563 96),Z2354,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3873,Z892,Z892⟩,(R u96 Z1629 96),Z2378⟩,⟨⟨(R u71 Z313 71),Z3413,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3967,Z1041,Z1041⟩,(R Z1822 u52 52),Z2560⟩,⟨⟨Z533,Z3593,Z533,Z533⟩,⟨Z1202,(R Z4051 u100 100),Z1202,Z1202⟩,(R u71 Z1999 71),(R u125 Z2735 125)⟩,⟨⟨(R u7 Z695 7),Z3752,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1420 96),Z4165,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u107 Z2256 107),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3903,Z931,Z931⟩,(R u1 Z1656 1),(R u107 Z2419 107)⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1883,Z2607⟩,⟨⟨Z569,Z3639,Z569,Z569⟩,⟨Z1283,Z4085,Z1283,Z1283⟩,Z2034,Z2768⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R Z2299 u61 61),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3318,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u52 52),Z3925,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,Z2465⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4007,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨Z613,Z3668,Z613,Z613⟩,⟨(R u91 Z1356 91),Z4117,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2117,Z2790⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1520 96),Z2336,Z2908⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3944,Z1001,Z1001⟩,Z1749,Z2486⟩,⟨⟨Z469,Z3545,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1962 7),Z2701⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1404 91),Z4144,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R (R Z2167 u105 105) u122 122),Z2812⟩,⟨⟨Z856,Z3833,Z856,Z856⟩,(R u91 Z1572 91),Z2358,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3841,Z868,Z868⟩,(R u96 Z1618 96),Z2363⟩,⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3951,Z1013,Z1013⟩,(R u107 Z1783 107),(R u57 Z2497 57)⟩,⟨⟨(R (R Z498 u27 27) u43 43),Z3564,(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,⟨Z1163,(R Z4036 u100 100),Z1163,Z1163⟩,(R u7 Z1973 7),Z2710⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1409 91),Z4150,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u107 Z2205 107),Z2818⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3187 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3878,Z898,Z898⟩,(R u96 Z1636 96),(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3972,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1857,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3602,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),Z4057,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2005,Z2756⟩,⟨⟨(R u7 Z704 7),Z3758,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1439,Z2268,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z942 91),Z3908,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R Z1687 u105 105) u113 113),Z2439⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3994,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z578,Z3651,Z578,Z578⟩,⟨(R Z1294 u58 58),(R Z4104 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2045,Z2777⟩,⟨⟨(R Z760 u32 32),Z3786,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1500,(R u125 Z2305 125),Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3325,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3930,Z981,Z981⟩,Z1724,Z2472⟩,⟨⟨Z448,Z3510,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨(R Z630 u69 69),Z3689,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4132,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨(R u1 Z808 1),Z3820,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,Z2342,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3860,Z876,Z876⟩,(R u96 Z1622 96),Z2368⟩,⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3957,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1795 u100 100),(R u57 Z2505 57)⟩,⟨⟨(R u91 Z506 91),Z3570,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1187 u32 32),Z4041,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3741,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1413 96),Z4155,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3896,Z911,Z911⟩,Z1640,(R u63 Z2398 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3434,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3976,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1869,Z2586⟩,⟨⟨Z554,Z3610,Z554,Z554⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,Z2017,Z2760⟩,⟨⟨(R u71 Z720 71),Z3762,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),Z2280,Z2862⟩⟩,⟨⟨⟨Z163,(R u96 Z3306 96),Z163,Z163⟩,⟨Z954,(R Z3916 u100 100),Z954,Z954⟩,Z1696,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z421,Z3477,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),Z2630⟩,⟨⟨Z596,Z3656,Z596,Z596⟩,⟨(R Z1316 u89 89),(R Z4108 u100 100),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z2063 u100 100),Z2782⟩,⟨⟨(R u96 Z775 96),Z3792,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1509 96),Z2329,Z2899⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3333,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z3934,Z988,Z988⟩,(R Z1741 u100 100),Z2477⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u7 Z1130 7),(R Z4020 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1946 70),Z2691⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1390,Z4136,Z1390,Z1390⟩,(R (R Z2143 u44 44) u58 58),Z2802⟩,⟨⟨(R u65 Z824 65),Z3826,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1555 u27 27) u32 32),Z2348,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3864,Z884,Z884⟩,(R u96 Z1626 96),Z2374⟩,⟨⟨(R u71 Z310 71),Z3403,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3963,Z1034,Z1034⟩,Z1812,Z2547⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3585,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1196,Z4045,Z1196,Z1196⟩,(R u71 Z1993 71),(R u125 Z2728 125)⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,⟨Z1417,Z4160,Z1417,Z1417⟩,(R u107 Z2252 107),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z926 91),Z3900,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1879,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z562,Z3632,Z562,Z562⟩,⟨Z1274,Z4082,Z1274,Z1274⟩,Z2025,Z2765⟩,⟨⟨(R u71 Z727 71),Z3773,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1475 u89 89),Z2289,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u96 Z3310 96),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3922,Z963,Z963⟩,Z1704,Z2462⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4004,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨(R (R Z1320 u89 89) u122 122),Z4114,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2081 57),Z2786⟩,⟨⟨(R u96 Z784 96),Z3806,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1513,Z2333,Z2904⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3940,Z998,Z998⟩,(R Z1745 u100 100),Z2483⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1951 70),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z648 6),Z3703,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4141,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2161,Z2807⟩,⟨⟨Z847,Z3830,Z847,Z847⟩,(R u96 (R u91 Z1565 91) 96),Z2355,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3874,Z894,Z894⟩,(R u96 Z1630 96),Z2379⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3968,Z1043,Z1043⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z538,Z3594,Z538,Z538⟩,⟨(R u96 Z1204 96),Z4052,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u71 Z2000 71),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3753,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R u107 Z2259 107),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z933 91),Z3904,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1659 1),(R u107 Z2421 107)⟩,⟨⟨(R u1 Z383 1),Z3454,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z3988,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1884,Z2613⟩,⟨⟨Z574,Z3641,Z574,Z574⟩,⟨Z1286,Z4086,Z1286,Z1286⟩,Z2035,Z2770⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,Z1488,(R Z2300 u61 61),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3319,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z974 u52 52),Z3926,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1715,Z2466⟩,⟨⟨Z440,Z3500,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,⟨(R u91 Z1365 91),Z4118,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2122,Z2791⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1522 96),Z2337,Z2909⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3372,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3945,Z1002,Z1002⟩,Z1752,Z2487⟩,⟨⟨Z471,Z3546,Z471,Z471⟩,⟨(R u71 Z1153 71),Z4029,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),Z2703⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,⟨(R u91 Z1405 91),Z4145,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R (R Z2168 u105 105) u122 122),Z2813⟩,⟨⟨Z858,Z3835,Z858,Z858⟩,(R u96 Z1614 96),Z2359,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472424 ok2472424)
