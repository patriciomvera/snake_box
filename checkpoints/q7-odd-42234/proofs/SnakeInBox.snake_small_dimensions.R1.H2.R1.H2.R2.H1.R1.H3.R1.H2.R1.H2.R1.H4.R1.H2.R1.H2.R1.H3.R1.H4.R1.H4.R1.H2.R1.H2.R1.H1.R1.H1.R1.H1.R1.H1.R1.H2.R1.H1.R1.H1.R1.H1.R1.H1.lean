import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 119858847760436) (lf 128104447402149) (lf 128104447402149)) (lf 11806208974138999439392) (lf 122610379350171)) (node (node (lf 117108525703317) (lf 3195163) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 1603340847750594596)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (lf 170428463366166) (lf 14698504387) (lf 15973564586)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 1744981) (lf 1657386792661942320))) (node (node (node (lf 368669) (lf 141304224751809) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 131953878499386) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 12839352759550854397980)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (lf 1035941177416278210) (lf 56631493189671)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 14832771277) (lf 16980484325)) (node (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 120960776315028) (lf 9445818464107210014928))) (node (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 119307280507029) (lf 3473717) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607913) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 2080595991) (lf 3211615) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764072) (lf 14027448523) (lf 62129856897071)) (node (node (lf 810742502202319010) (lf 102264782405656) (lf 810742502202319010) (lf 810742502202319010)) (lf 4362592303) (lf 122609976533143) (lf 141303956054201))) (node (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 1004422578034032798)) (node (node (lf 7969822190145161560200) (lf 3309885) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136010772) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3457383) (lf 14966841503) (lf 14966841503)) (lf 12819325099) (lf 114912858317001) (lf 140203907735727)) (node (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 1117012018962530504) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 140754603065566) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744801) (lf 122060556427418)) (node (node (lf 954848893111279762) (lf 3178785) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11745452199) (lf 2031736) (lf 11745452199) (lf 11745452199)) (lf 12027736550504854511682) (lf 130307766132933)) (node (node (lf 981886983952621714) (lf 3457353) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825639449) (lf 7315497035) (lf 62129722662957)) (node (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 51132995510293) (lf 132507192107185))) (node (node (node (lf 1417373) (lf 1157564759124410560) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 109964048269376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 117658348609682) (lf 3522857) (lf 117658348609682) (lf 117658348609682)) (node (lf 11216124826914795126824) (lf 139654620758136) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1646665) (lf 1612349146650951718)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 15906611405) (lf 16980484269)) (node (node (lf 10773132750418941878306) (lf 3473789) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472861) (lf 1761367) (lf 9445818464106941382832))) (node (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 119307280507017) (lf 3408183) (lf 119307280507017) (lf 119307280507017)) (lf 1080969475564880040) (lf 119310502125705) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 13893198023) (lf 69826438291503)) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 999917878962077846) (lf 140754200232120))) (node (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3375425) (lf 50031738740763) (lf 50031738740763)) (lf 12685058213) (lf 1663051) (lf 8855486620552901755048)) (node (node (lf 35736342732825) (lf 3244397) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 131955422773452) (lf 17114718415)) (node (node (lf 126455515504802) (lf 1376296) (lf 126455515504802) (lf 126455515504802)) (lf 864796144299262110) (lf 1117012018828214424) (lf 140754468831420)))) (node (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 105565599039546) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 1810525)) (node (node (lf 1677910035) (lf 3178789) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 129757943210180)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (lf 8120705081) (lf 6241755205) (lf 68726792429613)) (node (node (lf 1351843) (lf 3408249) (lf 1351843) (lf 1351843)) (lf 106115557187765) (lf 12544200348022960848916) (lf 141303419347177))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 1572928) (lf 11745468587) (lf 11745468587)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783085) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 14832345237) (lf 3539287) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 6376005711) (lf 139104396091597)) (node (node (lf 125905424130211) (lf 3383707) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697964) (lf 52232641372183) (lf 2039929))) (node (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 119307280490633) (lf 3522871) (lf 119307280490633) (lf 119307280490633)) (lf 1482899) (lf 114912455598217) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (lf 1414164371881811994) (lf 16040714439) (lf 16175194343)) (node (node (lf 56628003282983) (lf 126454038577176) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 119311441764505) (lf 68726792364093))) (node (node (node (lf 10182981046451145187346) (lf 3277077) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839618) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 120410416455883) (lf 16040960203)) (node (node (lf 106113677910173) (lf 3285391) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026781) (lf 5704933443) (lf 9372026984762097385646)) (node (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196232862) (lf 51133398278171) (lf 2089087)))) (node (node (node (node (lf 110512261243017) (lf 141304358969585) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 119859250413626) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 5838725143) (lf 3162407) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 131956831289446) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3342675) (lf 6241394717) (lf 6241394717)) (lf 35737953542185) (lf 13758980293) (lf 16175177957)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 119311307415701) (lf 141303419347121))) (node (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 136352327729216) (lf 11745452195) (lf 11745452195)) (lf 13624729795) (lf 1135028616763637916)) (node (node (lf 10330428900450345582600) (lf 3309873) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 132504104607919) (lf 1477224663142137864) (lf 127558852591782)) (node (node (lf 2214846491) (lf 3195229) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 7449731147) (lf 9298240007367613317292)) (node (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 1540282755446259734) (lf 25233924152))) (node (node (node (lf 1237139) (lf 3260685) (lf 1237139) (lf 1237139)) (node (lf 12684992683) (lf 125358553464916) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 128107668971721) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 12819341499) (lf 62127843434569) (lf 140203907735783)) (node (node (lf 6912598055) (lf 139648178307096) (lf 6912598055) (lf 6912598055)) (lf 96114251527134608856825886) (lf 136903762026697) (lf 1711436585126035516))) (node (node (node (lf 99516339626131) (lf 3408153) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (lf 56629748359235) (lf 59930162520101)) (node (node (lf 120409073885339) (lf 3195205) (lf 120409073885339) (lf 120409073885339)) (lf 170428463513638) (lf 14698520779) (lf 15973843146)) (node (node (lf 105563922088092) (lf 3408241) (lf 105563922088092) (lf 105563922088092)) (lf 68723570860085) (lf 5839151123) (lf 62129722499121)) (node (node (lf 10920724719606218129416) (lf 105565196386356) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238779568176) (lf 12765570287955624935450) (lf 210015244501054))))) (node (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 1474612) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421881) (lf 121510733373595)) (node (node (lf 117110136316053) (lf 3244315) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1867876) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 1603336999258325028)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 981897982156300482) (lf 1941613)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 51132995625029) (lf 1657386792527724592))) (node (node (node (lf 630813) (lf 141304224686273) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 136351925076026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 12839492372788972978204)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (lf 1035945575462789314) (lf 1612349146651181126)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 15906513101) (lf 15906676941)) (node (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 118761551593620) (lf 9445818464107210014896))) (node (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 119860189937736) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 88520954929289) (lf 3506485) (lf 88520954929289) (lf 88520954929289)) (lf 864788446912544936) (lf 119311039013063) (lf 128108608659625)) (node (node (lf 4228112411) (lf 3277151) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764056) (lf 14027448519) (lf 69826572574799)) (node (node (lf 1026915284316102818) (lf 105563317338136) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4362592287) (lf 122060287959238) (lf 136904835801273))) (node (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 1144036915530088606)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3506535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325083) (lf 132505178595529) (lf 17114718439)) (node (node (lf 127005338427555) (lf 116559507521576) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 977398781112287384) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 140754603065534) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171377) (lf 999920078253801626)) (node (node (lf 954862087250813074) (lf 3211553) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819226795) (lf 2064508) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (lf 8120639541) (lf 5436448837) (lf 68727060930637)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 1531274456545771588) (lf 141303419363561))) (node (node (node (lf 1679517) (lf 1157564759124345024) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 139654889193596) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 44535120453701) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 10773348923201055662114) (lf 3506557) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100905971885) (lf 52232641470535) (lf 9445818463007429755056))) (node (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 131954818023496) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 119309428007063) (lf 3424567) (lf 119309428007063) (lf 119309428007063)) (lf 1080969475564863656) (lf 128106595147913) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3309923) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 14966972619) (lf 13503521126143398363182)) (node (node (lf 2751782947) (lf 119856968712216) (lf 2751782947) (lf 2751782947)) (lf 4228341807) (lf 122060220711062) (lf 136904768684216))) (node (node (node (lf 46732801155093) (lf 3522835) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 954875284611965122) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3408193) (lf 50031738707987) (lf 50031738707987)) (lf 12685058197) (lf 50033081294923) (lf 9150634525732254580904)) (node (node (lf 1297054836638056472) (lf 3309933) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1548349) (lf 131955422757064) (lf 17114718383)) (node (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 1144019871287689390) (lf 1794139) (lf 140754468700348)))) (node (node (node (node (lf 40134926082057) (lf 141304359002361) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 109963645616186) (lf 101716168319113) (lf 101716168319113)) (lf 141300197695649) (lf 51133398294605)) (node (node (lf 2080579607) (lf 3195173) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 129757943210148)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 7315497029) (lf 13429734148748914294828)) (node (node (lf 11476983971) (lf 3424633) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 1531274456545656852) (lf 132507057856721))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (lf 97322144410151951708749891) (lf 1135028616763703500)) (node (node (lf 10330428900450345598996) (lf 3309867) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 132503030849709) (lf 1477224663142154308) (lf 130857454854342)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 7449747535) (lf 139104396091565)) (node (node (lf 99517413499043) (lf 3408255) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697948) (lf 1540282755446358086) (lf 3080313))) (node (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 117661971955796) (lf 7315365933) (lf 7315365933)) (lf 11953868503918762827842) (lf 140202699612375)) (node (node (lf 119309428007061) (lf 3359035) (lf 119309428007061) (lf 119309428007061)) (lf 1532067) (lf 128107668906181) (lf 132506789388489)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 16040845519) (lf 17114734831)) (node (node (lf 6912548903) (lf 131951596797976) (lf 6912548903) (lf 6912548903)) (lf 69823216705567) (lf 136903762043081) (lf 208915598770268))) (node (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 1026937276964864197) (lf 13060754226330580041762)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 13893214411) (lf 16040960171)) (node (node (lf 106113677910169) (lf 3309935) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311931) (lf 5704933395) (lf 1974385)) (node (node (lf 10920724719606218145828) (lf 138549740404776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1581121) (lf 52232909905947) (lf 69826438225983)))) (node (node (node (node (lf 11275534473) (lf 141304358969537) (lf 11275534473) (lf 11275534473)) (node (lf 128105521225897) (lf 1523770) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 10256777031044749778962) (lf 3211559) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62125695688745) (lf 136354877866086) (lf 62125695688745) (lf 62125695688745)) (lf 127008023044291) (lf 1892455)) (node (node (lf 4093878293) (lf 3375445) (lf 4093878293) (lf 4093878293)) (lf 35737953542169) (lf 14832738507) (lf 16980517101)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 121510330671253) (lf 132507057660081))) (node (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 12550791339) (lf 138551351017536) (lf 12550791339) (lf 12550791339)) (lf 111063963566275) (lf 1135028616360984732)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 6375989319) (lf 1957999)) (node (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 12617996332616565440534) (lf 25233924152))) (node (node (node (lf 1269907) (lf 3293453) (lf 1269907) (lf 1269907)) (node (lf 15906218155) (lf 126458065109076) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674337476644) (lf 119311039013001) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 12685107371) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 10847144907794660253730) (lf 98967321215016) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691405487) (lf 119311307448473) (lf 1711436585126035516))) (node (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 3227973) (lf 102815008776339) (lf 102815008776339)) (lf 170428463513622) (lf 120410416439491) (lf 15973843114)) (node (node (lf 105563922088088) (lf 3441009) (lf 105563922088088) (lf 105563922088088)) (lf 68723570860077) (lf 6107586627) (lf 1657386792662171728)) (node (node (lf 97318121824421) (lf 109963242962996) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 12765561280206010400794) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 122610245001371)) (node (node (lf 117110136348821) (lf 3277083) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 1884262) (lf 12819243183) (lf 12819243183)) (lf 12027664488512367419458) (lf 13134568224772871192612)) (node (node (lf 981871590655615122) (lf 3408201) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543157) (lf 1679437) (lf 68727060930661)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 51132995624981) (lf 132507192107241))) (node (node (node (lf 630829) (lf 141303956250817) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 86871620378770) (lf 3424553) (lf 86871620378770) (lf 86871620378770)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 1035945575865450695) (lf 1612349146651181094)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 14832738501) (lf 15906676909)) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 120960574849172) (lf 8892402629997261095088))) (node (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 1638472) (lf 4094009387) (lf 4094009387)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 119307817394327) (lf 3522869) (lf 119307817394327) (lf 119307817394327)) (lf 1080961229026328744) (lf 128107132035271) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 14966989007) (lf 69826572574767)) (node (node (lf 1026919682362613922) (lf 109961363914776) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8523358271) (lf 122060287959190) (lf 140754200363224))) (node (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 119861129461846) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 1144036915530023070)) (node (node (lf 32437539397651) (lf 3309887) (lf 32437539397651) (lf 32437539397651)) (lf 12416622757) (lf 8560262142083443769480) (lf 9150666052579048063176)) (node (node (lf 1318945) (lf 3539303) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 132505178579145) (lf 16040911055)) (node (node (lf 95668787273890) (lf 117659019165736) (lf 95668787273890) (lf 95668787273890)) (lf 140200551866543) (lf 1117012018962530456) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 140754602934462) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 138550545711156) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728441) (lf 120960977551514)) (node (node (lf 954862087519248530) (lf 3244321) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452267) (lf 2080894) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (lf 4362543145) (lf 6241787981) (lf 68727060930605)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 1531274456545771540) (lf 132507192074417))) (node (node (node (lf 1679533) (lf 1157564758855909568) (lf 1679533) (lf 1679533)) (node (lf 1342097980676988962) (lf 117660629778496) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (lf 11216124835161333661736) (lf 40136939708425) (lf 131407277777063)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 1695823) (lf 132507057823949)) (node (node (lf 95119098552483) (lf 3539325) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 52232641470487) (lf 811091))) (node (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 12913148743045081579550)) (node (node (lf 88520954912905) (lf 3473719) (lf 88520954912905) (lf 88520954912905)) (lf 1532085) (lf 119311039013061) (lf 136904835915945)) (node (node (lf 86441664369572614550798358) (lf 3342691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455803985946) (lf 16040714443) (lf 13503584177088541343790)) (node (node (lf 56627600613411) (lf 1245208) (lf 56627600613411) (lf 56627600613411)) (lf 4228341791) (lf 119311441764553) (lf 1153058409375531192))) (node (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 1026932878649893058) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3440961) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148056213) (lf 1486230763086635074) (lf 9150666052579047833768)) (node (node (lf 1297071879269629980) (lf 3342701) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 35738222026805) (lf 5839167571) (lf 140203773452495)) (node (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689374) (lf 52233044189259) (lf 139104060407996)))) (node (node (node (node (lf 145138219417609) (lf 141304359002353) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 68725718605909)) (node (node (lf 5838675991) (lf 3227941) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 127558718357668)) (node (node (lf 2214830101) (lf 3211601) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 7315628109) (lf 13429788193594314162220)) (node (node (lf 1368227) (lf 3449251) (lf 1368227) (lf 1368227)) (lf 106115557187741) (lf 121510599237829) (lf 132507057856689))) (node (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 126456722931776) (lf 11611234467) (lf 11611234467)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 10330428896601853558792) (lf 3178801) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106114751783081) (lf 1477220814650114056) (lf 130857454854310)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 5302214727) (lf 139104127590605)) (node (node (lf 125905692565667) (lf 3441023) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 1540282755446358038) (lf 25233924152))) (node (node (node (lf 1220755) (lf 3195149) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 11953940561512800755778) (lf 122610245099679)) (node (node (lf 119307817394313) (lf 3391803) (lf 119307817394313) (lf 119307817394313)) (lf 1532051) (lf 119310502109321) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (lf 1414163272302936090) (lf 8781650092566125297862) (lf 16175194319)) (node (node (lf 56628003266595) (lf 136349643374616) (lf 56628003266595) (lf 56628003266595)) (lf 8523341871) (lf 119311441666201) (lf 208915598770236))) (node (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 1785946) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 1876069)) (node (node (lf 102814874558611) (lf 3457347) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 120410282221763) (lf 15906463915)) (node (node (lf 106113677893785) (lf 3342703) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504365) (lf 6107619411) (lf 62129856946257)) (node (node (lf 10920724715757726105608) (lf 139649252048936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356260913) (lf 12765570287955625001034) (lf 210015244632158)))) (node (node (node (node (lf 13423018121) (lf 141304358904001) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160329) (lf 125356808634426) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933595480224) (lf 68725718556749)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446959) (lf 138553901154406) (lf 62126769446959) (lf 62126769446959)) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (lf 66524816023605) (lf 15906480331) (lf 16175177933)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 120960776315076) (lf 141303419314385))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 12550758563) (lf 139650862661696) (lf 12550758563) (lf 12550758563)) (lf 1613893) (lf 1826911)) (node (node (lf 84122774184073) (lf 3391797) (lf 84122774184073) (lf 84122774184073)) (lf 132503030833321) (lf 119310502125765) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 7449731143) (lf 69826572574823)) (node (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 122610110881991) (lf 141303956185305))) (node (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 7969822186296669536392) (lf 3195197) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387141674337476628) (lf 8560262142083443769540) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3408231) (lf 12819095703) (lf 12819095703)) (lf 12685107355) (lf 1513254010252525640) (lf 132507192058031)) (node (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 136903762026649) (lf 1711436585126035516))) (node (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (lf 170428060712982) (lf 13893198019) (lf 130857723052202)) (node (node (lf 105563922071704) (lf 3457393) (lf 105563922071704) (lf 105563922071704)) (lf 68723570860061) (lf 6107586579) (lf 1657386792662171696)) (node (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779502624) (lf 12765570287405265141786) (lf 1720444884026638398))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773386943) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744817) (lf 122060556427466)) (node (node (lf 810733705035423890) (lf 3522847) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040468655) (lf 1966192) (lf 16040468655) (lf 16040468655)) (lf 12027736546106405347394) (lf 1603340847750348836)) (node (node (lf 981886983818403986) (lf 3424585) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639465) (lf 5167996997) (lf 62129722662989)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 46734814781461) (lf 141303419363565))) (node (node (node (lf 147339658756124) (lf 1157564759124410608) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 117657945956498) (lf 3457321) (lf 117657945956498) (lf 117657945956498)) (node (lf 11215908654132681343016) (lf 138555109113976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1035945575865442498) (lf 1612345298024710182)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (lf 66524816023593) (lf 15906480325) (lf 16980484301)) (node (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 990910679573102740) (lf 9445818464107209818288))) (node (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 125357748158536) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 69825364451359)) (node (node (lf 101715094462601) (lf 3359031) (lf 101715094462601) (lf 101715094462601)) (lf 1080969475564880044) (lf 128107668906183) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3342687) (lf 4228112407) (lf 4228112407)) (lf 1116998273120665752) (lf 16040730831) (lf 69826438291535)) (node (node (lf 1026919682631049378) (lf 116558433779736) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956079) (lf 118761685827734) (lf 140754200363192))) (node (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 1753174) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 1144036915261587614)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (lf 12416622741) (lf 8560262142083443753096) (lf 9150666052579048063144)) (node (node (lf 35736342749209) (lf 3178861) (lf 35736342749209) (lf 35736342749209)) (lf 12550758555) (lf 114912791199944) (lf 16040911023)) (node (node (lf 126455112851618) (lf 119858042454056) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866527) (lf 1117012018962432152) (lf 140754468831452)))) (node (node (node (node (lf 13020446866) (lf 1153061708313116862) (lf 13020446866) (lf 13020446866)) (node (lf 97318121808009) (lf 139650057355316) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 122060489179290)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3244363) (lf 1946378261) (lf 1946378261)) (lf 4362543129) (lf 7315529805) (lf 68726792429645)) (node (node (lf 11476967587) (lf 3375481) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 1531270608053633044) (lf 141303419363537))) (node (node (node (lf 13691617436) (lf 1157563659344281792) (lf 13691617436) (lf 13691617436)) (node (lf 102816082665643) (lf 119859653066816) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 13745439023113) (lf 3244331) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 44535120453641) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 5436465223) (lf 132507057823917)) (node (node (lf 99517145063587) (lf 3359103) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 47834326425623) (lf 24831082578))) (node (node (node (lf 10109185061857406386195) (lf 3383707) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 12913288357382577569822)) (node (node (lf 119307817394325) (lf 3506487) (lf 119307817394325) (lf 119307817394325)) (lf 1482915) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (lf 1414164371881812010) (lf 14966972615) (lf 13503584176538181550126)) (node (node (lf 3154452519) (lf 125354526933016) (lf 3154452519) (lf 3154452519)) (lf 8523341883) (lf 136903762043093) (lf 2072701))) (node (node (node (lf 10182836931263069331474) (lf 3227925) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 1026937276696404162) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3473729) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 113813212455107) (lf 9150666052578913616040)) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026797) (lf 6107603027) (lf 140203773452463)) (node (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (lf 1144019871287591070) (lf 52233044189211) (lf 1153060608667254972)))) (node (node (node (node (lf 145140366901257) (lf 141304359002305) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447385737) (lf 117660227125306) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 51133398294557)) (node (node (lf 5838659603) (lf 3309861) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 129757741613220)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 14027432139) (lf 13429788191944442740780)) (node (node (lf 1400995) (lf 3473785) (lf 1400995) (lf 1400995)) (lf 139101174472891) (lf 121510599237781) (lf 141303419347153))) (node (node (node (lf 148439304618014) (lf 3219847) (lf 148439304618014) (lf 148439304618014)) (node (lf 12550774955) (lf 131954281152576) (lf 12550774955) (lf 12550774955)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 10330428900450345598984) (lf 3211569) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 132503030849705) (lf 1477224663142154248) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 6375989323) (lf 139104127590573)) (node (node (lf 125906229436579) (lf 3473791) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 1540278906820018198) (lf 25233924152))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 1736788) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 102266662305938) (lf 128106595131529) (lf 136904835899593)) (node (node (lf 10671579287) (lf 3506533) (lf 10671579287) (lf 10671579287)) (lf 1414164371814563866) (lf 1712209) (lf 16175194287)) (node (node (lf 6912532515) (lf 138548666662936) (lf 6912532515) (lf 6912532515)) (lf 8523341855) (lf 136903762043033) (lf 208915598639164))) (node (node (node (lf 117108257235091) (lf 3375385) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 120407060603027) (lf 3178821) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 13758980291) (lf 16040681643)) (node (node (lf 88521290514584) (lf 3375473) (lf 88521290514584) (lf 88521290514584)) (lf 33539064504349) (lf 5839151171) (lf 62129856946225)) (node (node (lf 10920724719606218145800) (lf 102266661453876) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356162593) (lf 12765570287955625000986) (lf 210015244632126)))) (node (node (node (node (lf 13423149193) (lf 141304224751857) (lf 13423149193) (lf 13423149193)) (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 68725718556701)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 139653412798566) (lf 35737416605737) (lf 35737416605737)) (lf 963883583378350274) (lf 61029808365607)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 14027432133) (lf 16175177901)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 990910679573102740) (lf 141303419314353))) (node (node (node (lf 13825851550) (lf 3293443) (lf 13825851550) (lf 13825851550)) (node (lf 837765199746654370) (lf 116561655005256) (lf 837765199746654370) (lf 837765199746654370)) (lf 42336097181763) (lf 52232909938767)) (node (node (lf 101715094462613) (lf 3424565) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607917) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3162463) (lf 6375612447) (lf 6375612447)) (lf 864792845361676440) (lf 7449862223) (lf 62129856897103)) (node (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 119311441649815) (lf 141303956185273))) (node (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 1144036915530088654)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387139475112755220) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3424615) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 1513271052884099148) (lf 140203907735759)) (node (node (lf 127004935774371) (lf 105564391079976) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 136903761928345) (lf 141304224653533))) (node (node (node (lf 99516339658901) (lf 3162395) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 1603340847750594628)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103722518) (lf 14698537163) (lf 15839346858)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 102157552558725185994768402) (lf 13577312605488510795824)) (node (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238511067168) (lf 122610379350219) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3336291851f0d21332e3ae8cc983c61ad2663cb3f0a053316404880d07c62d4a647c49d191d330e292846a9983003424d8cbf8d6632f635c875d03c932ee5228cb98ba6299a65bc52508e132d63ae87a8996332b439a8737196132ce65687330e6232c6580802f195f0ea43f54cad8fce1fa41d38b0099570c7c654c0130171329e2e284c30b952c063168b00994b124c3594ca38ba2171a650c6c70d69309609685291849327e18e87b6993b2cdc3d94c9b857608a264cc845192f26445584c95835e324e0ee8224923b163c48e884513221eca648c9b5108e1eca484c97f12112e8e5d187b2909312d44848849132e1eca647c75b0d65323638186909917072435d4c89975a2642643c263005d32161e287f699070cd43e44c81866a1f1a63fc3030f9131f63e98c7b973e268263cc5d70f952f1639e8bc498ef1d4c5a34c75974e0b8a639c9b1129d31c61e287f898df2df42d94c6d932a24aa635cb170b6531a64d8892698cf0a940fc4c6596ca253a631c6df1055238e432897111c523764cf88dc98c306f436a87190d2530b62988c2c97a70cac5e9493f933a24fa62fc32b0582105a434c947108700dc421886898bb0de41a84c5b886a128262cc39b0fd9315e396802e98ab0e943f548a9909a22a2629c7470fe922964ca88a498a3312c3eb4c4f88ce1a42626c7311849312e56088be98932b0448f4c478e7a311633486a2988711fc620c6690d4d30fe334873d0d4930f632d8c3b8eda202261cc4950d6530de147803e960b2c144d74c358d8a1f12619c4750d4530c645e88ea985f212c4cc87b6985b14cc3fa4c2b91b60e3a614c32f0f9122f64d288bc984f2ef43fa4951934a2542612c733005d308e56e88a09843266443dc94910f5307e36e87c4983b231c4d888e8908f211c4c9487f933a21fa60dc6e3175530660b083ee982f1fe429f87f6982b18441b587ea90c300dc07788611103267c4404c138e0a2d7a606cc0d11752e863db8ba10ff130462d9853d0fe9303e3a187f4981b213c4d787f891df0bcc34b48a7914e0fe442488ee9817265c4b086a4981315b42c74c0786e61f5a602c849114d300e3d788bb13622602600c65117ff13fc3074bfd88ba16725fdc737005d2fe63668bf786721f1a5fac75910152fce31787e697e31ee43eb8bef93222fb64d289a297d721144d187d697d3173c3e54be78b9e1f225f2cb43135d2f8e19787c697c3174c3e24bdf95ba22ea5eec84512b92f6e31e85c4970b2e140fa4bd98caa172a5ebc2f917ab2e344634bd3858210825e8cb3505b52f3e1b6834e979b140430748c5909a23125e5c3390582089a5e4c761007d2f1e5e1891c978b213c4d787f6978721145e0c9910f6d2efe1d3802e977b2e843db4bbb8f7226444d288bd05bd2ee64258922976f20843e44bb58b1e25564aa897f12412ece16f8bb192462ebe4a488c2920b24145d6c9a512392eae19987ca97531a0c5d3cb2111812e9639e87bb17471fdc5d0c98f173f26c44d74b9d8d462e6e5b2898e9733264c4ca897a972f194c2e5483d907a03ba5cac47d0d452e4e3348682972320cc455822c913b263444e4b8f869e234e42788d2971b213c4c787b89717205c3f34b89892a2dc25c2cb85114d2e1e35f87c4970b21244cb87b897071c843f44b818bb21f125bfc4830b6614fc3514b7d925626544da4b7b865e2de641287c696ef125435c4b7590c624064c68900906f00dc41b886096e715d431f84830b6520de41b88ad04592dc62e685c6966b1ee4458cb35117920f6442883d116208b25b7c81716db0e943f44b6b892a1b2c35c4b6986f20b6a5b3c30703a60b7c35388bb16cb26c44ad4b638a4a00ba5b0c44f0d052d7e334868096bb04cc31c851b0a521bfa1d0c3a3074200ba59fc51b167d2d6e2e785c496b326bc4da884f108e22ec47488cb05ba0fec05682fa96af1a5434985270e5e00ba5aac6950d26149c2354b538aa22d225a8c76f169f154401f4b4d847a1c025a5c7510e012d26149803e968f20644044b4592b62d0e4d888a0968316d404a89cc967f14743f34b3d86ba182259dc3e707ca00fa59cc75f102a202259bc951166b26944c84b338132025c5644b31939a2cbe0358a02965b23344b0c97f12c12cae16d8b2983321a5a593c3e70cba2042592c05d05bd2c8e0808608964321244aa4b1f812a0bea58ec1d305f12c6e4e68b19812a01ac2da858d162f2c144934b158a521be2589c47f14892c4637988010fd12c3e32c8b0d8cae00fa585c845117a0b72584c845123a1632583c0650b192c16427891a96071a5c34886d903812b8600381a715c12c06315802e95ff0e7c56c4afd85a62bee16a800e95f31bec380826715ef14740174af590262032579c76b15e31da401f4aef90c22bb60138855906e2152575c83300ca2ba6418800695cf140437f4ae580da2b8e0038ae1804e20c44ce885295bf263c56ec9b1118d2b6e42f899d12252b663948727005d2b5e27f8ad58cae181a569c3cf0fed2b463828acf87061f52566c4950b852b2e27d843a9593075c0ec8ac7800e00dc41a899f10c12b16430803695871f4c560c847134d2afe3d787b5130226c44c74abd886e1be255dc4e509c6147c2b44ab9862228da55bcab114612ad623085a29567020c2d14ab186221eda557c30b062227e2556c123005d) (q (ReplayFast.packedGroup 6 0x1f2a72fc7631021397639d86b29cb7075c33886a491c71cfc3a0803711c60f6256dcadb006d396611b83689caf154c01f4e55891a171a729c36b03320b6a728c23b007d393e0c681c69c9b12342e14e4b8cba2bca724c6531021391e14b81c9043d39160a7812102ed2e6e5cd87b29c6f38dc3514e438db21f1a720c36b0fa935e63828e3492b735e44ad4e3f8dc6356271ec6e30f9538ee27e843a9c7315d452a4e378f5a16da71ac77d0faa2fb44bc4c5788ca1a42397c72f18ad38ce3b18a5a9c631a04343866b08a538be1e783509c5b189c3f58e2b8c12181c13381251c532cfc01743ed82ba05845ad43eb87da00e41f54e2788fe1ecc69885b89c4b0f5c6eac64b0ff135ee6bd8ad292bf37544af4e2393d22a1c5468a1b054a0efc1fc4e218c6218bc0174e1f8a5e16ca70ec02b005a0eba70dc7b517361a9a70cc5230acd336e3348cda9c2f0c3470ac3b905f1384e36f8d1c9307260c3d74e1183621a4a706c30d1be1241648284b49be3074c6f886a29c03383440c875310162cec7004e0f8ec20f944054e0d8cb62ce2705c2b70ec21ea2704c28f03c9381e2e98c1e9c0b097c1d74e0190322024405865b0cba37fc70087c50ba60fa414287a30f521cc42b34e019032202c404865b0cba37fc36e8e0107d20a1438d87a69c07173c2d04e018f26159c29087e69bff0f8401f4dfd807e2cec6fdc65d101937d60d28df518e537e60ae85ca9bef04943064bdd88fe1ebc5ee86a290bf267442f4df5974e0b6a632c6a318ca19fa69ec7af1a7a16ca6f9c81110120f7c417496f933a25ba4aac58b12aa1a0a6e1cdc30b6537c659682f89bdf204c4044ded90321f126f5c7030fa526ae1528782909f213c351484b80d6212c4d54de78e0a379a6f4cc490b15247e4ca891e9bcf113c2c58ac39586247a6f2c77b108a25e26f1c7631011254e4ca89529ba7374c4db4b67834a2d9a6f0c81b0f91377e4128c34985320946144ddd8e0a213c6234907932a241a6edc5cd1599364e1db8d929bb3269c6ebc8cb05f5234647988d093270f144c94dd5932a26d43fb4b9d8cd22e726e9c9610d45374604785ca9b9f016c0814dcd8cd21c146734dcb8e761bea6e4c337082d264e3fb89931369371e40a8759101137162d986a31b8725844964b8d971a256a6e0cc471a961fe2676c70519d936fe49589a69b7b2f0c6034dbb8d7e1ad26dccc99180d264e4ca8993156124ae4ca892b0b6535061938d4092fb25fc4be4c898f6632242c54db78da6313a5d7c1bd0d861a52491c923175e0b726dac3bf0fed36ce23f8c449b631cf423f8daf98de1fd26d6c095061e34b41e28d3f05f536ae17d8add123536a6361869085ef0bdc3544da785f62ccc17c486390c600da676cced0f65369623f85b69b472fbc3d94da1932a264c3dd4d9f8e76309a6cec72b1a29366e39d87a69b330c8c3db4d97879e1fe46a682fa97ab2f5417d4d958c2233b26c9c08f05f536462808ae706ce183a6c7c7050cfd36362ba8d2c98a3314416d4d8b8e061a4a6c4c35b0dfd361e1bc87d6993332644d1484f92b6213c4d087d29687074c17e4845908a268c3e949818f5e07d45a189809b0b1cf43fa4d838f6a1c146764bc39786268a6c0c6691a0935fe5b289a09afb26b446282da9af71dec4d7c9af1af326c44bb4d778ee21be26bacc7b0fad35ce39d8d718fa631ec3fa4d6f99da1ed26b6c73d1ad732443fa4d6981560cfa6b3c3b71015348e23a8d229acb01746b243478682020c1a34d65887a168a639c1a516bd231e63988c69ac7175c6414d6183da1df26afc7030cfd35765b2891a96eb12145ba80369ab7125436585d309c935662e987ca9aaf01ac16f4d5583a61a926a9c84f13021eba5eecbdd130535461e28c711a9f0be46a6c9b5119726544654d4b936a35264ca895e9a8f069416d8ba716c1351618587b69a8701ac670cce10f7135063db898f109e26bc6384d3f925e25244674d3d925226944c14d3b8ada11fc22785b3162e162a493c9271a730c5c3db49278ada249a69bc36b0fad212e42589231a3531ae6358d1a9a6b06945c94d33854a07da58cc56d163134c6634898e924f249c4c74d2f8ada34b604a85b4985f30bc4974d2b9236249e04a884f124e16d2690cd2105b934a6152877c9a4f0dac16d4d258ada162a691c73b0d45348663488ba9a3f1cec4044d1d86661f1a68dc56d0b19346664e86809a2f2cdc3404d15902a1fa2689c8150fcd23c61fd884d909a23c2560cac112a5344617c81ed07f1343e226867e9a1b15dc4194d0b812a34261dc82fa9a0f1c0c3f64d0583a61a9a681c5710ae62b8a680cadf05f533fe362881f0f8d21de46389b110ed20d64cf883495df2bbc01b4cfd88ea16da67dc0950b6d33e61278249080133de03382dc981301ac6044cf586da0fea679c1c90d4933c618e836d05b533be36786b290a7214c0134ced9586264a675c56d19d301ac2c64ce7889e19fa574cbb50cfd20ce4198ae899cb11fc2d94ce38f6601ac670c9991772163266fc3830fad337603582dc99b7113c33f89550b15336601b874b10ce25144b947fb877e1fea485c99d12150ece21b851908e10ec61d9802907612fce4118cd7177e1cc45f94cd78fd61fa43188c4c99ab19a43a88a9a99a71f5c4d08cd1909e26bc5694ccf80b202925dfc3a9177d) (ReplayFast.packedGroup 6 0xefc79e89de9ecb17747af4f639e7a28f27b0c0490bf93d2e36587c49e8b2a3454589e9140630347a1ca311e7b3d74318862f0d0b2b645df87e88a6b3cf41db85351436295c541868514ea15bc7b046859406299c2b683b7151627a47a58def034a23247a28d53129e246c45d86850b1611247a14f6193d22a2450183210f6e26444978f4510113d4e1b68f4f854a24e2719c6691c653d0e18382f903963d4a342c6110fce1fac381836b0d0a162417045359e6a286c29a8a8d0ff226d442389e915123d0c77045359e6a3d3c5318a5913c6295452989fd14c21fe40d28c0d0aea26d44d98a2b12a631b443389190cd219ac3368f5d0c2217dc2fa80eb1072243c29a85b29e9f3cd47a78a669ebf0cec3e44f4f9506280c7a78f558ff22a327a7c56d13663d2e54589e9034a3d3a79ecf3d101a3d2c50d4f519072220a7a5ca031e6a3d545318a5913c6294c5308c0d034a28ac52a85751e96254448c892f0cd219ac3368f5d0c2217dc2fa80e901d620d441c890f0a6a16cc44389b90ff21fd41e88539158914d629a8f5109da113428486869ebb1f9c3f58f5b87522b627aacf5515053d6643988629eab29d47aa89e89eaf24bc4d94f55834a15bc79a8a8d15163d2c7a7c951175a22f449786690cd619b45428f5306061f1c3658a45089e3d3a7a9c2df05b601b4032836b06ea20e43f588570c223d227a8c535090e001c4814f4f8d0e162c7a6c7030c221f9a7a5c9b31e113d26228858a9e8f19a44974f3d901a3cf27a2c6690ec62a1279eca8914362a3479a8f3c981b0efc60689869e870c845014f418aea16d279fcf3f064e0c744ed4f3f93be0c844fc4f3d9e123cee4da88471e731edc79bc3150616276a4c3c36d130d3cd65468a750c82299a799c2310df93cc632d8f2f8cba00fa796c5450a9e1392795c3b91e530dcc1fc4f27899a134c3d245b9812a16e2792c317062a26f2791c329002607e2790c15502ed3c7e397802f08d21a5a78ec1e30d753c6e11e8ea90df53c6675486f89e2f00f42a58f158e02252411f4f138d8e1aca788c54f0a9610ea787c54f094d3c2e7848f0a9e1b056c0814f0b98e2284277dc9951df53c261e787f89b032a5c4fa8d81153d3c1e32f85530cca00e40af87710d56171a782c5530ee2198e01c86668cbf198c01d865e9e071e2c3c886f89e03057c0544eff85ea0b3c0e14efd861a0c3c4de4efb88c214042d286f9129218343918aac9df30a2401f4ef7801a065c28187009de33bc450d4ef59de618e42ce4ef38b4604c42ce49958c4a2652778c7d51ddf0de45014eed858a0984775c2550df53ba621b845d13613b9e6c387d30e0a2812772c3790e0a2674771cc4b0fa93b5e3348c1d83a624bc35385af8b5e0bf24d8c6f912921ce24d2c6fb133f1a5c4a2c18f128926760d28b68932b17fc3148949005d263628084f90bfe11b42ce498b8bb2262636587ca930f0c644c2c1a505b5260e1dc830d07f125fe23089718a0210ea4a6c5d912971b5c3e549498df2096c380494584ae070249cc3b9061a074c17c8937983a0fe249ac1a316bd239e1408ed6804f239c013400791ce001a01bc945006d20fe4a2883e90b325c442c484192e2210241dc971107520e64c68838912b263444a4873931a21ca437c98d10dd24ce4cf8938921b267c48648ad933e22b2449c99f112522ae4ce88aa9133267444c4867932a219a497c9a5130524664d2893491ab269446a48f3936224ca0a6c8f30299013e479804e91b323cc46c487d91e621f247ac949126d221e4a4892e886725fc21947af93161eba435c9890f5d219e4c287ae90cb261c3d74673929a19ca42ec94b0ce515fe48c857e886723d4219414d910e0532027c86b009d00de433803690b3219401b402790ba009a42bc857004d210642c8026800f2104003483f907e001a41dc83b000d20e641c800696b30c245ac48e38e7a238a632c66918c93b863db8a889967208c6594e1b8cd2386a73ec33d1cf93b7e36c8bf69cd70cf47354edd8dae356273ac2571ce93b6e4108e7e9db31b643e548318cd219bc3388007035620c44ce88909daf09541634ed58032037a769c4ff0c0d3b4627f86fe9d9f127435d4ecd8e361fa2765cc2508413b2627f86f89d8f154c2a287a89d8b1e8c2a387aa9d8712ac3bd4ec183922f5a75fc4ff0eca1be275ec4ff0aa93aee1848b1e9347268c3db4eb987aa1fda75bc01901c13ad60e484750d713ace16d88bf932a22fa758c1bb0d253abe0fd86b49d5b048420d4eab8e461be428c86909347268c4c84c258fd230943f54ea98e3a1c7c0174ea795b21fa242fc85f006d3a9623f8e369d47149434b4ea184a20b6a74fc38b0fad3a7613f827d05f13a6e033838b05b93a6608e82dc90b7009c4a2885a9d2f190474ac5750b653a4e3d6867e9d23055420f4e8f812a0c2417e8d3f0b713a365f689289d17106420d82610a523a26096802e9d0f19a452c4e85892a33ba41ac835000d2156153802710aa22da47dc98d11f53a0e138826f05f13a0602e82dc91f3267c47c4e7f872e1fa273ec6e30bbe1f3273dc6e30f8d39e63b1880a9cef014c091808c9ceb063c0e34e738032035a738c5330f0539be3b186b49cdb26bc3be4e6b8032177c06f4e69812a271a733cb7d1a59399663d87d4934726944d187d49cc705440544e618bbe))) (q (q (ReplayFast.packedGroup 6 0x178a608c649182140b629e85b2a05719246378c52a0530c841bc899117da22f446a8d870faa3f2c16d8feb05ba14540cd806510a621fc45580ef045a0d52222c85f088a2b1229ac5351405394e31387e70fd6394c715502794121cf450340b980d202e2812c7eb0fd21cdc5804f878d8e30e26d0c04305f511164298445106923c6336866b106914d629a8349151a2a2c4f488f114ae189c6fb8e2b151218f41908bbd1b4123c654689e90bd60d243428a31077e0db418c88f12012261c16d8a83033240943fb89bb109a3e1c71150259fa2408e3908692a0130c641b683bf1176230c45e88d3173e2ee44758351069e1fdc3fc83fb07f2051413c853f021a0a7c42f8ac5108622244298881128e05ac077864d00d615e468d85110b1d23c64f4868514620c645448bbd13d22a343428a3115120efc18c836d1fba2a0c1a487f70ff23b84478899b0e56213471148f18a7e0db43db9009133604fc47850218ae215cc41a501f9e76126c5aa501d83a6406e6a787f6a033064c11f4bdb919226cc17d87f9011e2f6a80bc26316013ff62ef8ffca02b15b453950139246346a808c5d5092a171a807c0e30c1109f6139827d03e540262f59008a01b10ac497500b84f20d5a804c7b7132222f47f588d50fd21f9c1b5861106a20d3c71690078ae6019467044458ae211142c54f5985f63a747ac809aa00b113c34350038ba63d2a800cb9f1e153ffe39e8a349ffb1b5c3e24ffb9722214a7fcc5df1e953fde2e984e69feb1b443e34ff3846a1bea7f8c56d0b693fbe2b688669fdb0c144ef4feb86ee3fa603682dc9fcf055420e4fe5802607da7f1ccd1131d3eae34a8691031a3eaa7f0c7191fb53f7e39286969fb71af43494da19b420d243fc83bf1e7a3f6a7eec1a517a13f6e31387eb0fce099c3818a39075e04bc2d2843d0f6e1c844c88a3312a23d9e0d286869b43189c3f587e7069227c47158f67136a368479f8e5387522efc59f85270c1a394c2d24f678c4e38ac31e8f669fab2a8c7e48a9c9e872a8c39e8a9c9c5b09e44304e2b8fd638ac3f346859eba18ac31686849bef189c3f387210c4e1fac3f382671c5a37dc097802f167e1834729c0531e1937de13386270b4216942ec852708da00bc21b8df68a6b280c7a18a8b13d214d45448321166a3f5453a8a5713d23f4c54183210ade394a7ecc66f1faf19c45634e538f6e26445d6858b087a1c845c18e530d2d3f564f483210c223dcc1a4899b109a3f5a7e9c3210ade06943da8991175a22f44978fcb05be19ac336806d00ca20cc4298fcd8c263d22663c7510d6514d67a18a5714ea15bc4f48a8b0a6a0d247e98cc715063d4c4e6806b1f9a230c45e8bb911d616343088fd69ea7175c3e287c90d7e1b4419d8a85150e3d4c5184ce991b226ea663c9e91fa60d247ea88bb118622f46a98bb911d619a45428fd70c2233a44e685d70f9230d419d8cc69faf3d743f587e714620dac38d8e229fab06947e982df130e01ac5188f5f13993f4e181831f0f92175c4e64fd18d7e1b447e7ca850e7a2a1a7e6c2dd06d62e0a7e5c3211f49161e16f87ad0b0e1a0a7e4c73d15a53f1e5ef898697670c7c0358bb319d13f162b8857310653d7e2eb8f5e9f6728cc35f8a349e8714d47d98a8b13d22a0c5018fc515120c843da8991117a261c7a14fc593d22a341a485cf0f920c0c79e8a31077e261c1b688bb117a234c5cf88eb069e1fdc711822b0e761c6c37d4fc38c7a023c5ad4fc18afa20e25d0c3bf064e2e827dfc715004e25b27decf3f0f693eee2e787c49f7306946b2c951117a1a0c6b282de9f6f15ec4974fb586da0b727d9c85d15153ec65de8f089f5f376c5c48c390aa6057c3324fad8d2a1a447d5c26503813ea666685669f4f0a941fc4fa586ea3e8e0d082da90bb1c8442e8f8d9c421f9a663ca3106da388a42ec7370fd2098c12c86970df61bfc230854d198d14d629a885d15162a3479a8f8d15121ecc4c78b9f0fea1cec39086f91f431f9c3f48b3f1f2d3e365468a671e6a3e347cc4f9f8b1e0b7c7cec43d1f37066434a4f998e421f9c3f486910a4a3e5e09986349f2b07947c9c00d031a2d527c6c6d70d7e1b447c68a55148629ec53c856d1b613e465be87f49f1b1b5c35f86d10aea2a1c5428f899b62291242ec5351e6a21747c48a7f14e22aac2ba8f8d1e1226d46368d2d0f8a17744eb4f8f909a26ea7c6c6d10d7e1b5c5518a9d1f1736c45274f89951a280c79a834913d23cf451883bf06da0c643fc89b5137622fc42682db1c4606647c3c72b1f0b1b443494f83854a0c641fc4f8186761f327bfc30716393df6077807110de220a7bdc3cf05f53d8e4d987f49e8b154424f4f3b8d7e1aca42ec5351516280c33a8f351e762aa44fa8a7315020c842ba87b71322263c45e892f18d216cc2da842f1ec60db467882dd0332066c021883f10ba1c8423f869708ce294279dcf351e8a27c479d8f669e8b3cd47a289b5108e3de67b98a889eef118421d4f458ff20efc7a14d118a86159a29acf350cbe0d2429a8f45152a27ac5028a971eee26d44dd88bf1196213479e8a33077e0c641b68d1105b53dde3fc83bf1e7a28ca7a2c65f06923d1429a4f7587a60f445774f7386421eda7b8c9871162327a7a2cf351e893dbe038883b10e13db636287c69ed720e4457822c9ed303ac5714f678ff2) (ReplayFast.packedGroup 6 0x2444433818b045a20cc01a866f150a1afc349819916d20c7c844503f834a40fc4784e238bbe252a41bc9e90692208440f8a31077e0db418c8e2311da23ac47488bf11aa2e7c7d282db06a20d3c3fc8c170fee066c0a28279106d41065f688c8a06b2684469834f04f20d444d388bf006e216456288b3110a41042b9902101de066c81a509f8d261a5c36b846a9897312c6c3509d863e337284dcc4b05b9374e3a3847d1ba6314a84cc4670b45425e2bb85b2a12b2fb45ed509385421c343be509192d61c4a847c5cf211b1afc3e5508b81ba037c0948178a10f0cec4c4507b8ada16ca4c4c5df1311419e37c87df0c0d2b362e98acca0cb0efc7c1c36d1f05415e1df87f8a073150c2b450299e1a18327eec5d920993f4e70190830c113de6843860686970d2c5444ee18e321a421a5c34b13d20c847e985eb1ef2295c770903907a60f448144fd3a0ca419a7bcc581064217ac82b434b869626d44238f7913d13f2e34b8f73928a1bfa6e8c9450d25341e09d82fa97ab1af43958692887f0f3c58f434b86962a2c4f48a8906423c2431e843f139a341c79a85d1079e17140478bd49a0f273431e89e906422a2c68385d1166a3f4a683c63d1516189c30480e313d20c84533864b0c923f2c7b98991131e235456e907a887f18f454483211a0e29d479a86450c8e0f3c569843f20d62a1221fca890642376c52280131b323f2c4c88997131e22f44848add19ee3a7417d82f9158a023c04881cb15da172c41a8475087e12d2683c0ab15120c843138609210616842d2843d1b3226444cb898f12a2242456e8d071506119c52285e7002612d423a83cf1ba20bea683c3211fba3d9c1b58d06a11322f448c82e100e2000c07584ed0bf9421e0ad860ca10b216444750838246014c043507382461692805c8d511d53f4e31385a10c12017409182dd06d6250e56c87ec86972a2c5448f0914ae27a429a894314ea19143238fd3150641cc7e58f730696264430985ef11aa2bb48378ac520161fda840c6c118710d2e2b789e906423dcc4c88bad117a24642c5843d0e421a5c0cc894505b61bfc37d84e90e7617ec1a587f6928727a41908a570bd641cc7e58f73128626443088951117a23541e787f7182e38b41b5907f1506069416f80650b0a162449786870cda19ac28a8ae29c5b0b741a8834f00ca051471649438bd627a41908a5720e63f2c7b990071322263c56e90811462208c54383cf0fee305c3a2894302920bea4a1c8d5175a111456288591102250c077864d06ae15b40c5892ea1033dcc4c888d5117a2eb419090071f9641cc1df836d19e21fdc60b834f06a2066c13c8145088941fe39087ec86ef0ddc74c507d8a2a2bb283dc3cf15a60be474e8357039620da83cc7210d2d33de1bb8cf6a0ef0d3c83ac22b0df541ce19087b711623faa7e5c3211f9514d629a8a02a0e30dec3ea8247069d41be1e983d1158924d63888934a0db01ec09a506b83a62f5a81ec5170acd14d654689e9060e14d27a9cbed1b0d14d64f48f530a6a0de453a83cf207a22ec46288d3173e26b41a887f90bde361a81ec3cf20ce40f452b837905b63e9416e899d0332066c02e8a8320d226845cf87f70ff23f447dd8f34a0d329d41bc83491de2361c38185150c22186c42b8e031e6a299c3fc8575136a26cc43388d506a21a4c07586bf107219bc542503d94ea0de430a8d87134e268445f8b9f05ba26743fc806b150640f479a506794ea2a245e183791b0e1edc4c8898f11aa2e7c1a885ef0ff124ae23f892aa0cb2a2459a8a8917860de47d28a891fba29d41e883d306923bc46c385150c362bb442d8ac512d619143898743184d418e09680e0a0c331ec3fc4f539ea62a3282fc141009203ba82ec27704593d4e7a985eb0a6a27a41e7830710c30de482b8a89171e269c4d088bf11a62e7c16e83510fee1fe460b810f008a410c0a28860971f0de46c387d50a2a2e3c3108113023a0d4449dc2dd117e235a310c621108224ea82bcbc306f2361c3ea905720b7047482ccb3505b9415e28a8621127a3f2c0135055861226f2829c183048608b2828c0430af216d2827c4670d314136233859ca0970b6c7d2904983362b8a823c579009216d2822c4610b3940ce7d282dd108201147fdc88501dd3f2e59a8fca9ea72a3429a8379079e27a481c903300623d4c18c831f146227347af8a670ada192c7fd87f89ea70de482287f9136a26cc45f8c6d17da235416e899d1b0e0d440358585150605044e685b51ea6299a822c379028a192c1a88a6711ae22fc16e899d00d62a0c81ecf53139940ce81c89e90bd640f41838379208640cc3fb504386f21d143a48279150e2a141a786c511ae236445f89ad05b626743ea81991b162a0a81ec9e90bd640f27fdc9b51366219c5f688d51b0e1f541a7861d0c3e062c1238ffaa07b0c1c81e5041934e268445f886711a60d441a7818b045a00840d080ef207f0194170503d86f240ec60b9033936a26cc45f8bed11aa3fac7d28d8706a21874819887f10a540ee1bc885910be221481d8d870faa187430f8853171f3e941238b8f117540ee4d389a1117e234c8198350a07327a41bc8a8906423b844c8898f17da23545cf87d5069e1fdc38190378456372a81ac06d05c140ce7f582dd00ca03ba583c573160d40c64b088649a8f19a46a3502f8dae)) (q (ReplayFast.packedGroup 6 0x3e1a33bcbad125e19dc2c5467d85be19f42c95163834a345e68b87b4a2c305840ad8368a2bf057406b515d9f8a22440d44d9b8cd2074c17c88c9119a2544602890912c219fc0fb84b90d4a1c0c14b85571b35456e0508178a2b319ac3368832a2af08941148283058d43360d2844f16c20b7c3d690cca2ab175c8a9c33d0f91454615281f2a29f0a948a6c1d303e5452e667803b0941452639e8e34a28f1eb42c751458cd619b45714ee39dc60b728a1c9a70fa945061528982a27f11fc435888719f544f646a913b8c12038c7174d218ada01ac6908d2ca2230c6c1b69110a273038406e815102f144de38d86f8a073138c81c84e6a26b24bc4948d2ca267113c0d28954a2631b2c24f512f87be44b640d880ca257354c4d051298eca3c52893c54b0c1944960ac83e8a24705540bc51218e4a1c8c017487d83a619bc17e809710710fde0e9809508fe004c67d892d1262301443e88d103ee02dc1fb82fea23f12042418ac6a23b0eac1d6802e96c71fa43f383ab075a2d8a88dc7e90fce1a4c0998c86a2331fa43f587291c41445e293802ea22b01cc007511381f21832888c56d00d6248c2c7510f886a129a886c9530cfd442e49788c896172c2c4645107947a0ee451350cb8cd231cc6fa81d3129e0e0c5b28add0d4a0bf417c814711c53b0e51e89f51bbb0dcc7a74d618ef62e643da4ae1837a1a4a4bcc3c51bb22b3a4bbc7d50fa60e1c1c2850d217d256e227856f11f3432c33f48e1833e2b8245bc3890e221f52229c66d125d109638286690e7a22dc3fb895b084a1a8c6328ddd12ba3524288895117da25ec5af87d50efa047c127885b07ea22e447082a718e60f3c1c644258e7a22dc3fa86690e0a25dc29d8d6112f625e44a98d4917da2d7c33f8c3f0fa6109422988ff090a16ac43344538a22060447c883508a615cc4334d618e7a22dc3fa853b12ee1fdc4ad814b0cd21c143bd885f1226358433f8b2113521f4c286855c9ac314ec285855c916f1cf43348705136a26cc4db89531a922fb44be8b5f0cfe30fc6b087d30faa1df412781810a2209bc08f8aed10b622dc44b82a7159e06a24bbc73d0cd21c144bb87f5136a26dc4a9897d1d8619fa4bbd1070e7a19a4382897b12f225dc4a98bed173e2d7c33f87d30faa1fdc127844d023e256c884caed21f9441e39e86690e0a1dec3be855b095619fc4a78b21173e26a43fb87d30faa256c87e811f04962bb24adc73d0e0a09ec1388c3f12b61df2882cadd1aa60bec17c866f0122440e0498ac897630de430a82dd17621632880c81b1ebd43fe0ab80a4a1fb14ec87dc14b158943e617d827b05f943de2bb84770b6d43d602f82dca1e7118c6e850f18c8a314a877c7510d6943b62e3854f18b543ae2a88c5aa1d3190453450e78ade17da872c2bf0f4d438e829834e916301ac6cc88b105b936be3a1847b1b5d121e24385b6a1c306140d54c2f8ada30bc2da4d8b8332362a86fc06510714376382877aa1b71454848c85b2121436630c861b1ee9435e4d088f30be9435646c89aca1a72ee443550d1853a0fe266ec31b19b921a625f843508d91936434864ca19f10e42a4849ea167352463690b2a19b2ec42c750cb96422192864c3d1218f1d143fb4bfb8e6a2fea862c13b02d9430e22584b2a183214400b50bf8aba009c48b4aeb95d6214a85ec4510e0e3d9a85dc0070ce542e63da9001131d42de1b68fa6a16b261c53b5033a066280a859c47f21631a8c3d685b2a15f1b143e550ad8e161f4a855c37d0fad42a61bd90a78e1a1f526b0cc3f0e0a35845af50a5887a3492851c2510fa942761bd87d4a12f1c1c3c15089879e2e92842c671039a1a92834c59d208710dc28c846ca07f182481dd0830b4940d623f84b2a0670d2c5464ea39d461a5c349878b0da62af423550098ade162a7f5c477212d3e962338dd18b9a16725c7c669153d24ee2e885a090c309c40fb48378c4e168229ac5cd0b410d2e29a834b13d220dc54583791ba2209451883bf0632218452b893b0ff2305c3fb904320762e3c4d389a1135a22fc469884d1fd60d441fd8145181b42140b54b8f86320de46c387d50c2a1c0c804898716d22a0c0cc8f8492770c641bc89b5136626ec45f8bed11aa21347f58d8706a20fec30a861d027240ca430c319077e0de42c08b8f0c7a21842f58f350b9e170c49d84751b0e269c4d688bf120e21344c382dd16d20fe4541805d03e2168c21e8467096a29125c7c58106320efc1bc87f9181a26d44d98a83117e2fb416e8b691f4a2e3c02e8199033617ac8344dd18a6a0d2c41b8a8b06f227a44158a87079e422452b90a30ff2305c3fb87452076273419d8dd1134e268445f88d306a2051456290350bd615bc79a88670bae40fc5418fd10f95374639d83790faa1c0c3828a830df63f446e8503b86f20c7c84e88bb118a234c4d683511b0e051430a903aa147295c1bc89b5136622fc5f688d51b0e1f541a8834f20e2185430e861f0e061c141158a751082216c541888511662b9c37f84f9213e066417080650b0a03bc43380310317062c1165089860e42242c0837910c217ac79a85cf127642546c3493b8c2217bc701835100ba24ea850c8bf05b942262c083790ff226d44d988bf17da23546c387d520e20d441a787030e161c14089862110ae216c0138a8310a603ac2f8886f1166) (ReplayFast.packedGroup 6 0x4cc61ef880aa65f205c62a532d8e0a1f4a995c00d08e14ca645d8add05f14c9e33681810d0125d64ba874e99431d6465053258e921fdc13d9314a64710f433f4da39b461f5a990c991263f19a44a8867ea63b002c043531b9a961ff2749ce930b154c666ba87f6a62f177485753158cd21a92989c18d03854c4619387b4a61f1c24429530d878a19a40e9895f0d4935f618681a5070635f45674e4f8452393c113530b88721282984c71b0fcd4c1e3818b28a60b04641fd5303a16626d2980c5750c82339297fc61b0c322bb2774c4611dd14bf63fc92fb828e16d2422c84512514be62b68c88a5ef0e1c97ac61f0fad4bce30e844b0b154bc68e68c70a5df0c4417f524f853a493a976c70d05461df2975cac90d4d08563488697042a1bb2974c6bf0f8d4b9e8b38454a5cb1d1475c52e384e60fea970c843128e193a816c53f205930466348b9f18214b7e1e387490fed319e009832518cd4a8e4da89b3123e2fb4951858a991b10f46464c499892477a96ec61520114b6e1b987d4a5b30e141fc52d78a6214fc3bd52d5878a2c7a969c5010c0d4b4622792caa59f09341fc52cd8e061ddc3f6836b07f14b2e3d98b370d054b26437806ea58f0de416e52c58aea24ba961c1e9043d34c669887b2a58301dc2f352bf87060b7295ec56f19114ade38292b6a57718543e952b98202183295bc67f164226a43e952b5860e37d2959c92f11922c7a958c5751eae481a957c19503c94ab63088ce0992f22f464b52ab88ea331a954c33701bd4a9e21e8690a54b072435c52a3887a32343e952a181be038402880a8a53f020c2d0529d89ca443c273529b894e10e437c52998e46117c37c855108754a5e16087a2a4c31b0c93052958262330c805c00b0111260e1dc898320160d3a949c23d0dfd25d64218974a52308ec3b586faa18f09c4863528f8d9a2eaa946c7d30fae1c2c1be8852a1632d9463490b0a5170ccc19a801a9373006c27048f591ea26e2944c65501fa1822943c5cf0b394a162948133005d3f062bd8fc0a5070e743f452818fd61f9c1cf8c4ca4ff15bc55f43ad95b20eb43f5527d8d9249ee0f086b4a4f31c3c6875277904a49dc20d8171005d49de41282bf083149d640b92738ede0f84405527190362fe2937cddb171249b60af80a4a4d7208c16087aaa4d30b3c933c2d1001d09ce3fb8c1723f609cc562526594763854512526385a20b3c00782cd1e2a147421b84390d661aec0f28baf24c31b2439c525f8cf20b6a645c3cf15a60be439d8c8aa24f449c304525d860a0be292dc12f010d496692a82f905f6074c04a89d0a4af276c5038a0913f23d3c4fb5255963a29aa929c4d319852ba62278ae8a4a31f0c10f524f85462bba926ca03246a2a22925c133024e0da2865c30721954926293846ca48f19043fa52458bb60362921c5190a0545e612c9178a4830494081523f99221fe291ec257047d48ee2278c88a47304a420e5237825a05da91ac30b17a143ee29890fa9b5b15b46d65233830e076a918c3830fb92386228844911c148be3a886b6a45b16dc29d85b4a457074413e86a4a453067c16f5227812a02ca912c06b1769488e36f87cc9897312c5b452218ece45aa90fc81510152ed62278bb5219948761bf81a705c5486e32a85c4829b03a41de814ca4330db46fa52178c8e1fe290ac7531015484e30a8c88a423106c20b879f104d48362ba920ca41f110c3358682a41b19042da520b90a20052904c3c915dd481e32087f8a40b206c3e3520390421f1a900c60723ff154c37c51fd8ed2195c40851fb827a04fc3fc51f9850a0b1a8fbc8110f1620328fac2a5070638d28f9c3f90faa47c65f688eaa3db09ec8f651ef83020b6a8f6c26f07f147ae2b9892ea3d314bc2af51e780862b8a8f2c44115c5451e227914719cd478e30a87d6a3c3207c61a51df8ade18542c64fa386fe3e8a8eec37f05b609241fc51db8ea620ba8ecc5d10b45475e36486b4a3ab22540d551d38a761a8a8e8c8eb17da337a8e7c23b0e010fbe14983eea39b0e0c1e28305136a26ec45f88cb109a0b6c17c81ed83da4722830c6150c82418466f51cb8c8235428e4c38307f1471e0548f0102ba20328e2c3050786026417d5049834241227f4c3811fd1470e324847b0b6534c66988ce499eb0c141dc8cf4a3831b343e551bf8ff2305c32651bd8dbe0cfa491c06b124633aa8ddc7050fb934ae2b78ceb0c8234aa43bc0b510ee0bf28dcc1d308fe3a3a8dbc8250dba1f328dad021158946ce0f286b4a363079435d51af8a7217f28d6c8230fd146ae1eb82fb02921fe28d4c70f1ece469e28887d2a34b011407650a78712429a8d1c3d701260bea8d0c44d0a1a12ca8cfcd310b6d467631385a491bf0e3c42088dea337233c4438d2ca33311fc8cbc6691a79465630e87d2a327072c116519191a20bf28c7c575157d463638187dc871b210446f838ca317196430351899aa6263a605c1d3062a302c3da5187850e0b128c2c3b70c7a2042458c3231161460e2b7858c822f0ffc08b83f8a303142c2868d24a2ff45f41fd8119022a346a8bec11f0236346a8bdc5d50b8945e61ad823ea2ef0a7474e877c9b5f19246d7517583c20ad414a517386f2268a8b8cda30fa945be0d3837f05b545b61ea8e9d0fed45ae11d86faa2d30f1417c516797da19dc3e951658ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x2032807cc0706a218448075491826202228f4c4b523d212e2a47c227044a09741634c218ed2204205ac32900261eec61080b4970b0ca40098b84a91b1b3c35b548b9e62172aa44c757056e1e9244cc18104ea090c44c5487832a06441115485859e003a12dc5291042521420e8419025a0cec017825b1c8a0da2a42c52904c200bc92582810e360b12744c3390832106c15d8e88a1874604861548387c6202a8cfc56d233e1ecaa40c6150bf551fe3cf879104d1445e7019287025e445aa3ec6090c0e03e48f3c4f9005d22660ed8899035541f61e2869f0cde479a126c38311da269c4da91c907f62b3c66f824d04e6046483e547b9196219c3378da6a8f31c04a3bc9492031320e6408c830bbe1ba2a3ac3f918620b6aa39c8251c0d51c62e785c2a8df0c5c18889c2a8c7335ca3191eea8db176436e8deca3df1fa43f3862f2239479e1c183050fee26d44d989bb117e232c5f6884d05f20bec66f8acf23ba0b748f7811d0a2a479aa35c6cb240551a60d88694a8cf1c8c35f8f3b0d6a03940c98700a8cb1fac3f394638e624472601c9870cd2300a7a2c6b51e8a1ae2a30c8211e794bfe0db8696a1b326444c78bed173e432497f90d90e8619143fa50d987a642a486c885f25194bfe4c78b9f219226445f690a90ff2305c323885f158a4bfc9464b9187722e42a2fc239007d517640b8f3ca8b719844085459863a2cd659a8cf0a8af1dbc4054395872a0e4c01754558fda514e1cf9451873a00baa26c815289a335c1ce8e20a89f08f4007544d902a4a02a25c7f7182e3362967c253259d512618681cb22d1511e1b29400a88b1d543ab803ea88701dc99f544184a60e32a1fc56d157d50f62b88573159150ee0d38b5f04a60b6aa1cca7f240e2aaaa1bc71b0df950d63148625005d50ce0419431825a1682a17c31d157d50b613181c6a8570c6c87a54298cb200faa13c5270a521692a12caa5078a28daa11cadd05f950860e98a8497230c445c887b4a83f099c13282f4a83b47c496d541b80fe0cb477f541995620ee45c8541795b21beaa0ac54d2827183c5cb86072823049c9d14c2b80a202921fac30703a619a40d28683129e25645b28add1152231498a86a705f20bf491581f305b60b7c29e814704960fd408d885f1855503e35c86b3281b0a440f2540b80160024238802d038d50266a59314a6371cf498d8c3ea80f189430654058dfe1be4146823ea8070ee41888da6a8030a2c11f53ff8c5618b488e8ea6875b0eb43f353fd90421a129fdc25315d94fe63958c5722354136233904d0d221a54779852904ca00ba911c339104a488a072c5490872140a031c6cd0d69013e576883500c603940274b778d9e2dda9fbc2d3001d4fd63b78810a747055c9d153f38cd2339a9f8c16127cd4fbe35e86b4a7db113c25953eb8922170a9bfc6e126fd4fa603b809f01b54f9e0ac86089133226444853e583a6075c0d453e3870a0a8c1fc53e18ab611342594b91933621344c78add132223545f68373180e4b6c85482f906a20d3c28a811310a647b40c38b90a34b17ec2fa814523494f7e3af8808a7bb08ac13453db87c637fa9ecc0a3001d086610c801aa7af150481e53d593662b4a9e9c095137d4f461e78300a79f40cc4fb53cd8fa631ec63853cb884a28229e4c255058524160098904a78f174c91e53c59b6a31ec96d53c383be08929e0c92f13661ffa9dfd2db277b31ec82b53bb97da4b6a29ccb9f11e61fe43fa85f504fe14e466c53b98a02127a632c47f18c94ede2b68cdaa76b0c1468453b3a2561f4a865ca21143a27748658a1ea76328740d289dca75f27e44fb837324ad4eb60ae83e8a757183c303812702054ea6014863aa74f28843828a1ca74b01ac9ad53a380ae040a9c1c80d270620229d0c6690cfd4e7e52b861514e94e7614b8220a7374e643078607024e148431d53998a82145c2b453978766183c3039395824e149431d5393814217129c8c17902f604a400c80dca71f15b469e87af090612044688da6a16f261c61890b6a71b0f8c1f38a3b06da28929c5c65b27131da440453878ed6202a585cb0b163d4e1625384e309ca147c238538382ba2d4a9c0c01904514dfe00c8226a6fb0a4401f537b8e0a1d4c53652d583d64de25d8c56f17610d2e16c834aa03f0c3c96a46378d7e407a319c633005618da9bcc7f120650fde18683f69d471c64751434b8fe20d2a94cc4ef253125e61828978a2c70c848b14d218612348280fd081203d486618c92189f470c647d14f178aa63c5a93ec75d24f94c2e3b186ba8317091c0c550198512406291ec549261545e60cb9178831f063c91e50ff80ae43fa9bbc3191dc93296652803ea6eb0e5c3f553738c7a3c229b8c4670b494dbe1e782f8a6db0e0c9b5c30505b54da65d68d24a6cf0c2c16e536580be0b7a9b1c693033248d29b0cc810bc54d7e0048086a6bb1b445bd535b86f23b8a9acc06b06120b729abc37322814d561848d56a6a70de43ea5351878a49729a7c5af1a594d360c681e4a6971aa49a4d19112c93e064128f80a68f206c7b2534587063b8a9a1c18f038530ce61984dea683010c0384d4586f21f544d388471a894cfe2ed85a0a67b017417a533b847a1bea749cbad12a23a4a99cc3310bb6020c75b5337909a4502865c70521954cd61fd840104e20aa2999c753103a) (ReplayFast.packedGroup 6 0x573653092f914e1567e01d959eab970e84a7655c98526202281aca45206a2a12ae3d5812b8b40ccae1ca152a463222adfca391f06282aadcca1514c60d2c4fe55a9902e32c2acac3512b232354a844bc7978e3492aa4d50d2a9217fcaa0816107e205845865549aa1a10f4ac895950c4e50d422c95492b7256fc37186cb2b5200ec01c959b1fe6003c168953cab7f189ca1a8611076e56a401d80392b7e003c16895c30d9e569aae1d5c30f6656865498a9b0cd25682ae1ca8b131e2e7c4c88bed0fa655349d38ee7154956fe7f987710d9e0b3cad34ed1846a3b4401f55b98dc256d693495a7a066286aaa4d50d2b22565422c859b099e135c26995a70a4a21a4aa495b907c60f8457895b4ab7356e437186cb2b7e0a4c40183e9275a1f240a980d924d20cfaadfd4350c4e18441db8ff3001e0b4437d822b2b7e289451d8a0d2b830db4ad255bfa75e432c1bc95bd9b0e43541a755bbaa8a0fa2adcc6270c220edc417880905260fa49d6815301b249a4ad1ca8b143656dc3eb95a317da542450555b786f20dcc4fc55b59d7a00faad9c669256d5526a869591099e135c26995a70a4a18443a98abd08e2166c31394351fe6552440e90e4aa931d4c5a386c70dc20edcaa283e9275a054c06c800f05a256bcaa495b0ab5f3cfc77e8a38aa9356ac4d38a852b5e1ed4aa4898f15ba2c7c92a55b1953a2a9c83589f2ab5f288c6038a38ab5b28746038a32ab57232c42387b513e22c7454d55918a4a5642ad3d50d0a4a21a4ad586530b86134cad355abaa1a56ac0b085ff2a820fc2ad5d50d0a4a21a4ad384d30b920574ad4d54507e1569e2928473208618a42ca95a6ab23410cac8846cab4f17249d1860eab4b289451d8a9d15463d3c4f955a38f6626445f687d7151556865498aa7256e2a82acfc03d07e156764108f5eab33296497c8a9292af255c5908bb9132e565e3d98a5f1a4a29baacaccb70766564600595898c1e54fe093815902055436a8695952a7e5514ac8846127e2565cac4800eab2354fcaa295952a1a56440b095892b32116c0075599ab220584aa295832b39550e39e8ba2aa7f54fc9f895952b225514ac4950d2a8611640075543a086550aacbcb23001d563e591958eaa7f5654a8683b32a7e4ae4acb95992b3b395c37c559b8dba1b2c3b8559985262af400755978c160d9437f5595aa8a5434ac8959382c23c5c01f5591aa8a4f9e9f38ed39da600faac5d5832b1611aaac7d2d3001d563630386092086557ca9b555d95262aa4553955d1535562e0169404ab1300fc2a592b8ab0f172c2e185d721fd56162b58554ab07146421b846aab03288c554834b1415495692a89e4aaff0d44511557daa46285c69689c0aaf70db41a85579a066289aabbc03d07d14ec69d889f6aaeb0c2c507557380fa003aab8c4bf2ad955be510935b141155b621a849eaad755a43d387bd105155a6267851f0acd559e0e28268a3631b348d85565955e0c1451c5563862228aaab0c8230f4d557e029953aaabb1094550555b99225532aacca3307062812aabc1b304d146e654c89ef1496274c8dc8a6caaab16f424f555387ce00faaa8d46f0f695436a869545007e0584aa293e7007d553e8198f39144555367e787f6aa971cf45425549a0d626f2aa3ca23142a22c44e0554585260a2c37d5543a9461be2aa0c2930df154fe0b081590c1554f6a9c9033144e287450f8425144154ee0918102aa1b00eca86803d15ae0fc2a9cd033144954de26985a0aa6b2a8454c8a4b14da212623f8848aa67065435d553193da287c51a8f83140d54be06e80df02520232a96c56d14cd54ae52e856d14d954a6a1089e8aa4f29745048c0913a554965df87ecaa47285c2b68a14aa43134ca8fc4bf0b8554764da87f8aa3726d4a8cc8472a2f1ecc5445515a5962a52a89c2c310521e9aa88ca95153a27cc1fa8a0caa1f2a6423f8a4aaa1b13fc949550b8fda1f9c1cb882caa1323244c887b313aa3aec5375507959e28c2a82c51f08d5540e1669082aa0314343105105a20a354c1ea8fd8a9ff094c57754fd8caa00faa7dc02f09f23c62a7cc15700ae02a2a7bc6291c0553d654e861514f153ce0708ed9003d53c60d2831903e92e365c69314a9df0f2c1e68ac4a9db06f419582f4a9d70b043648226a9d30eac39987e8a69f24a4464934ea9cf169402e9058a9cb189ca71c7210fcd53863d387a10502095436a82c2a9bf34942c5856f14c9537622b84e129b7145c21d53c3835e4f0aa6cc31d17862b42a6bc6b30d761b0c0f254d58146172aa69c7631871534636194cf83622d52a66c2d1059e52a2646c97d12121dec64684b2a9971744a6280830b421494710911d299306e417a54c78ba24a7aa62c08323b1530e36186b49ed3039c7b44fa7864e3e9aa46c495291953061d984e0a97f2054a3154bd804e25b438b54bb8d824132a5cc37926a652de86a8350a96b17348264b8b97161fac1d48bfaa43f1d8490f53eb8b9a4faa99ac8b9266952ce2d18ef3010d52c615a821ea95f00fc24b948aa3af1d648eb54ad8a021be2a55c06b1dc52ec60358a11176228eaa54c49b001d529e24d86baa94b13a42fa54a38aa605845a440b982d202e2a50c7670eca00faa4fc75b0eba00faa4ec7a90f420984161549b912a215aa4cc5012809525e1528e34a92b127401f5493905e)) (q (ReplayFast.packedGroup 6 0x1684b269651805e593ead1803ea6cf4d9c502564d80f600fc3b59645ac46003ab18ccb708e20ecc015802d2c61104e1a3954f2c7a104c372939708c6134cb23861124d25574b228a8aac9728945698aaaac9300e43b89512ac8f181c27f85a12b1a583c954c0390ee1104e1a3954f2c7a1b949cb84d7043a10f495486110c52104ca1a56458f6626445f6963f1dce33b450e563f9442361c50455a38ed6568611886faaa2b03f40074413901a20bc15d88110ed6568493496452b46003c02c805b03d2058c209821f03321ecc4c8895117da58fca8a8a950cd22a72b1fd63f143a3b9c548563fa5961a1c334963eac8b0aec0cb81ad032a09a4206821eac871c149a952a98c12553cb1e83470dca134c9cb84d7043a1684954958cac832e44519563f8e0a2a62954c157029e49a44069083255220bab1ec6cf1d7e58dc821846d2bf21be4a03876702b600faaa7c347043a10f437786e7097e553cb1dd63b1cbd553e934954eac773afc73c865910024c2c77c86faaa9f553ca9c903313224e9c50e93b112a21a1ab1ccebf0b86195401f94a10df61aec1189018ac6f3afc65b8471076600b437f8f7928be5012b1ac67f2c672b049a956298ede078435d5621884a28da674cc911e110d1e1a395f11a265884aef86e10a3211bcafc860d1ef21fb45f9863d01c60daca2286fd045658a450d83cf1e1233a41a95629944e2aa451e87b30772264446a834cac4358541a395f11a264c243f6878b2c52118cb02d11d2b4d2cde1e28a10868f10f4b0283470a4a11b4aef86c724d22cdab0dc2570df50d1e1a39605087a58847bc84f90766410caef84d30d8e586c3c686f7166e1684aabc08500fa0e840179557001d586eb108f7920861b1c26984f92bbe0eccb02843d0b42586c59bd033144628744ee93b113ee287c1908b36ac435884aef86e1005600b428c95f92c6318347868009280958be7848a1aac5b289c5558a0f2c570de41aa56278b8e5896028800eac47517c37d4347ac0a10f41a3852508da577c36392692c4555ae11a86fe868f58141a395df0dc200ac016851908de57e430696171ef23c3400494450dfa08fc2d0803d056e55aaa89c0f301fa58621a3d6052c2a135c26996212a261cec7bc83b30b420d1cb12863d24d2589ab12c6090246014c9d1814f01be49a40435513ac42585436384cf09a65814a8984632c4a1682a89c03908e200b4a895621a88a5854269962908c61684b0b84ff2c4158a61d986f8ac4f40cc5118a271e7e309ab12c43d2c36588e8198a23143a4ec450f8f3f166f1ed459b8b92ac431beca2f961d2c3f08c401f561dac0e00bab0dc08500fa5866b06802eac2f181cb00860cac2b410c37587510df15816b02852510d211b42678ebd0ea632dca1a96130cb217fc799803eac2708748fb5611877228e29e4c7a705024f22b07c609155a014cb06cff3001d5816b0284d3043a1d4c4058f030df60ecc0cb85a12c1701540075609aae61682b03c07b001d58163a990430df1580e5388a9d19ca293ab00c15b2abd57fe1e78a249cc703841688e6301b957f61e78e2f15a646ac8388c1706fa3a7457755fb943a0efc51955f9a08611b4afbc5250c0d57d651283bf147557ce0d28a0cabe3189c65b55ef85721e9aad8ca25154e27cc51d8315077256c2af6c3b91465577646582f8abb75774a384e578da21b74236421d843a395caed55eb85160a1413455e98c1e049c31d4e57886e1bfcaa28abd06ca183c0b08e56961b0f9458655e786162812af2c2370dfd578e5318bc714e557862aa803e9b1f2a5c5528d8f1555577e36a86e108d95776328803eabb72bf410e4ebd8cae1da475e55d98202003aadec2372b4b1d4c37d55938ca6170aaa4d545046e1bec37f84ff0ee1547e949800eaa1b2c041ce90248593194ca8f421daa1a5524aa2821d2b260b2436c95b4ab270034ac9958885930874aa282c902c20fc29c6c5ff0df2154c3b852538b2a494a164c21d2a925514a868611076e0b2423385950c4e50d41f5959f07e205740a992692b4e1b0c36a82bb09421dc441385c90df64e3412c8421066e54245f695a5136a211c3d995bf154d5696ad2954d144d56966c38a8aa71b283caad8a0a8593184421e8cc324a612fc36d83f102ba172493495c6843b5524aa2868d2a1a149430895d32b12087436886bf0db2427c3148627286a49a4aec83b707d20ec416482690456575c50d95bd271a5692aded5b72b79575e9d78a0cabab47c43eb55d38bfe201c37c55bf9446361c5054ed185ea0b44044421daa1a562476895492a8a1844adf84670c52166c2ca8627286a574caea95d7043a57661f195a39b9e573a10ec3b707d24eb4ad1815301b2087406d55d7aa8a543430883b70dda007c3a986f90df613fc12a95690f4e2074ad18341275a0372aeacebf0d861d8cab892af0d75574ea86958924d156fe76895492a1a330c92984d70d821b6c36992692a8a149430895bf07c656a431d81272b9f183c27f803eab7f0edc21e834107d24eb40a980df2b5e56ac47695bf142a278c52e8a2b1f0627f2adfd5af2b5623b454395cf1e72288cadf89f0aba30c548354ed1aa8a5434ac4951f0b2a50d42e2815d00b23b44007558980161404ac4551f9986494ca8f4cb1904232c2ae7c991131e2eb456e8d2524a9565e48f88472b2d) (ReplayFast.packedGroup 6 0x47fa99bca8d266e556a7ffcfff146d565642483472d0a57f436086c31d7e58b42349594ac5b560c7bc9666abfb5a1442483470d1a58ec3768d8f08d257f4544863d07420dac2f587b31322263c5f688d5173e5a342d096710df608ac12c802f02165a24b2c9575079b289c5528aab141e58b41e6804520b15a26b458c272d12289c5528aab2c5a01141e656718c7a1cec78285532ce217443b8937d003a0ad410f83032d015a361b5805d025e0ed412c86fb0e765a24b45c7f52ae95a266139059141d57f6303860909fe5924b44558babfa286a6c7d58308d6562c37c86ff171e00ac0048d8f00761dc2b1dd685109258ec1a35689824a373a4c1c2a513055a1e513968315495a1693483b0ad072e4451e5613944627c454d961315415a066138a8cace300ecb2486550c1158ee36d84652b2b0e84ad35571951a1ecc518898f173e55c4aa68327077e2772ab8c7bb131e2e7caa6933794620efc50d4849868e21243f6836b0fce344cad4868d043a17ac56b95950cb2194c40095712c461be437d963b0a3208ac4738259223a00bc80c800f021604bc095804100b24cdc23586ed0b0259c40558a89155e1eecb40807120b2280ab40c99111aa21b443f8a1b06aa56461a7814301dd4cde26984d708ce1b6c06c92572cba4cdcac8834eab2b2b5c1a388490fda0dac68995a90cea08743048e5f0c0e038c0928519274600bc88e82412b4600fc0a780fd001e05fcaca86ed03d62a2455787bb1436264445e88d5155e280c16d81ab112259de455905cace300741a1821eab2b038c26984d708ce1b6ca908e7724ae0364aa39595266f58e4b0793372cbf27c454d96139e9e28e299bcfbd1162266c4de9337138554d65358d2d13a10d364c888d5143628c41dc834ca49b295c5338a031812273282ec35520ba0d428c5c0f3005d212642486590c1203f4007817f01e6462c28c802f043a0d1ca9a95130dee055c0a780e31cbe1a3433a880d24d2584c23386ed03d605fc120882f057609a41b58a890f66264446a8a1b06aa0d4413b822d115e22540d5924cac27146401782410c12038c21e95832cbe023426984d70db60364b3b8a891e723cdc4c88bed11aa584cb37ca0306f2286ab09d65d06aa0d444d187d704ee08b428a88b310b6187c52b55358cb2584a7fdc03f01ee3c7ead1802e9df30e0c5084eef8ea6203a424cf1f1dde2b5c1a3846708d21a3410e843d0bd65774417966f0ca62004ab896230df21becb1d860504561bb4007804100aa00fc77c85a12b460a042f3802f066e042c0ba821f026a00441b595351ff62a9c54e8a711092293a7fdca890f6626445f688d514360f3685487d50fae0d541a78515079a21047fd566f95ae59c2aeec80d2cde202a78fc3470ea61bec1158eef15ae588c23386d5003e1af4346821d23ee3924405863d103a003c020805505a2016401f85a10682568c2f395b101ae3c7c0b2810b2d02288c4f88a9b1472282c18681d3077233d4aee88ecad033ce479f8991131e2fb445e88d515ba31a4b398a1b1e7e56dc4d187d7069e14541dc89f913be28a47f5904a9d5b0494756567f840a105ab3ec34101ad59eea428340acf311fc6825673942e28b41dc9254acd7296c5298ce5147d48e60979238aca3588cb28966381ee003a777c34715ae599c23286db09ae134cb31965f087a17acb35882f2ce618f440096230df21bec00786050456010402a803f05a20164ad1802f2a4e3bbcb3bcaa714c229c450689d70ada59d6035891c9ddf3bbc544552782ea0362777c10b1e723cdc4c8898f175a2fb446a8c692cea04d40ba957d1dde549ab3ac10b06d604ac06c957d2a4f0d541a789a30fae050c077851514ce2214a9390a9108159ce56b821d2ce359a4408566b843a202cb35966f8ed62c3ab36ca2313e22a6c5508ddd147150665438a1b283228c2b35cad7043a203cb34c76b007d599eac19665971e00fab31c6d30ea6588cac556618832107419b8e44acbf194c30395212b055976aa389f6acb74b2c33f87092c7b526c0d4560f877228da9e9c91d023a32228c4d1890f65104e01f8f1d001d0d1e20995f1068e4f4c7bc84f90fda2efc3f3882d082657c49e98f790766410c269883700ba13e43f6836b09ae2efc88e8869026e087432c963b2b261824b07814f02ae03f4841873b001e280c06f817f060641645118a93153629bc51c866905ba230445d896115ba1a9435193b503b258de04b911eac63263caa853d3882657c41a3821d2c6e1b9426996310fda118c41b87e72b1a0daca92911d00ba557c097882d075e449c329880104be0964b1193d31446282c0078a392aca510c1dc82dd117a54229e9c00f288600fca3782950f7607244c8898f117a2b74a3782dd05fa4f4c4ff5631abe20eccb188606ac730ee45155637882657c41a3821d1d7e58dcb1e86ef2b1a134c25f96392c76199aaaeca832a9f19a45424d8f8206517c2a9860a971f1be414686fe899f2b4c50e4413868e10f4aa7963d082618f4267955d0f6626444c78d8f12a22e7c5c79659acae1cf47848a20acaf3c2450f4d8f9322263c4a88b9f0fea2e3e54b8b8f1b1d593637e803d047d133e1a3954f2c7a1b9420984bf099e3af4b1886592c9a50d4b2ac5ff007e594e3b58f32ac9b0d1caa7963d0dca134c25f84cf1d7a104c32c963108c6))) (q (q (ReplayFast.packedGroup 6 0x5dc5d495b52be21f9c3de87ed223a14642379617106d11be5d495b52be205dc3f6911d0a320d14b47846e975356d40bb8ba902ee4804ada83452c8e1b7472b9043005600b429296810b9e181c3068f791e1a199c004803d0eaa5a4a331c03d0cc5591e0bb92012b6a0d14b23904308da00ac01685252c995a5605d8416ac9b5a042e786070c1a3de47828f0d0cce0024b265693847e1bf2b40d6170b41591eada834502ee1b8ca9e96812402118c0bb832f07420b44b23859b286a0bd40d9800ead0305dc37183452b6a54f41a281772b6a591c30886e315825a4c21e9680ad272a7454a8aa313e628ec986c73d26195a065608a85150e5a042128a1cac8f480423184d30b420214017807d097e56d41a296472d260b3cb135693801e3c147f94ac195822aaab48cb1f1aca2322b47c6cb0dba32dab44d3b513bd5a0e50d834b1412281c4ed89bf03a61cf418983cf1a9f353c56955b582ee1b641a295b49d8735544ed4d77861a354265bcb8f1b3e35da560ca27153e3b0c552434582ee2b041a286bf17531b2cb474ac182ee204c6fb87e70fd2149465b8b0104c6427a1a2c21d02ee48041a28ba92d122b02b1ad0cb13ed56ce0d28c4aa6ef59a44054ba9a08611b4afc85250cb2195cb0b803f0b421dac3de880a95830d140bb9269087a1b8c5608a25152a5a0c54e4ac182ee1b8c10e9201068a5a44934843d175218449bb8a1d2762287c51093a713ee28446098ac124614dde7c789a7117e31d4ad98a9113de28dc4c38a0898eb2a3c4f68a35130e281a5d4c6e309a65a44934843d0b4201745d48a1d13ba4ec450f8a2113ee28446098383063231d25d4cba915322a3c4f68a3526ee281a5d4d635152227bc51b8ba9141158d6aeb968d0cd21c14b1a5691903247dc5e4c80b0cb2195c5e4568fa08611b4015852505915a06ad989ef2d0228daad9d5b32d1b27ac6ee8a32ad170b3cab9434582ee08741a29689903657721a2c1770da21b649348344ad0b0ee451a4345868a286a929c8bb15ba385a900d253196e11c41d99200ad0727cc51d8a0d175319a40d28ba9130d57067c78a8aa4a705dc36b8cc32b061a3484f920180560b221a2ca85068a2a1a1a3d5c114750d1654589e9146256dc7a742c98c1a3de46e74177868e1a340bb9253068a189c66184bf0d821b6c36982c9240256045508aa915361cf43138a5f13e2288c5808611087a2d8c1d5882d03a60f3c5698ead136a4e3448f88cb0602023c69285c914dd48063138611087a49a4abc95952b7240cc4ee8a1f0e7a32243d68c0a9b1f17fcb3242c9868e05dc1a2862719861b6c3608611087a56a41648d8f14462a6c4f88a5f147229bc70b93691191363ead486270c22570c3d9898f15ba49a479f967325f2296c4f1963920d52d0e4268f82868b363c1a383451685363e1a38b4302ee1b04661821d1cbe1d8c4ca4b439b1e0d1c9008b42ad03301c4d3967b9196385a9ded3bd180d59c64c8966797da3e3a5a1cb43151157166038c7b1b692d0e6c781770a4a18441a38b4319861bb42cd95c4ab9b1cf46da55c58f6657144c895cb2ccd57163d9899117da2a2c9348f8e9687494c308843d097e119c36d95c524d254e45a1863d206655e44ee8a1f144227dc39e8321184d2d0e2e4808f1e6e3ce44c8898f17da2e7c56e963f2b9a27745a18a1eab9b361c5078fc9140d571693495c4aad328ac97c8a2c9b1f363c5444e1783a6385a6c7c21d02ee0d1c6c794350b36184434695cd0daa59c43a9881d21ca203c2a29568ace356c43d9899117da34dc7c782f505a259eaae6c21d02ee0d1c6c784670b36149437686112b9a572cb36c7b31322599e5f69649951658eeb3787d6ab9b20bcaee4f8f8fae3be6adb8ef913ed363e308843d0592363c5538a5f14de349448f89a724d256fa6c7c6112b861eccae6899117da361c9348a0290933e3c6da41779b1e0d1c35e884902ee1f9c3f6882d2a4a0e9c28c821b2809581639d8ad29f4f3cfcaca87b5133621347d3960513b93e9e1a589f913b60efc7d3560594220f147d34d8f868e21240bb87e70fda5924b0286d51b1e11a4b1d56058fce1fb4b2486ed1e061464b02564988ca1b4cb1dcbbf105958b62a784a0abfb2aa45138aa52d062aaa059c05d01655656510834b1411015e02b800eaae3287c1df8a34aa4f057ca93555b82ae172aa93c1570c15405680a8a62a42359643fa4177868e21240bb92018daa56d2651d4e10df50f365188db5143505de1a3884902ee0d1636195b48437065c37f4177909256541a3821d068a1bb46c784691b3e12849009527104e086c90886090c7a199caad82d100b200fc65182b502ee10640858303151217ac3d996811322263c39d8bed11aa2e7c37d96590456289c5558a0f06f20f32aadc63d104e49a416b9623007e1cec143841906065a0454452118242373a10dd21104361072a93cd9f007259243b888270c121bec0aa8197047e0aec20e533781021682900d33715110d161a28d9f89fe48021a2c21d068e2124aca86db2ab6209c2329571097e134c1a2863d0cce171c667809f001e0b3cb1195792b023cdc6cf4ead84620ac41344345868e1b6c26b84d3043a1824a9094f92abe016c6e78ead2a4e52141a25571807600e4b2487711dda10740aa8608aab721241a386db2b6255c4b3651ff89fe) (ReplayFast.packedGroup 6 0x1a341d996af0a4a11c45e495b50c1e038c580862d001a002c23984d709a621a4308843d2b2e564caf293a3020600e40a795e90dce2af4573822b04b2095412b87e9102e07ac88882d903d2087c181833112ae297c51c8a6f13aa288c1dc8d25012a36aa4abcea32d9a255c39d95c32aa255a4b6889910cd24e845c688d50d061c1c0c0965b06e20d52888c08d01b2493452f8a39141629bc4ea9111144549363d98991175a4932b68ca5b25f229aaaf4d69d08e1565e1a2868d07665abc2928471179256d4307862d001657a4081803b17520d1434683b32d5e149423895b516022b9c12c9596abd30d1434683b32d5e56d4af28b00ab6b0d14346959997924e5a751d59914d11a365e4821d1d4657a457a868ca1ab049c3074ea3a1aa56d421a8437068a2f24b578611087a57a430780e30d1a504cad48ae704562a24ae195690f66264446a83b906ad1a3686a95b500165abcaf4862d086e2f24307810300762ea41a296af2bd24354ada868d16023a8c57382590fd15b3e1e79106acfb007cb3e55e9a1aa56d421b834517925abc29295e8ad9b2a8452e952b19115b2e5e496af0a4a560caf450d5868a5abc86a8b012cce5b2622d8afcaccf560caf250d597925abc29290d5005e03e416995df85aa524e30791bb8a02003a86ad6af068a14949d4478d83a6278a1a2cbc92d5e184410e85950c52166ca1a862729261e3440691f710221efc40d873b2d7a577c1a2800b086e116430786e901c64e8c081814f01b62b9c00e822b04b2095412b82f5043e072454596c92cce2a6451a8a07143e0e0c86a91baaccf4c54b33895cad93281450e95ad21ab4354b1556c5ad42183a3c6cbc92d5e1e3431495df02ee002c21b860f020600ec5d455dfad5e50d472bcafd046e2b9a3c6d4930da21b748218bc90c1e038cb57852510d251c436f801f1cae189ca1a859b0c521654308821d157a2b9c5c795e50e761d543c6822b04b2095c01f93a3029e5aec06c95df05ea0c0c54596472c9626d44d988cb1a9259ccb5b96c517da36ccad656c593da2a7cb269258ac970f34b628a30ac8f1f5c4d08b9f11a60f341aa8a26abbf54e4abc8f8f18f60f32a49d6af1792149410e95df2c96591c3728459292605dab63c3b914495a763a98abcac97577cb578bc90a4a087423081772c8e524e3139435046e579430196b92925591e10e95df179247daaefd5df2d7a1b9422c969cabbf5abc31396bd286a166c30895df2d3a11643758437157a2b9caf2873b04b2095cb2382f506622a24aa88991131e2fb45cf964b079a28c43eb96c586e6289ab23ca890f6626444c78bed173e3e3c1e68aaaabbf5abcb5e943517920874aef843708b2183c37582bf15ce3c0c12c9660abbf5af4b5794350a4a05dcb2395df2d8708dc16981c5057e0e5413455db8d7e1b2c2394db98da21b742394d8f84b21bfa5e4cdb92d5e17fc5e48d8f0ca61944aed86cb1751576eaed8d8f0ca2194c6dc8bc92d5e17fc29284730d7e2ea2aedd6af1b72363c2ff85252d7a21a4aed56c193de2a8c5488a211412274c0d2831f18955ae61ca83689b1f5abcb5c86590cae363ab5fd4350cb2195cb2a56bd88c25a72b5ccbc91b725abc29296bd0c4e198cb5c96be995b208465656bd979236e4b5785252d72198cb5e96bf88e61b2c9c656bdad5e50d4b4e8db90c7a184410e8ae723fe08dc12c82550cce0554b5d96b515195aee20e87bf082d5ae65e48db92d5e17fc35f93039e0a1be25e4cdb92d5e17fc292821d0da21b74434847317924c0caedc655171e576a5e4c81917914c0eb578db90da2149436e84730c4e50d42cd85950dbe007c72b86c50bfe18f4308821d087a2af457391ff1e061cec3c6823704b2095c333815f02aa036420e930305ea0c0cb5a8a9714a22a7c4fa910713b2004c6cd56b7942627845248e1714515ad65458a1b277a28c2981d57920660f345098a172606287a146c28d05121aea859c0cd082d36e6b4e96af0bfe10f455e91ff171e1ceca7e803f1b7242caaf1d5e31551565e78187e8a167196431e8611151a1fd4acb89b49b735a74b5785ff171e47fc01f865902aa2af439d8ae70c7a184410e859b286a189c11b825904aa095c6dc8827083a5ad417a95fd0606309c5444db9ad3a5abc2ff8b8f23fe00fc32c862715ce50d412b825504b208dca7e84590b36055455e873b0c7a184410e8f030ea21074b5a82f5060636e45538c27155536e68598aa9144e36e451e50b39e16309c4da8a4d153642cc53756b5ad6a2a9c5068aab14760c7461356b59f1e269c4d08847173e1ecc3fa8aa8a9fb1944a7e5029805640a2af6d5ed14395ace0f38294ad6327f40d289e2a8a31fb422e9450ad5f5a7421b8d9ead5b58a437756ab812a0bf2b54cc7114655a9e2b68ce4ad4b0c4418a89deaccb15142a987a69b3f3de46cf9664ad472064707559b8ee2566c35f9042ad430d9c37f569f90324852b4ecafd02ed5a6e39d8d6aabdf1d8440e95eeac2b1b1cb0a5699873a1fb2b4bc54f0aa61aeab49ca9713ea0fd4507568f84020a52af9d5f313e559361e28a34ac8f0b340bb56158d92585295cd32515dd48063a994fa97531be45c7877088df4ae4a8f4177887a05dc1a295b517521f3caf887e70fda207c410836b08de387423686e30d96495c8198f0d943a27741fa8a1e88df)) (q (ReplayFast.packedGroup 6 0x3e9cad396d9874a5b5e0df8b0120fd3e9eb65836b1f4e5b561318721036e447427c9404ada706fc58087ecada336d451556cdaaf64ed40a0804915915b2e4169024abd30c0c7f18f24ab7f2b4c510551f862e26faa4bc2150e4247fa80bc2152c2a1cac8ff90170d2e06fc0db8b01280a41fc27c911ca02f0854b0a872b0d2e547c3f390172049085610a8a8c9fab187c30e885298171404acc92d3122b183c09391208abf0dcca4b4215842a2a6c2af8aa10e7a57a45118aa72c2a0f3c56989b5136626dc6a48bed11aa25f472d891503d61b6c5268c0b037a1a5c38191211af61df4085855b052e42a496d87d510b628e41b588b9065653b4153807f04d60b3c00e92c29817288c5538aa1141656fc854935318ba2ca428a8703022608ac37d86ff10b613fc459877104d608b248ac2151536157c550873d2bd2288c56989b51a92396c4db897d13662fb446583cf154e1bb44f884a903a6424c9e886a505f21aa4047866f062611d44ea8c0b14de120c04c8097223e20d4419829b122a4a343be87810a2a1572605c5d50b8d2dd62ed8ab2842b0854af4855f2c2a302c25486db16ea3f543d956bd8d161c8c89083a11fc701fc17a4fd5931e2e7c7ea898f173e3f8cb2c853f0fe6263c56e8b9f132223545f690712d5e1c0c89087250fa6042c83596bd0e7a1d144f68a5b062a18748d58aeead7b27bcae88a98ad5f566434b81b724cd550e33786a296eb2884b5787b5132e263c4b08b9f15ba2dd2605c2152bd2157cb0a85eb0dda06f434b870318165af454e8aa32bfe550ab5ec1bd1fbe1a5c3d987230e0626444c78bed173e1f4c96d861115a659647ff863d2d7a572a605ca13143e288439e87b3132e263c4be8961173e31a43bd87f70fea4b942ac83d705ee19322bfc0070afd0856af4855f042a12a436d8c0aa60f172c26385c49817565479b8f39132e263c4b08b9f15ba2dd41a5902715a52dd650f89dd0e7a302c0e992e523561fd433782fd0d5216c429d8b749e8722f45f69353260e2da210ac55f042a1ecc1e7898f173e1fdc8138f432b5726445f6884706f24d4c81bc703206d0856af4855f1426287c51089f70e7a0c2c3da8997131e25845cf8c690fee085417bc47f05ee3a9210aca1f0abe288439e89f706161ed44c78b9f0fee0f1450883b715ba46ac972899712fa309c2f582150e062f4696b864c842b157c3769615042a1a5c0cc8211246a0dac41384188abf57a4b0a87190abe56ac5558a270daa1c64b0a8a0f06f21a5c55489f5141e0c840cc8bd0ab571a5c0df95aa8abf58542af87190d2e06fcaf495ab836e5014ac9c50124cd41ae0429592922f03dc304455fabd21c6436a855f20d62a9a25bc843122e12da835ca0b14460de41e7903713e20c1cad5503791ae26d41a790370fed157eaf487190daa58542af413f829204fa594c379069d2696431887d8ce221f2430c1d110c1157e79c898f173e26942af8a1e934b2694569455f9e6e3ce44c888bd131e2b744cb896113ba27dc0e9906b05fa0f542af89a58e7626922afcc270d4a421435490fd0cde20d40218b2905bd04fe09f80b6896f12d425b850b0abd5b160b48aeead7b2ab430456af862a2772b0ac689068957a616691ff22421c9439195e92c29599eada860cac8f0f1451d5615951203e43819647072a5854a3e860d0dea13fcb5c91612cb70f6c01f56158c221ecc4c88bed0fa658541858a0cac8f1c0c55787b513222fb4b238aab147a2b3c50756478e062abcb2387b5131e2e7cb25863d28f9592e3fc87f5284a1cf4b2656478c2258563da899117da57f63e98a8aabd31c648ff55e3a86a1822ae3c65727bd570e1b184fb0c1d11be27c846eaa3f1b543c5950d928a1bea9d4d50d0fcd316662c81bf160147fe9d4951f23fe2ea4adac50115f9547e0bb93a90d2e566416a951f2b6a13e427f823d036a1beca3e802f0ee2551492555b582ee003caccc50108761be42a88ba8ab2f31f43fb5593a86a1692a8dc48d087513d6304860701f213d4017421d928a08740e053a98daa05dc1668697128a2b9c9d482d303814ea60da8afaa49b36ac01f51118eae45aa751d23d0b9536ae27f87550df12f262ce85a50106179a5c6c85f116a0aaa57ac02d2751255e41c88ae8d1b4394017421d84c60da20bbc3451792087472f834502ee1b2cb5785252bb618a435f90431792183c346846d0016040c0a780e30c4e50d43628611043a2af4573873b0456096412a96bb150e2a2cb23964b13662fb43e987052b591a361a281770d7e1b2c8218bc92d8905de1a28bc9043a397c0bb44d7807e03fc3074177868a5abc34686270a4a2bd423986cf0d8e255c0bb84350c5a2f2421b860f2746002c0818bd9029e2c04308821d087a135a57ad6af0d1a189c1a2895702ee10d43168bc9086e183c9d1800b02062f640a78b010a4a184410e843d0d7a1b0c26bd5c716c644744168ae704aa105c1818a8909ae578a4abd6af0d1a189c5808957076657924abd6af0d1a2c0431383450d82599a346c34517925abc292821d0d1a255c0bb800b086e183c0938103005e053c55e8ae72c2a1cec12c8255104e1074afe951b0799255e4ab843715f9255e4ab96af2bca50d24abd5990d1b5af41a286c12d95135eae187b5131e2e7c56e8c8a868b2f2410e95b5068a2bd4acb4345868a) (ReplayFast.packedGroup 6 0x22dc429417f93222fb42f58a8514ae05fc45b94972b55555e17797050c7a0014aab971523cf182430380f723cd5c5637082d9132252640f5817e9a4736ac691417f92a22a145228a57001e19a48d3844f02fe339c5b087110352457444b95a1a7a6216aaabd70505de52641689556a67b066499e5499801a5262aabd70513222fb430887d7000a1b843e98a1b06fa1c3c1298a4514ae003c227885302fe3f1464452c3889e28aa756c00f1a4700fc3ab962285df08541778a82973b5bf4756832b25850bbe1778a8a92d3140421d8d231e310bbe31e97052b4205dc00286e1173a1824177896900a616924b4c60925a60af4014802d02ee040c007951302b2053cb7e878b0762107c19b925b0b490bbe30392d3057a00b4a9d81b917921cec37b85a5298a1ecc13482ef003a265c4c79557043e25845cf8968973b18f4b8295a1000a18445ce87b313225c465f6963a9a6f0c2c5014b9d8f6626445f682d10c220af401481770dc234dcb8a85012b1210ec6d58f030c1e3c6423a84a52cc21ceca629711173a5542ad0d7050c7a1ecc4c78b9f15ea4b4cb8d800f0c1203f4a2295a11da55c6e7f997198e765c5e5698a1aae2b34dc00796fd835a08d4134496983921fdc98a95708ae72a745278a61141a19a422792d10f6632240cf8991132e15cc2b888391f8a2eb4749890912d221442c9871500d65bf2b89c50112915c4650f8c0714695c1631e8215000a1b84b8287030e3e2c943d9899112a22fb4b86970fae162a52b86c7030fa61844a3e570b953a293c9f98a60ae135c0c57d5707847a2beab82c63d15fa5c0e2808dab2222135ab80c0f90c1d5bfe9698b2327ed5bf600a850f09715bee13482d5035a003aa56c2d3295a003a904c3c724115be63a384830d4500160028a88adef0f6c1eec3dd007d59eeb3d9056add74a4caec567bacf626d2b61c8c91c2d001610a800515052c96a1a947c84fb1404a8d4005842a1bac002956704fa189c38d81770fda5bcc2d2812f005e0e74ad3427d842a1bac002827d0e3e3aa4a1a8b2520665b0c5d08a1ead8708543758b25206650d43818669174254de4fb916313b92e8607c9666964b50d483580852a6d09f64f482150dd6001413e81772dd61ecc81995671742264445e8a031436069419096c3164a1692b75c7b3131e2e7c166962e974327a45d08fbd2d97263c5cf958b98e228c25d0c2cd14622e8450d427d842a1bac002956704fa2a12ab3c71d09f2159423186250a5509f6002863d04fa1c7ca1a95e3155a32743348d5f0b4909f64f48c910f6605dc33482150dd600144cb896104fa559cb6595a70fee1cec4cb89612dd226444c78add0c7a2dd4a9d8611286a09045458c1711aa2fb48d387d7139a0ca450d837d15da2b140a2958aaacf5bac1ca863d059a5b0ca3e82bf046e3fccab356c3ad8650d213eca3102ee001413e83c5064e211c3fb873b2dee40cca9c824d13ed5bde31e953b0c225bdaa9dc60925a6405c2d295132a755bde4c88a8b17da5b866038a1a84fb0f14002863d0fee1cec13e8d41a86a08dc37d427d96465b84a3e4005950a09f46a08004a1fb40cc50e4d4193d2350487e56f589f2159429556f3a23a1fb2002c215150627a40028a56ade3314c7ba87f8800b0c5400256ef94360df47ba4005842a1bac254827d0cd21ed46138747287e2a2c4c78b9f0ff226444a88bed234e24d40028a03059a5bb650d90ab9eea1a3630f90aa8b633aa4346427dadba09f454289e9062a1ed452b87730b6243f66598a308b6319a43e790fd14065bb44c78b9f182e16c2b76c3bf2dab0b3450d45b1932e2584b748669131e2b742f596d484fb16c4542427184fa1fdc138827b03e516c64f487b32dba0c545458a571322254449a899712c25ba4334898f15ba2e7c2f59497182e16c2b75c73b1aa95ba60e8874926295b9e28a867eadcb08dc01756e38e061a02b70c2371fe65b7e573800ea60b266c426899117da0e1c98287d6a34f2fb44a8870f234e4e82002c669132225449158935132e25845f692f515da214c47f80051f8a24baa4bc66913222544915898f173e265c4b0932517da2eb43f9814b0d4614eca4b864cadbb085454156d9960251f275cc7491d715b5e27c852aa5b30a7c96c53438a261f4a97ac38b25e9357e21e8d5f06894bde12b9342a4134bdc90456d5864e16c2b65c7f31aa9525e3258ac5039a2bb22d8c1d30b61073630f917d0fad001600281cd090a1a9a915c4510e1e19fa2d8c6a705fe16c40a4864ca1fb069419087b51322254434191630a26265c4b08c052456266c426898f173e22f487e87472d960f24a4b56cb8642217c4b3943b0e29525e967871512ce25ac42f885b23f60e041fd50fd834a0c843da899712c2301491583210f6a265c4b090850d46263c5cf8991184e1fdc87e9021125d47fe2d285db21052d0e246800e842b2d0c10a9615292e1c848ff86971f4e55e40dd81b11602501427c9524a92f2d0c55482152c2a28f439091ff0d2e289c0cc8fa728b2283a80bc07d0b493e9eb6a96d696870854b0a9017292e1c8434b8fa715362a8439e96dd144627c45a196d920652d0e5118aa114725b2c6da83bf2daa26ec5a18a0a9f4f585410a87210d2e405ca4b8fa72dbb06c40dd9405160213e4b6dc7e72a4a20b27d3d615042a1c8434b9017292e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c3138b012e365c941b5839d04be5ca418187b5131e2e7cb939716ae534b8c00c821f03925ca44da8d49108e30fc3da8a35063a281ab94d2e32e4e5ca451a8db5143d5ca60e48b9b187d5c9eaa592e3953228dc5048a5d144219a418e87b3077e26444c7899b04f624bc5cf884d033e4084971835eae4b0014b78882d0c5a3a9ab91c72911ce0abca0b86ff0a9a1dc2b8dc0052de220b4580862d04c63a9a5ced6f1042a0014373972315362a84334873d173a5c6cb8e832b2e420e943f6870303321a044a78b9f059a2b4c5114b9d800a5bc410a86e50dce2e74b8d5723ade25c6c1d28215000a1b9c19586e5173a5c743f687032e460664b9057238f6626444a88b5f15095c861d282f5059e0e943f68ad9059a01e4b8fd1bb2c2d5c7619583a50c4e2c043168ed183723b425cec32b074a00645ce87ed15b201fc0ba813501c239cc2ea94f8973b4ffc1d28b010fbe06e415d8b9cae375bc4002882d27ff4ffc1d656f1ade22a32b8ac94916495c36a0f94348b072fb43ea87d3049e047c288862117da160c3e956f1842a2a0c00296f0ae1735b45425705a98a5bee22c9268ade32a1c5428425151552c60ee94b0927b009c49e8622addf0c2c17d56eb884a2a1aae6caa3147657345124e4d9c9a49a2b30c9c1138657344e955a19382270c60389d6aa7729742128a60a95b29b42128a70a66b1e9c81e86fca5f3208c3f7842102ea3132968c5db253d46d618b89d88b07160c4974233846606cca3f50abaad6003a002c00515193f9e7548d229eeb05847f34f3384b22be26a0c96511a20bfa2c3c62726110d1675487571e6509ee4a888bd0b0e24ba0bfc32b0372087a002ca8904f605fc1a2800492d72c042ff95e4868b35041a287b3131e2e7c38d87f50e761bec1ad87ec868b1c6c58085ff0f66263c5cf95e512d5001613d817f068a00126a0c7b319d3263c4b7cb9f2c5d0d163d9898f173e0d144b5ccb31e1525a682b8a3084f72a2410a817f000a09ec541496781c655ea1afc36d063a0fe213dc63d04f61c6c0bb86270c12181c3f692d30fce169427c878b155a544c1ce955e84f71b8438d817704f62a14370835f0f66265c4b08967148a36cc533435f8dc218441af8a4514ae113c97c427b8c7a1c6c13d86270c12181c2ce85a509f21744b79908284f72a1433487b3132e25844c78b9f0b5217ac1af89670fee1a8c98a814b04f614ec32649678c7a181c27c84ff0ace1c6cb79860901c64b4c3d983451322235439d87f32a26286c501803f2af60adcab08a3086bf1ecc522863d0cd20d144cb8961131e2e7c308835f0fee1a8c98a814b04f614ec4b3844f25a232240c091b492cf2b4c50a435f96020af4334871b0bd61fcc29f87490f66264446a8a1b14ae1934968814503320d441ab836b27b90d1638d97032db20e7415e955682ff05fc54442ef85a652b4007871f1d521404a1a911282ff08545418c91068a0bbc0bf80050dc2259c3d9899106be2a144c889510ff219a46af8bc912d1259e1a2817f05de00143d9899106be595c785899112a21fe41db87f50e7619a46af896712d357fc6298a1b1eea280a4b3d4c70b4a0214b0b8ea909f254ec1d08f2118bd0d7e54287f918a657fca1a82410c222fb48d396ef0fad0d1664882ef068a2a7433487b31322265c4a889611abe2bf4280896901f218a43064345859a0bbc0bf8215000a1b840f587f50ff21cec1db87b31322266c4268967068a25ac1af964d0fea1fe45f6827f0b021dcc2f58c53234e280c45b896e86bf1b84160835f0b3a179c19b8395082e033c2d2496fa66a28c24b5c7f50e76259c16982d5001e140496991cf29f90d7e38e84f9280e14ac37e835f0f3a59824b3d4350e3e35022b9c47f0b710d161a2904322263aa2177ca8902fe085400286e103d61dccb7589670ae60bbc6748a1c85df259c33482ef0cd225ac6e9896f142a27f43d98f7586f226444c78bed117a23548d38b9f1b0e32743fc906f1eea22b408e811305c2067c82e496f8cd2374c96887b31322263c4a88bed234e2e7c67387f90e225bec85589f692d7284c51f89fb0f6626444c78bed234e2e7c64e92f52de1259e5248a8f14b62a7450387b31322265c4c78951175a2fb44848b9f116e4bd43fa87f904fe1c54429896f0e9614f429993ec8e2b49e43d692f28ae71b842b98a47152a29643d98991131e2fb45cf8c690fea1cec16996a714d20b54007850112921be4380823b29fa5c322b9c6e103d61dcc334970505df293c53082ef141a113c96881a7033e15cc28a871512ce25ac7e295a0ae0b1b843d98991131e291452b91a717da254433492d119ce0944b7d8a02a66b0e0c18e8cdf0792188401b811926695bee97a819f10a65bb67e28d52add72a2c10a8a83150a0b340bf86692dd6374c3d98991131e2e7c52b87f9234e2fb44a8866919ce1c44b7656eb800a1b8452255ab83b24c52681c5930b1601b4681417f82fe2a22aabc2372df54276b75860e993b1c4484e42ef993a5c2a0bfc215150605fc754871f0e0618f410a80050dc20bbca1a95e30c0e048c9f9d0430b49479e9a98a1a85df1ecc4c88951148a2a149f98a5682ff5b7417781770c7a479c0bf8a8aa3cf50d4af1860709f22ab42d2417f8f665c1417794990c7a001437081eb13222fb4aab963b0c22286c8f3817ea92f) (ReplayFast.packedGroup 6 0x2ffc0bb8ed70b622b5c3d3803f2bde13642ce47a79b3220743a986eb27ce0b043d34dffab7a18222d8cd99103a3b5c3a997250c5250d42d893e70ac65954b928dff101d07165ff947d0b0e3ab46cc959317fe51f492696bf0cb2195c76b875302ee59c4370803f1a4607141d88d9f001e5a3cb7a9200ad1f0ec43a995eb101559c637585670f4e51fe15b803ea49b3664926947d97fe05dcac98d990ea620543ce8ead076251f437596710cae19644028d232d7e367cb6b803f001e51fc017807b0b4951fe3cf947f04625a3ab38cead0f3a2ffc0bb8d990ea659c496986092dae5b42b38cd99102a2a2cac98ead0c2259c43d95709a46a27daa3ecd99102a564c75683b117fe05dc370947d0cae196469181c52d7e367c01f9567001e51fc01796f581ee01ec2cf81350bb605eaa3fc23128fd51f65ff95671d5a05dc6cc875328fa4b4c30496d1aa2656f6aaf85a4a8fb366440a95931d5a1b84b9c4ead97fe3664ade943528fa0b546cf8ad70cb23ab29f3d24d0cae159a76bc02b2e5d3946b998ed697ff36643a98e5117fe1b8492686570cb200fc15b87a7266a159c1189734a49b1d4c4044e519b321ecc4c88e5123ee194c53396d114ad367e2808d9e9ca336644028e51102a4934aa293e6a49b1d4c57a973b28021bea728cd990ea65bd49268e51101d49361f283e724995bd6b7a87530df608ec58791f6adeb0f9c4028d232e112ffe6cc8bff0ea62074b964bffab263664b988bff1daf2c046894bff9b32564c3758bff2e6e3ef44c8973102ee5bd4017949911aa1d4c76b800f1a46196437d91f704560edcad88a1b2b6e0d3a76bcfbd131e2b744cb8961132222f479f80f70c12194c76b8a66ae7b26445f695c09daf286c5418c750cd250fc76b89e2ae77065c37d57398c225ce2b9bc6112b263ef44c88bed17fe5cdab9ccfbd13222fb4b9bcf8f2b612ffeac997311b32480407c8d9917fe394632c86570ea6394437d5735805648025ffcd9923ee2ffc59d57319b325cc4b99c0290ea6505c12c8d14ae633664ade87531fe607141d897312b8e202440586592bd600fab98cd9915ea56f41d887531fe60714a3f8231161e4f9e9f391f6ab7b56f46cc506b805241aab97c02d24015cb6b92880b2b8e37fa10bc33101c2085c17a55939b321d4cac987910e3e0b3416792670a021c04a00880aae57194c40457278f6a26445f687d32b615c961f18659101d5c6ea4196f19bfe202ab30ca45089e2a0aac9d59300525982b6ec99117da551aac9cd9924021d4c7f995930df15b462b68a831e8e2a12b30c2cd293249a2b2ec09f001d551eb708a30a5c701d400750bf900a511c3074e2d81024cfa13ac6690f6626444a8827484df25844be8741262a09bc3be4d99800a2a3213ad1eb04e904ee09d816a99a3585c2d24005adba001454442758cd209d2619cad90c5a2e7657f87ea84eb2d7c470867e800b00145424215a1061682002c215000a1b9425496f1173a09d43818ad90216280c71687b30e7a26444cb895112fa25845af93a10ef6311c0d3850b0a5e42fa13aca8502ee085400286e504ea334427c8c332dad334600296f12db609d63348275173a5bc410a80050dce1844313862b160233443d98991131e2e7c9718bbf0576366439e8a572a8e2eb4b2e8a672aaf33ac4e65547846e2b9caab52e38f66263c5cf8627105a55c497196610e7a59743f4836b2a8e22c4b684cd1ade22c0431586270c2219a40bb8275173a085400286e50dce09f46688bbf05763664aab87b3131e2e7c39e9716acbb2b4c4fb55578576555a6ccc7b313222eb45048a5d160e3662abfc9f7064627026ccca0913a629741918d9900d626445d688bd04f6164c0cc88e104d233dc11b8a2099a300145ce96f10c4e20b4ab892e30e7a09d43f4955106d6263c668965caae318aca2987e89ec72c043ef82bb0831391e144819303d109d613a8a888aaf24bc7b14275950a085400286e504ea176c2ea87b3132219a452b8a670ada24ba13ac215000a1b94b7882750aae2efc7ad862b09f205dc2958c338ac22ea22abce2d042a001437386e5003230cc3818556986730cc3f696f0986738b410a80050dce1b94b788275066e00645ce862b16021ca415d87b31322265c4a88961187e30cc0e493990ad2087c2a38e750df938b60028a86885b176c2ce4275973a5bc40028e2d15362a8451c8e4706d620b413a8aff2ae109d639e86691416288c1df8db5136a26cc45f8d4910ce235461f8c47085a55fc1a7804d030e09d441f88b320a64daaab8d45328b318ac3f34e47800a5bc44168e4715b218b43f54e478fd25bc2716cb9d2de2085400286e50bd65c6cb92836b2e4e5cac3818ad915fe04bc99f8e2d042a001437286e7173a51643d9873d0032265c4be89610efa30fcab88e46ae570014416971b0fce5bc2b94c26304be087aab8c73d06061ed44c78b9f2e2d38b651a8a0714b655c450f831d0f6a41644c8898f00da22f446a8b9f1b6a1fe460b8e2cae4f5c94b8d8b9d2de2001454c8a37141219a418e87b5132225446af882d0fce2b6457f812f0b4a4b8ab92d71b2de2001441687eaa8b30664b928a35140e516450f57258cd23462971ca3714124b8c1b68a208aaf1ecc39e8991132e25444be89610ef6155c619c6690e7a357c619571b973a5bc410a80050dca)) (q (ReplayFast.packedGroup 6 0x366e00983cf0626366aba5cbad2e963492babc00b01495d561e78a14ae975d2c2c757538b8648f4a085459944a293c4f98e0f147538ae3138e2a8e6b1cd4a2c574b823a24f2ba4c307141540c68188d04a823181ca08860eae77025418982fcae2b06ec13456df9a921aa2b6bd2d32a2a1822ab4d12b25b552de1b992db077252da13ac2751511490614e87411af147fe0df8696a29b28844ee8d29142123be47787ec9f7b2a6479fca371c2e27ba470cbfb0fda1a5c13183ae907b189c6ff467d8076002c27d81030c1d160e83f860904c6049401742758b06071413a86e71b3256a439096150d2e06647d38fbd132e301479f867d1462263c56e8991117a33c4b6b8a068cfb287c51089dd14220a948a642758b06366413a96150e425cc4ad48697160206f483f83af024a182213ac5831b325b9c13a81c50dca160c33e86090c0e038c27c86f102ee1fb4b79805b06d64904b8a8aaf0f6a264446a883d2eae5d4c1a8483da3fe167233ecd9904ea1dac3b481c50dca160c3138b010e5205dc33e81b9059e07a450d883d0f66264446a88e1060651bc00c82d1043e239cb6f48e1aea649a42808ae70c1e08acb9d483da60e5d24051803e8cfb160c58082410c5a189c3088d9904ea17ac33e972d1d4e1ecc1b58991133622f446a884d155e5d5cba98351069e5d2c16d905903060114087826d146628ac470956884db0fe41fd826d027220f233ec58316021ca431386111b3209d43b587690e76071437287e3155e1ed44c8899b117a23544268a1b0cfa5d4cbaa467d8f6a263c56e899712fa264445e8bad02ee4c1c047803f0142028cba496fd052e342451b8a33145627e44e1867d0ef95d2613e800e84eb160c6cc82752dcf205c342529b89f21be2799c5112dcd364e5028669140d09d62c181c50dca4a6c6cc8583038a1b943d9899b109a263c56e899111aa22f4ba48aaf1b265d5cba98f330c12038c1a8836b0fda1c0c56c810b04ea5d2e5028a0713fa5d2c4ff4275aaf628cc51a827514553cce580862d0e523cccbaa5753aeae58e41dc95ed2ea628d2babca1d143e2854ba58a16aeab4f745198a3514565d4e516974b8cd250fa9eeca0319e20db41af8199069e0a5c9ee529bae964a6c30492d30c0e13e4b798ad92e9f03dca42529ba7fe366458087df02ee3fccba7803b25365d464b89266ae9f568cba6d735007d5d2ea90827d24d1364e9838d931c915d2631386090b624b4c30380f309f22b64a895747934e3ab2abbc03b2aed3b263b48ec8a82b1544a0a5745a5a65cde57a89148b072a2c6cc85832c2a5cdc3b4876b007e5d1493487b313222fb4b9f86970322003c07e86090c2258ea8a6d14d13b95d1648a87251fbe5d0e12b8ae6ae8309f42e693070b463bcc934803f01420164043573f8e06448437887d301e618443054deb837a37aa48ac50125a62454a4c5737ae6e2a2ab9cc87d10ad5cde6cc87b313225cfcb9c81c52e6e3662b9fc4ff0e021be411587032e7e0edc408573f91aa2fb43e986111436182cb9dc0e306ad5ce69ed8810ae6f20bc404561b8c5250d4890961b1fbd37ae6f58696ae6b13fc4a45733a24259c2b98c1bb1fbd5cb6b96880cae5f13fc4d8572d852611345a99415007d5c9e0a9815d01bd5906548964114395c96ad693a78fa61f5c9d3870506e628da2c1c583151519f6035867c8b0707143d9899112a217ac5428a87150619a43828c130b064e82b8ac60902ae4c1ab87c32b035e0bd2b83c66915055bd6a95892e962b13e458a56d18576105a98ad315150557be1f1803ea7cf14a430350e594c229c46758a0c9daf1d841f0880e9c1f11fc4cfce17165a34120e2cd99133e383c0e2899f1b321d4c38c97032e0e1bea651cb27007d267e6cc96d1038a1b4c32c8657133e08fe3a987191dae4f9c37d962319464394af7823e933f3664b6881c50daa58543c8878b0cb2195c37d86f92c461404933899eade306fca1a8bc8adaf385c4ed56d19b3247dc0e296152d7e3662970c14925c15afe3a987192ce15a3e30485a502b2557ab38d5450df659560c78696a5072c0439992829c1f2c3c88887911c1d0bbe587876105aa0bba86ac4ff2b26435456b439989fe5c52119c3990465580e40395bd851650dc2ff93089ca31c6c72852b586f24ad2ac9cea91b5507160e28a88a0eb0dcc5f688d525b60d3c3819074983b263c56e899712c2264418a8c1cab1b0c844ce5537948e2a3c52c96a714d151f652d8a531b6628faa1dc6532e56571c8fb8761089a00fa926c57910691136329815d02b2113430752019476289450687a786da0c74a73444da60e3a8a0e2cd990ea607143c8844d1b325c9440486572de1136619b841e889b36640e28791089a383c3a98b0f1011113622681c50e361c0cac987b313222fb44a88a1b1d5a56c4370970e889b13640e28ea9021636643a987912e561c6c38195930f4e18f422686e11f7a26445f68d199a323ab4ad84d19943a287c3349536889b1ecc4c8898f12a222f46348bff153a2a5451d8a4f141a580c53886691a324e8418e943b0aee15e40cf844d15c52ffe4c88bed17fe3ab6adb87d497ff26445f689f7159e28423d3c60901e616c6ac68dfe89b30714754871b0e06564c30886290f6626444a88bed09b21b8479f972689b33e3cb8741c59b321d4c0e2881d2e4a) (ReplayFast.packedGroup 6 0x270c0d2856d17650bae1378275195a5484409880d1bde0a4c1f4815905d62d164098def0fce1bc430542eb84ea09bc65688130f920c0ca3e94e92a4237bc374972d1e7e2034abb83b70e7618ac31695890ad23a9c25395f106d6137c92b8011168a27749d882eb14212d1692b8f3f168a30c6a988c3118e92d165a28fc79e9e27a25a2ca3313be19a40e981a503ea2d146aa4f3f93de288454c8a91141228dc7e38f3eaa435ddc65654e984de3944656547d995a09bc13a93af90264ffa656c26f04ea3dac6564fdf9602098c7ef4f6b8db2569c3688f63ac2a1c84b574cf3a04a1cd488e4cad99e609bc13a93af1ed61b8c36f97752ea61f0c3de85d7003a32b45438a85151a1cf450d8a03139a28c41e78f62a7d728544fe8a2b2c72271c7b1cad306da2d62656cb010c5632b45df82bb04ca3d8c10f84212b3e054c61b53af84de09d47b586e30dbe2a145438a830f9e17ac546930d8e7a4ad652b9133948a5d2c53350d3a066287a7f6d0d30b153dae67995a69da3283c52889f5202a44ca679c26f04ea33cc3718ed1150a3b8e0f58ee299e733cc5424ee39dc60b645418a8d14361cf43348ad3136a3524a3e86a5148a254c2278b610cfe09440c0915d10cd3b4613a83330dc609bcbba97530c5618b458085d7223a3b42771cb2d150d33ce13a826f165a5d9c9fe8cf31a832a0c54689e9261a28c2679ca21152219a4b614b2d903e53a4580946485d70a94a3a426f950a0bac6a0827504de2cb436c8cf31a8209d41378b2d0db22a1c7718a1a926f24dc92e4ee384ea5d94bb64b2d84ea09bc36c82eb2b4d09be1758d4104ea55a413785cf16b651c4bb9844d27061b8ca9093eb103616742d195d7286a01741a397412c6a568c381935b060e3fb2137c27505d6350413786e32a7a2cb4679ca0d2eca0d1a596cd4105d609d413786e32a7a5de46a082eb04ea09bc37195692a7a17643348cf30e0a58d459693af1d5a56dc4d389531abe31cc2d189df00ba0c147714b2da56a19a413a881b268e3784406880906060edc7b5873b0c222cb41bc8df50fb626f44d388cb1d752cb64ed8ec3165a4962679c669144229b44f78a09034a33cc40d93471bc220344e98303076e5a42679c1a5146e0c6490c8cf3189509be545826f150533ce308870302ee1672137d77b04ea55a4bb98d410dd2160417585eb0cd21c141378a1713fe0de43ea8cf3134e28b44a98867296e304c33f8429009a15fe0cf857e84df09bc50d4f6ba7e216c2137c7050cd233cc75689a7135226844658d4910ce09bc46985770af23dac6d986a30d4a27ec51484832d9b0ee4b664f6b934e254c60989a111a61cec40883b714062ca40cf81a71ed533ce40d934706722034404801d07c61cec2d892370c2250d477382bb134e10846a48cf32e515dee6a08a86aad30bac6a082752ee655a422686e3260e174c04785c32706206caeb83472d135a24acc8a90868f0d1c5125689abae58d454387051d5a269c4a988cb18e65a22226c44d04e95de654897652b314ad64ff92b513c95ddebb28274aee73504bb957758c12181c91e9586aee72a2cb75d6eb15195dc61838ee4ad1b5654552560f851e07a2954caa30e7a2aaa872c60f1292016c0818e0d80764aa25bad0e513ad2d26294873885d709d45a482eb2c2a38345ba82eb2c2a2d24a1a912d837e3f7a706cb4905d658548358d412c2a4484b574b758b3a5a3c3de880c85d70bac5a4827506661b8c6a08b75208657e40bb860708ba1ce42cd941e96eb09d4371976320d649a44b8867d09490bae5a482751a821ba45ba82ea9be30cbc6f04b75859e2dd46bfc45924cd2dd616785d916ea16742d1861100fa003cac48971102211d439d912d1c1a35fc5128a9513e6275c51d866906260ee46f84d7f9afe5666b468a1c9aff31146bf93a69c1b28844f78a91146e583c3348e0c85d70bac5a444cf899e2a5a175cd410dd25bec6a082750dd217645ba85a300fa1674a1a82cf001e5624280959905ce0bac30782610f923914bb7c41710552d265a48a8aaeb35d149344b49aeb235045a482750db22a1cbb28a1b2edb27a46ee8a30aeb32d246a096151817302c9344b49951655a45a4976d15052d2613a97590dc61136ba987bd101a2024226938b16915d6613a8d412eb21ba2bb6cd412ed72a1c2128a8caed3113c52857678dd209d4bacc5d31c995d2e2b6844f1b6631944ae87090e0e5d2aab4ca8b2eb2350413a8a1b151a2a0c334976514ce295c2b68a8714621c14ab456c393de5bd4b618a36aecb206c406880907c20f8c57857599a825baeb758a8291f323e443390369a832a1413a8c77151a09d436e86d12eb25d8c6a08a830dbe1b7450d8a67148a27a423f8669133e28c2731c083066a17747314d4184ea1b4454182750dba5d64bb18d4114895d8e2e797529a83350450d57619aca25726a0c275104a5d6436f8f6514ce27a423f8669139a0f3c0e98d05012a0c4c6a04d9b889e366a99ec44f1aa6253c48d8b61267a163abafc18d001d5d6ebaf8a82aeb309d4bac975b2ebf1b7452286690dbe5d764f48a6714ae11fc2b69030aeb709d43688c770dbe1b74ba987c32eb6569aba9d7530b895d6e167975b247a183c303812715ea3aa4a02575b859e4e5c2e5958712e25044304962509f22bd431d81331dfd5d6613a86d11505))) (q (q (ReplayFast.packedGroup 6 0x5e262e287190d260164661c191001d302eba297751986302abc2c2cf037a08a411282b503d15d66bc2975908995e163bc844d04de3b74ba28b5503220b5cbc0c05b00b2300425085ca99a728c4460ccdd13991de65338a1b150a11343bc8cd3065e5e0452b9785150e5e1c39e8ad3136a3524711826f148a230423f95290d5134362bc8d0caf0f286c5428a870e7a2b4c4da8c6d119615b443389cd079e02542db86a106015e16137877919a60cbc9028a8caf071a5422d9268af0309bc3bc8b7b19a55dfe29286909097212c6c3553d8a2224f29edca5b14c627f452e9755138e1cf475d8d4d0fed496692c89bc961701ac1848b0a99a72a2c50d8a67150a4f6cbbf85eb151a295c2b68a8714061cf41e787f7136623545f689b506f2334c30f861d2a795dfebb28778a7b71de4226826f27b61c6434893612b4e5df64129223058213343d553db904a2034ae393daaef70fdc4f95361a6c25de2171c06b123e22fc6048f9d05c554f6853953d26a55de638c86910d265ddeac18f72ae8f0cf43e65531877e54c281bc57f061e26fa3bcca8b150a286c13797470ef240dc4158d1d274940deba39037089a09bcbb5c7190d221a4cac181bf036e5012ba3c7792e8e40dc50d8a5714ce28c45018a8d148a2a1c2b683bf060a36bca3d824cae8f40dc3bc844d04de286c81993618e321a443499583037606c4a0247798ef2286a6f4cded10324d823bcc779206e11341378c77274a23060de976a8ef3286c52b9037089a09bc63b95b714ce28c45018a45150e15b418283b908fe37a430892d316aa23040cc855928ea51ec3bc9746aee706dc5aa576b95c22d543928914aecf560c646cb8f031e1bfa460c37316aa06645b49475118222fc64689a70eee541abaec33d0f8d40de50d826f2eba40dc9f1c5df066a1f2a81bd3e3139a299c5188a8d06e60f3c68588c911962fb481b92daaebb5d7450d5001a0022682baed3e304de40ccba0974b8bbe3f7aba0ca5729572734adb8a31140652ac54656b5866a388a9f1ca1b18ee11341378a572d6a252cba0972925164f8c19e93a49bd3312c7ce8de91f1d5d0666685690a8e5b0ab94c4e509ce443c2a896c3aaee2042b5ac44d18ee295c2ef975927c55a460968162a7c74f8c1db88112d225ad48fe9668ad6b09bc07980fd2e8a448400781910d255a461db88110c12183c28d863b0a9a04b43b5803f2d13058caf8c059014d4f8eaf895b7150e0d4407193e2abe3235c4658a671462567e68589cca7c756dc2f586090c1e184428d863b1f1e042c4d389a1135a247c469884d069e0d445018a67160e15b46758867138619c418293e304d955a619e8e22aa7b210442d88851166232c7178867069e417c0c581d927a154ee1b987d5134e232c685553186e64282685c30f1a15489618f9224a9570efc850457f860a0c244e1444d889a5d942bf4bb394b227f452e8ee513c515fe5458a850afe2ecc199953114364e96bb68a8697672a0c13787cb2a62295c50d8a85150e28c4334870525b6269c4a98dcd1fde32ea2bfd5310afe2a145d994ab1506295c1818a1b150e280c4e68705274952aea98857f150a175c19e85c5011e5a225d9ca572a762a0a2bfca852a7a09bca988d592ea6175c2bf8a8314362a1c5188a03139a56dc382831b295515fea9e85a92a6217ac50a8a59145627f452e95b70e0a19a45688bb3134e271c4a988bf10ce0c6c87a8c130cfe10a42bf553daa622a0c52b8a852a772a1c5188a67140619a42b6912b15a154c663b844c9d47174c01f815902ba3a8c307444d889a53a2a90cfef136953a65458a832ed62a12994c30926b544f650489d32c7e0de4184806b21352ece1378c7891f354ec52c444d9766113447c8a851516295c50d8a8d14620efc1b9913d140640cc850833d139944f65468a31066627a470b913d11912676433824c91f32ecc4ce88f8a1430c6c0358b79a142093247cca8d150a2a0c334844d04de2de447c87ca96f3295c533856d1462273449788c9203d23e62268a83151a2a143348a8b14ae299c2b685df148a113c50d8a31077e0dcc47c499d84de1f2c2e99774889b11345bc830306722a2c5418a1b151a280c4f49529133a0f3c9944b7984de2de2a71c053024602225d9cbb3104a18442f58a8515162a0c52b8a1b151a28c4b5a95470cd20dcc1df95c50a7e269c4d0874911a651f61a88867028a15b43264fdf867a1f2a5d9c26f17662a1430887c71fbe1f142eb85a90bd6286c1818a8b151a28c4b5a89cd2a8e571429f89a70e92232c8d1864ca56b19a42278fec9fbf2a145458a8314ae299caa386690ada44aa6aec32f0672569a656c52919592ece1378bb305820ce46ae8133025a10826aecea90c7632b629087aa9767569c226c26f16f50bae5418275948a19a4bae426f84ea09bc1758df70c4e1ef42d086090b3a048c56c817685d709bc13a8cad05d6113440994e2889b09d41758cad04de204c81296151fbd0bae1378275195a37bc409880d05261cec3e785eb05d61b8c36f844d2a420fa40ac8b450c222a145d992b515052ece5368a4b14ba2a442278db31aba3492175d47d04de09d46568def1026203414983b729d21ba4b96952107d2056479f8b450c2218b4753836b05d6495c2ef8a1b17663bf44f482a51e9e51d40d28a8e976728cc5168a2b13be) (ReplayFast.packedGroup 6 0x56ee53389cd15160de469055219a5a2762a87c6570cb200fc966c3e124a720643b0880a933f267c50d4bc5a4a6261a4cfd5bd14ae267c5e251338bbe00643718f2d0cce057c0aa8e6a978b2a34543873d2a41267ebb395bd14ae2f1431e86592f36267c5334dc58b0a0b724cfca310bd644cc1b6856d1516204c7fe9799133e4b3423f8dc50e76202c39095baa59b3d3c4f0499f93de543c4cf513386da2a2c4098a871f8e39f45418a4522660ee4182844f2d4e34ec49489310c22254442692cd0cfd5e6ebb38bc514ae18f45458a6710265e6c4e18c159a42305458c579b939a0db46905799867a390a7b7c30526d60b740cf8f6eab7b56f450d575d8e325512aded767178a56f416c975d151556f6bb38bc51032196432b8a8b007e1d8490fd5bd243d330e40f86d119855d7681984db8dbe136aa96c81f0dbe5d72669c6dd0bbe37b25e2ca1b178a18f452b8cd32a5a299c2b6892f150e24a4b538a451c460cf4bb6552d946254b46a98a871506268456857978016003416b57958a4615a25e2ca1b0c7a2f1452b95b794ce15b443389b51a7b28c482b8a8c96272c4c69e4bc58cae196452b88190ea6202c6698bc52a5a354c4d088bb146200fc5419507130e0a1438189e90dbe1e8a669d52d05b256dc6a988bb19a52f167fe823e912b0aec0dd8daa8d3b19c433786690ada225438682a32152269c4d489a118da25f4469869d0b6e16cc3bf8bc50e7a4f123bfc53f0a621dfa5e2c1490c9e25044a388811086417c1dd957a8d3b1a74976489586da5e5c30e88952f2a22ec1df8bc4af2f0db42b68cdf134e268448f8c6d11a62c1c41c8883115e417482f80ef028a16d2bcac36d0ada22544208853117622fc44288ab1066234c63489a720ba417c823922d2f29225642988571066225403282dd05c20c640d5579586da1f5460385152f2a05141dec3bd2af55e563278941128e2bb442183bb20e15e4e0b9841e8aaf1cf42ab578f80da1632bc0c709034e2d7abb3c0c7151142861c190a0a51b42a49464ffb81fa3fea12dc25b1db54fe636993f8a8370e8ca0d56cf8e525792a65c331299552062b79480a22f4a1488b485da9ca2172af4c7632e5639e461e88090cba00fc14587012a8a147461b80e50d75013e810804e847f113411f4937860a24da7fdcec91ff5566e9688a02a057120c81554f38a9a566a3f2ce2329e5096e3f2825aa847074ca11541b8052506a96ac2d925a9075633881d4a1ab195c86a5589abd23cdaa68c00d29a15596006940ea827194ca094f9990ba3e62716c6291c590d16014834482ff0aec0bf5555ab124b4a586c1611619445e1339116a7d317449f453eb86925b3a81bc3f3206d3b5e40e8ed6a7c7189c2ce538185b255929a5c54f2aa94a562cd9294a48710dc921528584ce4a12872caed10a62b140ea88329fef02647f84dab866e4e020eac74103aa1a92681c73f158930fe09c80ee961719a48c4444d8e3236aa1d9c04520b908668958f8e818f09bc2268b0b26964f8c06393ff2eb20b3c1d997750fbe086493343b38ba617143e5941125164e641d984e6818f031c50d4219a5a61404a4c862d21c9031e9a5844d27fa09bc58593e3018e5d4c2eb9781150e5d2c54197752066184458081eb04822a1439e866915a626d44a9891f1a92219c61f93eb148a113c5b0867f03021c1c681915c818f4ff42e985c50b861f2c3e29411091a4e6427c976707663fdc063833f21fe08643048b010fc61f7cb7e978b80b2003abb3c721213e01640c882d6a7c74d2c22693fd16165e049f1826f2e965e2a986d30d15055d2e39086912ece1a4a9f1c26f2e964f8c226978127fa4d2c5438a1b2e8b2a14533873d15a626d4465978f2e8a270abc7c8cb2b3d5d2ebc08b0b089a4d2c137978f18125d2cad34c09950e286caa587210d221a4c0cc843d27fa295c56989b514ce247c45f8a031812270cbc8c36d26d55e3ebc08b0b089a4ff49a5978baf162a0aa90d52114615e2e50d96cf14ae553453389b50ada553c433578196162a32bacc7211f4e1a4a9e3c5c5278e172aba2cd0b146154866da952114cd4d2e226826f09b7207c9848e6909b63a8e2ef87c489b7207c984871b0fd22c045968e6904be1e8c3ab87ab04c632cc3e387c5067e136c111819503d139a6315862d160231343f4825f168b1eac76285669617113440993ff089a09bc40987c51cd23a8c3e38def101a0a4c1db93fd07d205645a2862b0c5a3a9c56c836b22362c2c19e8f3f143630c47e38a309617299c52b8a0316162732734ce510899330e39a872b2235302e43f80ee8ef339a4529444d8ef209bcbac830318160cbc19c8cc321a611343e285c50b86209404784752d1a55e4819873d13ba074c9a5444daeb2302c226877906720cbc13785d32e8a5dd45aa8af523f306440e04cc384de206c75187c498175d643bc8cc318161f0472697529817330c3bc826f0f8a174c8fc8ea30ef2302c2264ea3901220349c5876b1d4547e63bc844d04de1f142e9976b19871de4226826f23f25d145aa9781198547e6bac83030ef2113413785d30f8a17142e1808f091a5e2c415941100b2003c0c881950d2a1a4c26087030e4a1bc440883b723f2088caeb83472bae2a14bc6d78d142228844ee838303a60a9449b578d9bb23ab2bc5c7790ba6170c246844d04de)) (q (ReplayFast.packedGroup 6 0x27a2008c3830ee6352448386d905c60cf4ab48a4508fe1aa40e493db291e00444cf843d09690b8e1c189cd06360b8a4cfc8bf1f364daa4ceca03133e2672661c6d11dc1267e3d882752ba63fbc4cf8cc3150e1b44669977899871ec413a8fef0e6a295c54389cd15161b4418d838305c5267e5019571133b3fbc4658a570ada2a345438cc315160c144cf899caae3295c7f787b104ea1cd4ab895d3a3362822ab8d5712f3220645435571917e2a2c1c188c0a4ef06340f450258e064f6c76496029c6b1c3471a47359026409439a94529fdf2a0c5188a67150a295c93b9571151a3fbc4da83c52a993fbe3348fee9b4f0f141828da6aae3574c3d88275102630ce61995710fcd574e93b95d329d1580ea56803eaba749dc3d882752b6f4ebcacfd4ad2a1f00fc9edc2d527b552b616994ab80721964a278afaa8b3177c7efc6e31fbd513e28084d6a7b71dac11d93f70a021c029d7c65723fa13fc3b48ad50c1e2bd45a483650df94e9657a8b48a71f352446591c510ce15dc2bc911f10721a8c39f8862a4ef1ec413a92772507207c9419280a4ef280c5458a6714ae49dc5468a83150a15b43348a31133b0f14182899c9cc31b7473052778f6209d48cdd6a31032571ca148c76a26713fcb8095929f171404a274f6ba95a29a2782c0992c6d23e647c8a629ddb4d5c4f64e0fab062ea2589c6d915c109d613a8a888d3b06f416782ea8aaf1c847d397592c2a1a5a26dcb010c110bae1148225050607a213aca8504ea136c501832f05d64ff43d680c70c7a19a47b586630d3a29c45558a950aae3c149548f8b0fea1b5c4da82cf1d5631b478b83a10cce05840aa84171dda34b489989d68aaf0cbc2ab469d89b609d4501869d14363dacb758a6714ae031c31e8a8d1e1226d463696a7148a5ad4bc3469d9436136c13a82eb14063dac33487ad018e2a0c3688e9114ce031c31e86d10d3a46dcbb5469d951a27344f4902b079e3c241898b128aaf1c6422686d10d22199cbb5846502c20e8493b42eb818e18f41758a5b14d615b4bcd8a9f1eae595a175c55714ce3dac06382eb0c7a5e7452b42eb94ce4d74bad8a5705d6031c7b586670c7a3a44707941b2b250bae52b8825065e031c0b08155083e4d7453382c1018e18f470791b705d5155e063863d13ee27fc4fe856d0d3a28247b58557141d3daebcd80c68d3b543c81986df1d2109d65428a1b04ea19a426d869d2336280c9c78a831ed65d629c7c0c71e0a18f451893eb151a2a2c82b90751365466e34e8a03275e031c32c86570c7a299cb838a57146200fc54583b90ed641d4bd188c92b3d1a76063863d0d3a280c518866915061b4438c8ae1151a59ec4f44b13a8f626d234ec0c70cae1964ae98b131032384c34e8ee38cd22a544f58a332bda1d4c70b8d77a0ea2322589cd930d3b5e7c01f4275950a286c26d8a5704ea466c063863d16261a744ff8a73145a29b4b2589b51196385c4f293a52e8a44cc771469d89b6295c8cd80c70c7a1a745468a3113d254a46bb469d89b6031c52b8275233618f49c78a8d2e8a44cc34e53a58666031c3318f6b037a0b3c0f48221058e0984570538f954a592cb7a89b2a3372c4c40993ff140539ee1998e7a9f1334b469f8d0a9627031c13a863d162501be436806e96272a2c7c48a670ada2c4a7c4cf89274943f65168ddd13c93e265338a031836177c707c56d226a273213ac0c704ea18f4adb4de99eae3c2213ac0c70cae196440c8275007e580c92942759032031c32c863d1406384c13a8f891032384c6f486d1146629a44f58e0f148d3e2606388191c2618f466986dd0f8e0c0c7c48a71147627cc4eb856d2336385a7c4c6570cb220647098f8924a600fa7c4d4a307d20a147c487030f4509d687e8274a61b516453850fd90321b743e383030ea6202c1db83e9050a1e8c3818f89271e29c27c4cec7134e44ac465856d2ce53b1e96d8a3089b7136c5444d219a4227624cfd07d22d121ae36f97468d3b15b4435892f110e26ccb538a2920ae294226dd767133e2a1450d8a670f5a1a7426d86691d8e0b6481990fd0c7a3e249864f8b8f5a2aac7c58aa2a61b5e1c54650fd8c7a294c5318a5d0e7a1fd44da8c6d27b659aa763c2d915061b448198e91904a0ce41608ec70cce058474844db9436136c5334c098e42408c0c786fa89b71a7416c84db206619a42f590fd0f9e3024899930d26c31b64ba5530d952e4c345484c0985b240cc5468a830db2302287ec2d920661eb452b863d21fa3e268998a871f122a3287ec2d929562a2a26dc69d0cd20b649b08cc309b643f29b0c2d920661b7cba0913326c22a0aba0c2d92e822a2a34ec6570cb25e4c32c86570d3a19a4409803f15061c843b5954510151a76bd08a570cb2195c31e8a1b14ce17ac34e803f151619a4541876b2f4728c49d2833d0772388c83a8a4512525a9a34eca8b14ce2a1c51889cd0d3a187c42557a18cb2195c33497a09c331ea470c87a2aba720643a993090e36574c40557a1807e2a0cbcfd75d24a5267e4cf8a84ab7726cc82b499faece267c5338a572f3656ec31e979d8ada2a1c2ab8a8ca7b744cc16c93daaf37196432b9793903600fc9c3c3e1270d56ee50d82d92f2656ea8dbc33b0bbe46dabc9c33b104a543c81982c10dbe3b1c33381612f2556ee659863d2b76295aadecceb13b1) (ReplayFast.packedGroup 6 0x40961488700996311bc0088cb128e60044237943d1962409416a86550ba60b4c72a8e2329d140962e98d8b8b86123457e4cb1a87a00446588d8b26c22bf26c5c2d505a64e3438e9703001d32c6a1e94e9002250f41698d8b204a0b549c686550ca211bcb2d8011287a0b4c6c5902505aa4e3432a865108de0e5401f823b001e0da4280860119614e36008938d2ee950f69fe846ea79f07a4113538d8c76267e07c949284b7208412d937488df267c063863d08de2a145468f0b136a4bc64658f639462286c70b89e899e7289451d8e1713e5330e36887192ed61a4c2e982e5129511be2378cc30022267c063863d0dbe2eac70383330ba62a3452b801d0d3a0b3c1758199150a28c454186691ec5330e008899f018e18f42378cc319e6381ca9c957920664f3cb3d89dd239a3c2a703c6df1ba533ce6798a8c998700444cf80c70caa1944237881f26122c042ff8345007d267e16680111c0e174c23786dd0f96267c19f928319860b4c9788afb26c31404a7e8757239d4bc69cb85c504fa5972888c7ab0f420a1c1614e07859a11bc941899f0022381c51e89f5141e2aac1c18a9f14a20c645318d471b162a5a703c46f1c0e4a0c6794e0788de4a0c0088d8b133e0d2470391110c7a28c44f492f11405444600885d72eea170c2e28af5247a0284a22860f01f253ea703ca61152a293c2279510933f2a34008846f0dbe267c2e98bab1ba6381c40f8cf29cab003c0528e54933f2a34166899ea143561c3074f6398e226d44a98a8316c229124cfc99f08dd37161c183c5060a2f6c5f688bd125e37143eb499f8dbe267c0088dd319e5267e40f899e9c1f23f422a4cc3ad92330a6c5ccc30e32560c88896a129fa183a679ca5714622a2c4e68a03078a4282237cd8b271a362c2378cf31582155cabc4cf39b16004423780c70c7a1ff44da88cb2b4e3ef467985d30dae4d82679c46f018e18f43fe8d8b136e25f4ad38a850e7a33cc9b096151ec6453438196ae99e711bc6c580c70c7a1ff4542943d0e7a00444db897d2b4e19442de87c119e6453438182cf1c1e5d428a6d14d2eda2a2a9b0d3610f8950f6008846f1b16031cad382cf287a58547b1882b0f9216f4ba8543d8f8e4d86bac882a9f7b3ef4510515d866a31e26c5c46f018e18f40088d8b0ba6306c8ae8a8d0ffa26d445f8cdca6370bec7bd8b3699bb286c52b8a31139a280c1b68cdc8ffb59647848b370ff945763718dd3867a31e26c5cdd308de031c31e915d003a53a441586d92dd6390c54683031516592c4da89b3117e2fb45018a1b16d2362ca83515d90565e64a744dd388de031c31e915d26c2286c5428a5714622a0c5438a8d139a291478483bf0cd20c3c6e989b5263650f46f456eb8db20ccc34e543da87a232c8d1515d88de031c31e80110bae0cf476c81eb2dd60b645468a1b150a295c5188a83150e291478483bf0cd24c6c22789b51bd2075c4a986830cfe1c248ae56eb951a286c5428a3115062a1c5228a031e120efc334931b1b8226d44d98dd308f2232c46a96ccacf740cc5085657860a0c344ed5637860a0beaae9c1bb0d3156de34887ed08be514aab8c62d16022fec758446f859a11baaa4c287044d550e293847288df11bc65b94e8a607174c7c5c6e30f8932de619896b85a60b54007850112d62b643ef911292d7367c4b58d9088df11bc4158cb714b628ac4fe8a5d14c2298c39e8383078a0c1480d87f70f1a2d64bcc89c6996f11bc4158cb7150a280c5188a8d1f160f14850830520362734bcc9528996f11bc5454cb1996e550c30649358e6a5792008c01114cd228e84d87d680231ec413a82cd26061ec413a919b150a295c9818cb1002232cc3b983f30ada280c5418a8d151619a44978d53114623244ae894f17ee27a4a9481a5060e5ba449a81f305f25be41eb8b8c97ef209436f8bf6a60732c400887b104ea4ff4adb8cb100224ff4a744cb199621ec416682749963004465887b104ea1b442268cc30e324c0cb649778a607209436882c12efa3ea43d54cb18f6209d485f8a85151a1ec413a82d505a632c4543800f0e7a14049818703224203e4306860f0c2218f46b8554381f24482711c33b1c4532c60088cb115154c0e28093031b2150a6a55803ea7532064709538d950a35045434c6b8ada31aa94cc56d14ad23e647c8a5aa1bf1cb462b509d805206fc5ab40118f6209d41668010a04b1c8c27c8b8f175232dc9c69299213931663908c591fdf1a5c0bb869280230044533446f8e4211bc9d487e3160208dcaf295490e6b180c1b4446f8e4241fc6cf846f28a500465428a571fde1ec413a80110e761cd45018f8b151a409454396a310322d1cae39428a04b28c45458383204a1d0439f9507134e268445f88cb0ada0c148e28d5305ba218c337867121bd3e2e39d873d150e1c6437c86fb05aa3e2a39ac73b0e421cd437c86fb2b0608dc11e8b028023004451850bf9cd22cec32b87692e6a13fc4048b4d217e1c02734d3db23fa580a39ac7210dae5b243484011802226d44d38fef14061ec413a8c85151a1cd45459025159d369e1e0829d07fd267e7349280802328c45018a57002235244ce8a8d119615b48158da6933b1204aa1401790a2214c00b81a103f1004650187b104ea3fbc39a801115150b8e04b82fc802326743d882751fde295c812801123ea)))) (q (q (q (ReplayFast.packedGroup 6 0x262619a89889597080c56586572a1d2c663b7800f091e1aca565c20300222dd47488b192eee004435f8e910022080c5ba803f040600443b6800f159637bc9cb4e918022080c5ba81012b9d2dd61f293f496332c6401f93f700212c661018011001e267c57dcb3d27ea00fa4cfc76d09321aca27ac8cb2c6d080e27a92830022080c362899f0caa3a4401c875105a646ca101c4f5250605841698011133e5d4410186bf0d960b54007850116ea3de43558af516921be2101c4f5133e4a0c0b082d3059a05540af865500222bec16a800f0a023de4ab88203086a1a543488fad22424a1419c924b082e1bcc7574203aea21ae4ab2843b0672117c76c83950c76178c20b81310406035a57dc4f5250619544cf801102c25d4401d863d16322bec23a849f08723de43088af516921be439d952a95f74a0c58c82d316ea2beabb3cd7515192dd6280843b16ea3de258cc2d316322bea6bacd750fe954ae5468a8b0fea26d44d98c6d17da54ac996d32d15052dd629284729633140427a92830022267c0b097511ef22bd45a486f90e76184416686550c7a123c21d843d210e295c5438b7514e6283c58c89d896eb1fd44da89b3123e2fb46928b75265a29a2941c0112ece4a0cbbbd3f7007d4a0e00884f525065d9c01f97670d9a30ca941ccb721425dd43334c3383ca5a5a4cfc2d3002213d461986c5196e4a0c31e82cd0ea2331c35a84750392267c32a82d5001e14047bc86f90c221c0cbbb8a73202a28f45078aab0b663a349185777ab1626d44d988cb17da1f4cbbb499f933e00fabbbca0d26a228ea65bc54f0aa61aca619ccb7186554ae536952b0b65577e29395da98670b4c00895df18661afcbb3803f05aa003c2808f79274a1be40bb86ab12e15dd624d8afcaecf1d9c11d95b5ab6a1c02619d5df09ea0044415976705aa003cbb586552ae230cabb5c66729524282bb3d5df09ea0044bb3866721420b54a545767859a13d416a800f0a023de49d286f90e7618f42808f790c222a1c54596ff2eb71f4c3eb87052ab15bfe4d08b9f0fea2a324cfc7670476267c3804283850e0a0c35a55df89ea004401e96970a9e154c35986cd255d570e5348ebb139d56f65398a0f1d762762adbca632b7a29ca9e5c2370e3e1bea899c00f0a0226c25a9c6b10f4913d616984f4926b28c492e8a0289eb24d427a80110d8a44cc5a94935926a00449e593f789fe1d945a653cb89ea24d416a95c3001d24d616993cb00221afc49a84f52bbe04041b2800f25a64e9457353cb89ea2d4e0088b3d01fe577a59ed0a1186e2d4c35a499f8a022bea49ac4f505a60b541b186090c5a56da27ac4f505aa004436289350eb61acc24c93f6926b0b4c00882d52796267c75444f580220b54b7f84f5167a24d2565c49915952cf63b282d31e76126400744f5adfe004427a9751167a4f2c89080f924961bd4307575184b65d1e4108bf8a6eb20849ba4b3da74a4f2a27acb3d09ea0044b7f89359d7e24d49d24b3d89ea2cf4b7f93a500224f2e9e59221007d5d162479564ae3f0f1480d4b3d967a24d63159453160218b456c823712692cf6b6c8b3d0e521fb2adbc00f15b23642850c6b926fa1aca27ac01109ea0b4c16a800f2952140485044f580221afc27a882b2b6e00ec01e87352e3e5d063b28ca4ae3f00445c385e32f324abaadbc4f51056004416a8c3305aa0b4c0079571891e116c4b84c3380221afc3e38b870bc60cd4bcc8c33001a3eb422f971e9867127cadb8b54964715342a486b28e6b1ad42a886b889eb004435f84f52ae23164619872120462c8c3f189450e6a1bfaab8d57116471c8483f869108ca514a27ac0110d7e13d462c8b22ae3f11acab69564ab6f5d7c35c4b238e42408cbbb869089eb004435f94d12ae22c8c00784f50e6e56dab10d6212ab124de54f8aa5147a283c4fa8383054a074c49b5703953a2aac51d89f32552595c80e5621ac4228d2b80c73b2b2d5be61e281d32d7b1cf480d56af84560a52b3cca69148e2a3cb3c89ea9ccb39943fc567b84ca071ab37c0951385596e0068fac9a43298c5398d21141d59660948420aa2308dc89086feaa0f22ec9b554fb803a08a257bd44f15ee1a42a55c02d0a3a2c0a7b5cf6b14d5524eb269425078a1094519544f8d2a0994348543d860a228aa14ca71153a293cbbd89d6a7972bf49c6c0390076513a869c33d1db1031e1ef880c802300446588653018e0b4c9ed942923fa0d8c6004db9807652aa661cee72c7d32c60088cb1018e194431e846f27fa330ca3994e90ba63b7471186d7065e0ce4b4690d32af240cc00d873d2422277455d89b503a611d4b6f4cc388de004465880c70caa19446618bf72b4e0b3c5bd8c290b7a00fc168800f0a0225c45c785271b71330e23793fd198653a29b0ca07141e28349e58a04998732c4237801126c22fdc66186d12ef14d862378cb126c2569c19782cf05a24e34b0a96af22421a2c1d182f502625c7a9c6c01108de32c406393612b4e4e3416882cf065e19443e585bd001e14044b88ba908be1a3c1d082f5252a585a9c6c32f18f25854b5e96aea6c311bc9fe8cb1018e18f400883391db21b642eb801d2dd653f415a822704520724144829103321bec38193612cde1f544d389a1117e2e7c9088a6313b2283c03582e0a6c32a745558a0d13ae4aa4aff83092035) (ReplayFast.packedGroup 6 0x207493953899d5a284450e89dd1afa27da9c1c8150b0d16c632b86591d2216c4230947ea6ef2a4c55389f114465dc450552c19c2a28c28ddc51d0fd93ece9a584350872585c8ce4df78ec64f6c58783992aa6397a6ecd2c10b3937262308afc96a305cc6e445b18cb2195c105944f0d2a4284b7881c1161e2d4424ec1e12985082e105849d0b62194c6ed45b1893a176410586cb0f8a204ca5d898b060651b49c48db90ec61acc35a848f09260654007805505a201642d185a10982265472f83b7186e054c06c8a8b2196201c5088a2d13863ab404a8dd8893b082c34d93892376194c2e78b5b28e2127424d9383102620646dc87631cbe49a402c800f076e0fb461b8b3d2c4605e405280630d7e1efc2d88703003e0384308805d1bee2a8c51d965726ed37de6fb8a372cae55ba6fbcdf714223ecc4ef977113f137deb2b8df6a377082c9c487631b7252e432b8659237600fcab6828d1e765e72a5cc7631cbe1db4aaa849f26161acca99828f236146ee6dc820b0ec6195c32c89951d221694b0b8055237551fe32b86592a5537de6fb8a02a87b10e4359543b893e1aca3b6c76d2d85504640c8f6ca74f1d645a34df7870637da9bbca3b13e62a5451290b71419443e8878abaa69f57e42ca92d2a68b0c644de52bf870650f284dc38324620c1484d52a18bba434a945c6110b41082e1058db985a636e49ed803f24a3195c3b4839882f305e409494309cd319a468281a52ec137de84d9230847f195cacf420ba71228c46fb820b04de17743e5833d047e20649c488132336575c95f83469bef082c137823f1032204c9c48df70b9e2d6cbb190ff28221824308904d15164e642e787cb060639a451a8a37146619a438292b7087a168c273805d25164942734c5cf0f960c0c5ad808f14362a0c1dc8dd9274d37de11f88131516082c137823f10324e2495085d90f960c0c9a793451bee28cc3e18a35146e2844334870513f23ab4734935a9bef4a849a7823f103237da9a7c5d9041609bc8264215abc650d410a53458bb2082c137823f10324e2400d97292732181c3128569264755dc8fe52a1a71228c411f8819150e2a145338a1b139a291423f830f1a16025446488cd119e232c5f68961110e23b496d8e370eee3caa7efc2d1059e55dc252897f001d35de01f937d2a91082e11f881910264e2432986570cb220144008d7704164afc518420ba3361774506803f068e0cf48698fdf0f962634b408629286a448c157820b25410abe11882af05294afe8cd85dd150a2a1c50d8a032eda0c1419e90d30f962a0c334870515a24d6c4d3805d12a6357c2d151c980ee168a8cdc5dd253e020c19a970d0bba0cd455981770f9535de9c48a31047e204c545823f0ca620045338a1b139a342c1dc8d769cd3269c02e89532646168a6fbd0cb100d2c364d38bed18da4d3c2dc4af78e0a2a0a403ca67143654ec4e647c38bb2306a11fcb0d047e4e246fb919b0f862034404826f076e1dac3e287c707d20c0c0ac860f0c12578c54586f10dee1844314859515ee28c41d88807052e09a40cc8c312b5a58fc382979e9863269c45f977b1405201e403971111d5201e8e48a028f87195c32c9377271230c4bcd865902f637dc8cd83b11f16007440383e90f860a2c14289950df61c04bbc91210c0a015409a47c39bee30c47c58a8b271228c440393890cb20fa46189577186e0a2c142801d1cd2466c11f92bf132a1f0c865ca830e0a2a1a3e1c01d233630c43e1821f038e0994ad147c3803a466c61883030f86088c0e38265005a2b9c23685a500ba432c978d2db14354afe6fb87c9131a0c0c37e87032f3a16742d1861100ba2a2c928d25114224d6c4fc5251af3e432e4d388bf257e280a734c9952f3a521c0c892510b3930c66188b0d9cd23df458688089efb1da459d4c31abba4e248cd934504de08fc6fb95d7068e16042f583b7100e4bc42ec8b810f92432c79f8303067e30c405595990e0a52e49ad978d021e01140a08f7ca68b1f143e3930d8bba0cfa978d2f10bba1f1437496152c361672978cdf72bae0d1c19f87c70dd25854b0d85a52ce2017438192f11422270c4ef831326b54bc677e9344a3374bc48cd95dca5e33eec329972d1011466e1678df7047e466c2ec87c504de201c4ca859d0b423ba4ab9519ba71255dc16784a5233625fc933519ba3365554934519b859e4e2432c880707d20a2c4ca979d1dc725c480b800e847f571ca36875318ee196411f86df28fe386211fd19b18ee1964a36823f0ea6202ca1d95c70b0e4e24bc9828b050a4cd4381871f286a5e742ce85dd1dc62a1454192f10cd24c32771ca3514223b8cbc352f1950a2a0c33492f125b6285c4ee8a1326922702bcfcead246227dabced0430e015e6e2ee9152a87750ec7dd5793968e202c32c83e8a5e34bc44d35787946a270c5168a292692277a986d30d15395df663a8a1eaef70e0c16d57798db25baca4382d69f1717647c555df8cae30ea5c0c6d717014e2640d95df270e00fc32b9388aeef4d2423f87ad19f54d2623f81d3062602549a48d04abbf206c32c83e31019573e3b3927aaa57127c85053f796aa3eb40e0802d08d54a0e5918439214146ce00895df02ed3c7628093aa9d5f1d9c380467d8c1e181c093867c959700441018acb0cb20f9c72f4e91801a00fc24f876f1e39)) (q (ReplayFast.packedGroup 6 0x2fb450d867d1405328e686892e8cfb4d4c6c387030c221be4969860909f2544a251c53307322b5c27f867d0c4a128c2b58ebc95e32a645038a1f153a328c91a830b1346066438187050d262a3a407cdb9188614cc1cc820b105e203c3b48af11df62034aaa815d09422f6277dca45073214cc6dc8c43101e37dc3d9899712c226445f68af10e7609bc77d8a1b1d5a3e3c381861125a6181c30484f901e603f4017800f28fe59046d9937a9df736e46218a8a95e320f4578880f9b72310c105882f107a14cc4078aaf07d21edc0ac89910c122fb430895c098870e64299826f0c4e182471586070b3e13e407996d701fa00bc56c87ed28fe0dac12f8263208616942ce8195155e021c06894e70446495a4bfc6270e525a6241ec53307324f6c4bf883d18861844a1a95a30e061ecc4c88bed007209bc2cf95fc9bb31f4c54e4c438a662ffe9699268931b3b1c50d497f873214cc9ed826f0ed600e4105972b1c920f842cf882e907b2914299883d1c5652dc3d9899712c226445f68a8b150e1dac1f093db12fe1844a1a82b12b4608c439282951dce072450b8c43143925fe3b593db007200f429992d30c0e182427c96510e063bc241ec5330ed6082c01c93db073209bc2cf882f101e551438187b317fe2a2a2cfc627107a4b4cafc84690b06408a299c20b151225fc10583990cb2195c29981c51df600fa299c6590cae00fc522863d0ca6082c4bf94b727b6167c545876b131a1ecc4c88bed0a662f2430894350bfe1f4c11887030df9263632c8657007e291431e865312fe52dc11f859f15161ecc4c88bed0ed6286c299898d0c22586c661498d8732194c32b84a512e2082c4bf823f0f66167c545899117da1dac32c8ef10e06588c6ec497f84162a243d994e513222fb431e86530cb226349c18fdf087a554ca5b950f12fe08fc5148a132b3e4b6aa72c6530c7a52dc7ef843d2ade194c31e899117da19644c693831fbe10f4aa994b72a1e25fc11f94e52b3f1c0c6919266a9cb4b6c0258a16a96f0e64542497f8732082c329898d2706195c3a981c529ca3f7c21e823f094a14046cf897f0c1a1c0c07195990f6626444a893a1152a28cca5b8a1cab3328d454e94b7143d554e7ef843d131a0e649c186530c7a160411f8a852a1e29142f595532adf012c51655538f662ffc3d989971212264445e8bed14ce286c501963b206a33c418e850d06ee0944310550f949e012c5384fdf8cae26343a9839904160714a7293830ca619645e4950f1fbd539631494350c4a17fc754856725d71bf4900c2550f493f7e3d984a512e248045ff87031a4637660078dd90b49389e51a8a070f4e287a4c6c20b1512263411f8e270c222a2cb6e87b29c4f194c1058e271792263411f86570cb2082c329882f007e0e643b58ee910163f7c145904324921bf2713c98d047e1ecc4c88bed25d6389c308954715154bae4c68653073208fc6fb92eb0c7a14ce21e85329c4f082c3298e270bce1672975ca4b149e28a45c88a129c4f0e643298657094a25c432c898d047e1ecc66884f92cd21694900807701022ffc01787032c1937de54c8df7143d2636313898d29ca1f9c3f58ad9024a04bc306904323392636313820b0ca60e6431e8801047e26345e4843d1c4e410c54287b3132225442998a4727421c0c37c4e27aa765d624c6c23f0c4e194c31e83990416389c27c92eb0bce4f8c41b898d20fe54ec09793e8a5d70e6431e8653100208fc71384f90a02189c54292eb087a410c83f87212a761a4c1b581990a6648d44fd52eba33a01dc0408ad92c31389e52286272c2e467421e8a850a67299c025c7b3131e31a44cb8961121211fc7138feb19ca12cc858804b01321eb429992ea9d4b11fc04a8cfb21ee3a943d685790e7e1a9c58f83c315910af615e81b9045152e600f80d6a8ff06d434953e997f600bc3f682630d2538ae40b8e2aa643020c17a5133a6421eca77dc761103a0ae470c4e53857a08a413287a49bef28d45c88a9c9947281c1bc8a9c8b3f205c72943998b3e194c72f83992aaa328c77d8df70d7a5afc2ca97889df7167caf48ca3103a43543298e511cbe0e64aaa8763041657e477d86110c5250d43128ea90ace1bec7f9954504aa003c01f87a505a2054c364834127d256bc8148a93154e27c451195b3141540a6b9e87b29df75a3c72f4ca38b3e0e643298ca31d2237de72f8ad70c125a3c0ac953b1679328e2cf86531cbe0e64aaa95f920510e663b1865316ea0e6465145b1952a28348b189f28b3f1d8c2cf85b11bee18a4b0d8e912b2655b477d4df79bee16c472f95550ec62b5cb47849f1df754ec35945b18ec6195c32c89950b623bec24f84132a7601542d2459f8ec637dc2cf8e5f10125554afc902921aa127c98586b3186e0a3c364879102b21becaf1823503c940a672f968f1d231d8c4048e5f041650d43139735298657bc417459f8ec637dc10586570cb22c3c4ca8e91297249f47d9859f28fd3ece3b18fb30a02127c9858c37051239e43c886fa9f673abc781828b1cf13a4632b86591d221d8c4ca8b0f1bee082caa9849f1f66002c28090292265554eb5690a09f67127c21a8fb327c5552615d841703fa09a2a9dc68902ed530e3b793f5297720241f0882e8b3f007c00592830d66585c30684350b3e040ca7c8bc90682179c09080d6a973) (ReplayFast.packedGroup 6 0x19f439d8dd900ba4cfc308927b0cd23b0c34181a5276257cc77389ee9bb33ce44c888bd1bb243545024dd99e72265c4b0899112a23cdc3348ec30d0641649d883792be519f67f987032742281450e867d152908560818239041640a401f41038416012c2518467047208fc2318459087a1f3c31386091c56040c07f80f3001e055c137802f15b21fb41b5825f04c6065410a90830686168411085cd2b5e3cfc92b8f0d2cbe31d63d98991131e22f456e82db127e59cc0d289bd1a16277a10ac26f0c4e176c99f959b0b8a01749c0910f20b20064b0941038472189c7158609094608fc025846308ce10f41058103005203e47168125042a1fb438185cd1926282c5118a931536584463a4c938f6626444c7895115ba24fc9d08a6b13a2281c51a8a1f012a4ed249fc93f1409040e017897f020508fe025846308b2119c7488e5f0ec62b5c9f88b3d10d2104a11cc20b094610f4025846708b2238411c823f0cb2195c587876b001e588c3818c430f6626444a88bed07324e845028a1d152a579c8b94c439416288c5498aa7153658cc9d049718e0a44ca11cc20b0ca6012c251845911c2196432b945d047e25c46ec96690c4e10f42338c430b421f3c22c823915b25912621d25b15062a143f68703188508e622c8467087a166426a83430472282c5118a931536003c51c962307721c0c63ad31f2a1108e601f87b3131e2b744c888bd12a22abc0bd800f0472588c38087030c0a04d41b5903f0332324c92b8f0d127e44cc63a503f8d0e0b6c5024dd98416128c025846708b2238421e81770e062a0c5428c43a2662a224b8c6270096116432c86571c5a2b643f388012c89238632c86570ec6104c587800f097e3322251c4a305a2128c4708c431d22189ca1a8611041636e4137944f207e1cec4b884751bb22a845498aa71536213e3828669109d37663d98991132e2fb44b08dd892e325c4a424dd9a58e37649a7d7070d4537665478a990e0a3762963ca95188a2a7281fd4352e265212251c20b11c2310c313903f09461844b368a88a4f72a4450e8ee7152949363d98991131e2fb456e924d2c7e3b9c50b89c12afe5aaa926ca7113ae283419196aaa40300ec27f93aaa33b4ddc55050d5943a2a541bc9366a07f189c10590298ed63beea5d8810988723849698efb11c2310c02548e1a052238281ad381155e282a814cb0f0ed62652470c23f11c2405c2d296170a025212470c8e1161d3b5636d946891c31dac11f85a52c2e140402e804b0b3a176c10588e10cb2195c02a800f2c461c0c76a87b313222fb47788a8a9e1f0c2ca8f4efba02e521276aca0b14462a9c99489d49c4f2abc5018a1b258e2a2a470c6590cae194c025820b0c4e4f8c8ce85db047e585c28084f91daa23848358ad92de52386a2e8e2711c204bc83f4e2780ba517431e87a79512389c3d9898f18d22b744c888bd155e2a0c50d8a030f4e48a451689c30b72120c75d8d2d09024934a774ed58ec60154007803f0826131c6644cc3866e3b52621c42d207d2bc621c8f0e93731b3c93d439987322a724a3c48f087524feaf695c28c9f2fb49c4459f9c3a1fb2299c6e71371012e105804b1511128e928960287332a645038a1f2c862a3a025c5330732082c0258753038a128c327859f0e321134770909d1d565a74b2895e28c9f00ec41e8629286a18947548ff30ace1e9412a8ae724cd128e02587530732082c0e284a30c9e14cc2cf803b107a18a4a1a86251d52159c90086fa907b4b4c303860909f203cc7549512901f1844814464f8e3211347d486930df61e940c782b71289167e02590d50096128c299859f0c5250d4754964e8b3f4b4cafc8dfe894714cc3a993cb1649012e2998399041620f44078db904de012cba982cf0ba2128c327893f0b3e00ec75e8611286a16540f489410e76513c3d9899117da265c4b0801d1436301c4a38a91146e19a40bf8d5513dd251e6768a829283392440483e3105d24fe299839904de0b3c2518a8a8c9f14cc1cc826f059e128cba98a99153a167c01d8ebd0c2250d42ca8ced289e2a3a2cfc03f15ae30043148dce8947189cb6b859e8097203c10585331b720e64137883d09462bc401f81370fe252dc52285eb1886012c21e96f10d29012e5438a1b0f6626445f690a9132e242446a8a67206a012c298855b0c9e25044a3893f15da210c946837d02260f2c1a84c43950e1ecc4cb890913222fb42c08a1b2152299c541847f0e0a33b49f087d506fa1882578c20b0a66203c6dc839904de2a2c313975925a657e45e4480f907a36e46218af1101e1da401f87b313222fb46618a8a9d7b4b4c30484a102ae2e5a661c769073214ccba985d104de286c661973f1d79330e9a7903f0c22330a75ec6910d26316c230819129aa003a407caf1073236e429997530ba200744078c4304de20f4724880907c6101c202803f0f662b5c60089910c2218a42ca953f17da5ccc00481e9044e5b045458ee72c692bc66dc8c43073214cc1378ebd15e21ecc4c88bed15163bec52589fb14260de49a987030e0a4d8c5234efb8e7609bc2c085eb1df53f7e5338db315053bee3d9899712c2264445e8bed14ce3bc45438a032c7636cc38187d10e161c3454186930c42066408e82e095e30e642998db9188609bc5784ebd9b72128c6218533107a00fc54587b31322))) (q (q (ReplayFast.packedGroup 6 0x31a41358345068628b451a856d1fe2025c04c911f0ce2354a1a1c3450ca6299c025863d0ca609ac9ed82750f66263c634834315ba07160e28a84868b012c31e865327b609d415987b28687548c5088a1f142e16cc2da8311012e026488f8671287d0bbe9ed86530096085413a826b0c7a294c52e8a5b142a28acb1c83110f76263c56e8c6905f20bec0eb80970132447c85885b30e7e15dca014215842a2a241a1847524fa194c31e82ef05665a943db43438ed6196432b8653198e3c4c7d942ef868649f43b593db0cae194c0258a2b14c228544f18373064e1edc4d1898f0e062b74ad186fb05de52641448ca1093d0d0e3b58815243d0856025865327b618f410a882f1cf20a3caa2930b0e0611d41a187b314de28e452f8a23154e15b42d983731d1a1f521a1c99105662fb45158a6125b6285210aca890f660d044c78c690ca618f41a1828f261611d410a43438ca639e4533898f18d22b743b593db0c7a41ec23a930b2c52072414494170df600a439087e1262656240ee43418096295a177ca2b26160724b1c831105f10ae620c841f072a0e84133812b07690ace4c78c69042b41ec533420b900e2a2a0eed2c1143507162418481280506b614b96ae82072a1452b8a452d4e299a07eca571a36299a025c0fd0ea6012c10581c5056618a4a1a8ea90206207410a4103856650d407e87530c523aa47f9971324ce0acca1a80fd0ea618a47548ff32e2618440ee81030416012c9c18db90572003c54481ad0b9a028c2e241ad90220edc0a993ad155e06b4aa889911a022fb4ad0809514cd06b62ed807703590ae6105804b01fa07140ee82b30ea650d43148ea9007e158c27f92ea85672b5c0ee810301fa1d4c11cc83d007d077602580fd2ace0774314839883bb040c07e875327b600e4025956725a61824aaf81dd1bfe1684ba7823883bb4f6c01c81030c12557c02582b30a6a0772159c20b1511077602581dd041603f49c181030c124b4c3a981c5047e3b5c9ed8467087a00e4aaf80e32ace128c2d09551047226444c780f712a22b74007893f1a461c0c9d09598847f00e401e8afa83bb4f6c01c8dff0207082c02580fd038a040c0ee8b0e842b0afc3d141dd81fa207402595670ea60ae41f085b10f5218a491c85a5099a1682081cb0f01fa0774081804b041603f40e282cf1afe085211ccea9005e0acc7934215859e4f6c329804b0b4a405c771961716322bc2081c0fd161e040c0eed4350bfe0d12081c0fd0096082c0e295670ea6040c2d88e2d01fa1d4c02595670416071408185b1270608fc1d882ef08b2119c32c817b06860d04470800f1a461c0c5418a850cd2085470582b703ba13441134215842a08e22d8cea9005e0acc3d1442d8f320a0437d410384162a2432c804b01fa0bbc22c84a302f64e0c11f83b1085a2014233820b038a1d4c2d8834111c2040a2d8c04b01fa559c1cc44a3a88638b47f3800e885b559c3cc82b31a4600bc0078e2d02f60d02177c0fd05de50d42ff8345161d0bbe58780fd0096559c17783999d523c7a081c34307621ecc4c88bed117a389c02e81350c0a1c045c782890e06040c68c434181ee41b2177c2ef047e194c31e820b009603f40e287531dc2169402e961700f614040078cc90f4d0bbe216804a847f0bbc07e41c58d8e071211cca0b14462a4c51c8a9b243227c210ad5510b62193c4c841ad81b6491400c83408207088473a829481fb03f4168804b09461164a4280fd847e082c25181ad042a10f402584670472040c6dc867d07321da407e803e873308fc11c81ad07323b4cba694348733082c251843d0096119c0d68215020636e433e80fd81fa1824157c6112cd908fe10584a3087a012c2338239035a08540818db90cfa118c3d9899117da0e6411f870322662a0a11fcffb2b46578a10ac04b08c6119c7488e5f0ec62b5c9f88214847306b4081862700b6182210acc37167a21a435d41ad894610f402584670cae040c32c803f27b608541058653047206b433e87b313222fb41cc898f15ba1dac004823f07c22a0c89982af0e0650d42ff9652855f10f423387b3131e2b7411f899117da0e644a885eb226619a46af82af061628243828a0c855f10f423391330cd24b2c12881990f6626444b888bd0b02280c0d28995056a0abc0e4924d0a2a0ddc31042af88c6116415782232c3a3b0a4cac9f30e0a27ba4b8ca21144a25c450e423f950e324c49f8705151506b632b8659007e1dac025899500aa06b42d042398096195c0818659007e1dac4ca9442842b195c0818659007e1dac9ed86530012128c025820b0c4e5174a2182151512119c313843d155e554464989910e0622f43f6817706d608e450184d505ba017441b423986862a243e78aaf19261c0c3f6836b285a0bac92b8c751e1908560258055106e06b625e84d30d65040e11c810324a24802081c20b0096128c2338239047e118c22c843d02060854a56800f1c5600a433e8c43010e06b2621c04b0946116410a800f020652b411c823f0416176c9c98dd88cfb2a845498aa70e0a310a0d6c4631c5609bc233843d0f6626444cb895117da25841cc867d0e764c540e496492a5218440d68ec389aa16820d6c1ad0446089415d83429c57462caf14dd984de119c231843d0bb638b4887802f0032467479c8991132e25445f689610732) (ReplayFast.packedGroup 6 0x171430786090bd213e431d813124d2101a251c5351461101e251967d0392475a1e5c1c5042a09d401f865302ba0f2caaa8407172e12844dc83e3009627ba329c21500960714b738275079600fc329941317b2140405089ee8ca7085402581c52dce09d41e5803f0ca612344dc89efa4d255444c888bd19b926e6050917a8ca7101c3d9804b038a08544c78add2dce203413a83cb04de00fcba9923d09423af42f4800b001a2c043ef81e90dfe063c12a82d70ca61dfe7b18a848ca70cc41104407842a09d40e283cb007e397caf483b72aaa0f8c9f88b010fc61f7c9348aaf0f6e26444cd88bd11aa213450d93dd146110161a282fa87975b643948e56838b2a2410a90bf038a0f2c991876904ea20248fe8407080a194c13784ff15165cd476487010e06063c80c940104420b3c79b87b7132219665f68ef08ca7085485f83cb09fe1da472f97350e02065ca0043cb94ce09d432995ef009642fc0e286531516085413a877f14ae2a142ab856d143600fc54381370f6626444cb898f17da24bc4b08add18d219bc338899d07961d0432c499da1523f5494643cb9cb626746868659106607641e5809706011dfeaf78e5e8ca7071485f8a8b0efe194c3a98a8692e320448ed880c927f19a467696f48c9f1d04ad54557903a3bba29aca8b0c9e2ac2251caaf17ad120e0c981e4838b085485f81c50ed25b9cb61434183325e420e2ca67042a42fc02583410ec609bc0e295a90e42155c811974b0d222abc21e84650f6e26445d68a571a4a18442c141c5adce0d043b190bf038a012c3d9899712c21d8c39d8a1514b6296471986a3090614d42514341a17e09d410a8341127e09bc60490bf2dce07163f885eb0f66263c56e81c5150924fe1a08215127e5b9c13a90bf07d2054c9d69555076e5b9c51883110f6e263c56e8971132b1ad40e482f892e30c443db899b109a26445d6917f2dce39443e785eb06221edc4c88bad133621344c78add0ada286c54381dd1a1607244e686bb093e131c26586cf01b227a402e91411a36163c1b7953c927f17ac02590bf042a5b9c72f827504de295c60487b3131e2b7454287f1038b28c41a281c50622076417c4917962a18ea470c769101213fc56a96d90fbe08dc37e4899a4ee36aa41ecd950f6d201e185943e900b215c42988390cb2025c87c47a981de0d523d3c7590f332074404477f9516286c5c88a308edf1df43bd9181249d196642f8833012e48b232bcf8311320d3a302c44f12390d0eb308a5684eb0854025827500222b2c9fa876f05162d1c6f78809068608fcaa287010d7e1ef49d2851d0e721714304802927450d0e10a8039009609d4008876f15964fd41478343007a08fc898930a84eb09d4544439992c2310213ac6570ed609d45338e492eba1ecc4c78add13222fb410a93db07321dac32b8ed704ea299c72483b710121964542826f050a00e401e8a1b0efe3b1c3818d232a821e94302903d194e023c04f946f05f51dfe4c78add132225443b58e49101219641379555050a0a3c1db8ed7007a2a5451d95b10cd20c4417d808f172e171425084c90986088ca4481992dc519f65f688d509b5196611f87912a89195e10a876b07323bea26dc373201d0e6632c821527b6195c26d83990c09136e10a876b1c920edc40496e7007200f4b1187df0c120b3c0718aaf0f6a264446a84da8cb34f6c50d465784ea299a1ccc76b1022202414583992a89181601c8f1d001d136e518957b14050d1650d83b9146109d602585a909b60d149ed8274868b0d1410a93db0c0a1d8476b8a8b0ca7286c5188ab10772193e83a89908c0b08541a290288b632d5c0dd802e89b70d142d4821529864fd41478039007a08fc6508fb2868b0d14b738a30868b0d1410a93db04de16c401c803d0ed61c8475595a32932594426d45b186820d142d4804b27b609d413587f10bd607162b687b3131e31a456e899712c22a1450d8a83038a19a42d9919f16fe4b8229ac3110f76265c4c7896115ba2674a0144d1a7325302251d6e714550d1693a8345146112069278aed06de0fe2209c36f15d90d0e00583430d750d161a0856d0b5208549fa828b051e0edc3b788091b8e2a2454383110f6e265c4c7897d15ba31a417d8099261611d42d98345076b1bec1ccd4170fbe245a1a2c21516ea4fd4147930b05161dbc34d826b007200f43f88343093e26e44f486fb054a1c0c3bf89750ef90d0e21c93aa85df1afc85042158cb2195c10a803e84db28c41778a86842b0d0c02593db042a004413692531cf2206c50d8a31150e012c00882b30ed60bbe4f483b905de4d5a1a1c215009600441368e7910262a2a177d07511d50ace36695ce84db012c008876b0cb2195c329828f05162cf498587010d964ee210ac65314ce0d049ed86530096085413a826b0c7a2a143d9856d1322263c4978c690ce241ec7828ff0842b2a243298a670f660d0410a96e70ed64f6c32c86570c7a26444c78bed18d241ec23a930b05121bec38087030a02104c54582d11de108560258653042a0bbc31e93db04ea17ac1368a671462286c54282b309061204558898f15ba500a159c2b3156109b65298a2b14c228541b9963906222ac49828991131e266c5f688d515ba31a44269071069e0d4417c8187208e09b2177ce5105de0854025863d27b6194c13a87b3131e)) (q (ReplayFast.packedGroup 6 0x4e12621c0c1066e0ba40b98eb7013a00645ecc2ed05d50ba606082e918862f6401f849119292f660608c43013a0cdc00c82b51b56089c0d78bd9013e2d0a174c09d01820cdc00c807500fe02ec167962505d2138c24680a885d3589422b83a1005e0aec649409d81820cdc00c86cf1a02027401f84931886139403a8547187202a204ec6cf066e00649e180c1013a05740b9800f1d6e123c03f84e509c6147c062c3a12da200ba060c33700320ba436793c31a0e00ec06080c50741341e2ea8c949a03078415a8226818b0274007848f29b9030606082e90d9e0cdc00c93c3018a0bd463a803f013a05740078417091e07ec35c4cc9892624fe2b084e085d30ba419b85df0bb61754062801908e2332468388171a02012c545939f15121ecc4c88a85127e2a0a683c41b07c63252680c81d17a5332617485db0bbe0dac1d2804b2a2e32864c88bed15164e7c3eb42e980320cdc060847119920ba417a83a529d111c636d978485d303042ea8ca107420b44054815d16a2084417484709993031419b801905821b849bf8dab031a324c1d08ca1835e06f406082d1001e332422b8ca129d133260d782d1001e17540608019074a02a40ae8b5104220ba4a6e4ca180321b842b282e909c111c62ea94f9035e06e40de85df018203142ed833700320e840178c75192604d416084d119421384238800b015200ec0ae87710836209c653c7df0df132862ea85690076325616880a899274f3c63ac03d00720ad41138c37082d310e19b80191d6e139427181750a3e30c61d094c9005d0ba619b801905d2027c248848d0142003c64a803e85d30cdc00c82e9044e36ac0c68bd983d200f401c8bd885d30b0415a82e908225c3c16882cd001e10e424587711e290ba619b801905a20b3c17580a905d205740b9841a98133dac5394bd9894e2f5e00580a8976b149ca024bb382ba0fc25cbc09d02e639ca5bfc32326c92d36360869096334a8400f8b15810a0cd42ee943301c113365878691007a0a1c26687a0961f1a4476287ab099b13347d44afb9262234470b4af18ade2a0256bc3a510421fa256ac1a512aa2ed4032806d22892abe19e91c093df1c84ba589ef0aa21aac3b8923d171d27be37c86fb087248f4ac186c30d2e49a44a249b99e1631ec7c7497787060a948e883f883db0e0c1e28cdf049a26b445f88cb109a0b6c0f6916892830c6c1e2901f122f232c12648e1832a1cd435a87670de23de401f48039002200c0b1484b80961c040cb8f15280200f401c945a901f170c2e3865b0cba0164007803f0ed63bda3b6c7690ec6128234cd1210d2e06fc0db94050a3600ba329d7432931001602580052a764a1c0084637827a341a2abca632ed22a5a26cc30f13a9128e38f8eeb0f4511ae0df8692889b1b0c570413982720434606436593824d644fb42758536217a136d2d71c3e1dea10ac70b232906d64bb89aa820305cc26c404b8096085413a810100222b2c0da8e5f0ec65554404881b089a1afc7559125275a09b4566863724d218242e2846b033218442eb86910e060d9451d8a1113f215fc62543659516286c96d9037186109b6080804b00221d8c565821506ca202440d93a7036a2a2c1368a1a86cb012c08080110ec6113479d8acb042a397caaa8365093e09d4404881b07d21afc35a81c9076e06d4a2c81df14ae003c9f882d10c222bd45338a8b20321bec38184a3142227e442589c289472a2c81b82f911922fb4bcf444d8202085402580110ec6202440d8e5f274e06d45658275224a4eb422686090b8a128c3de86b4889b012c0808acb04ea08540088e5f0ec6202440d81b5274e449422686cb0d6a128c304453397662852251caf5274a406437d444d836a012c080821500221d8c404881b1596397caaa827506ca4eb41f4849f02a64c2c35986cd0f7a1efc8d8801f01be064c37d8703041628c2203ca61142a29744f1837326ae0f2e8f887d886cb012c56580112bbe206c3b6427d8d9a34720e2c439093d06d60258101002208543b18dee82032a2410a81b5038a0404a0a827d0096300456b920101ee245a080c27d036a08540808769089a37ca157c6bd0d65040613e81b5038a012c3b484ff180247f49d78b4d01f204041b2800f1d522b9a13ec1b5038a085413a8c0123fa2384b739124836b08540e28275007e0f2ca5681b529aa504c5ec850102ae003c30482cf055d06d60e2821504ea00fc1e594ad080e09f425183e31c9214cc4a0826f091a49a43d9899117da06d43089648836b123494486091ef2003c0ab80f309f21bc42e2802f097a06d434c4533a95a012c05089b9172e3af4b9b84a08947085413a803f079652b44b8955502b21824934880e84fb071402583cb042a4e5c13a803f295a101c25183e30aae194c4a0827d1c921cec9cd87b313222fb452b89ef08ea5354a098bd90a66003c27c81570c12184431d813302625c3c50d8aaf1dce2a2a557d13d154527be3d98a85132e25849a74941809617a4ba94653a95a012c05089b9172e3af4250853595ea2d24a4c44a3880e085413a81c5007e0f2ca5689712aaa05745cb8475094226e45429551132e2584251873b0ea61a8c96386692c81128e13a803f295a286c10a83cb12e20edc2514407842a09d40e2803f079652b40258e5f0ec60edcaaa83e302ba054c0ac89411f0e) (ReplayFast.packedGroup 6 0x741678ef31042204c5bc8ccf007207a4b91821e98831b3437186d91882310a63ac31b1f69310e2e78c4298b7173c7c58fbb0f925e6c36c86cd0666315e1038c41188743b45ad4c418b9e2f6460fc03b02be316ca384bd9985602942d0800b172f18bc2364b798dbe207c7dd42078b4652cc028800b16b658b42e340a3a4de2e246ed8051014620dc3328f2d0aa6081ca464b538bba47225a1c707261d26be6a48c6d11963a924acc18d1e8924fe0d28eb2915311e423e8ac69133253c4ac8add1152231417e81f5015e0b7a330c825183d15865438a851b0a2a32272d39f151513468ac8712898f0e0c5bc4471a50a47ba20ac6cd0f8d0ba669489af15a50a661fc83fb05325b12080d0192049033e0af84be818b123c22d84e0818300bc5fd8c56811b006419b8d01013a0b04a758dab007e05cc060802904ca095c13181bb2a921084b93815d0bb6035c046940b018a1ac42618e52818b13843c786fa8183006404e82c1066e53ac6d581df018205cc01781c7018a5d7c247845b09c2033c080842102ba04bc06b40cf8f2e2d32062c33700e62e5a060c02b005a15940e384650e5e2d4c270409d866e006404e8899018a1b3c68093c3019e00bc06082c129d636ac174803f02e6035c03a8415091e5d7a174c56519921d6c29387a481830b4444c80cf005e031419b80190d9e4f0c17480c1091e003a060c0c5066e006436793c3001e030400c80c50d9e176c5d784d1128d0a3e21083e3104d033e06286cf1afd031644c80c1066e00642388561051e134c26384e5186200bc067817f059e583c06244e5874a1394b8782d1001e10ec28d91ba89cb0e9419b80cf09ca0ad420b82930516505a272c075059e003c06783a5066e13942e4803b0ee22b64277c4f70df1139603a82cf001e00fc277843a851f11c444c833700320a3c15d82b5005e13941678bd88b93205c1f1841a89cb0e9404e8337003239ccb8782d102e61392147c47111320cdc00c8227051e13c22b0c3a5113203042ed833705821b846598c4d25f249ac290863489cb003c22b803f091624fa238c0c10bb6177c19b801909ca11d423885c905824dfc0e48a890f66265c4b08a8318822a12272c8990cc2139401e80c10bb6177c19b801908e2158244cc09d066e01fc0ba8e728cc30cdc00c8471007203042ed85df0ac3158427882c10b93310c02594e889e30cdc00c8899044d139606085d50bb6177c19b801909ca01d401f847118620ad427885618dc23462278c03f097e089c9be828909e215943d2852709c113c662184d127ce1bf2272c0c10bbe139427884c5007e027400c833701ae0ad463a82f31b5513c606085db0bbe357c00c83371a0e03042ed85df1b2a105619b8019057a105401744e580320cdc68380c10bb6177c06784711862139462186e1082913962ea84bf0bb6177c00c84c5082a134400784570c0e148427044158032159427082e988ae003a060c09d066e006406e8c951986020c03a81730182198420a8d0709ca0ba42e484f1009632c426285608b93105404e8cc302e6006419b86cf1a0200fa278c4f10ac34a742718abb0a3e0af401744f18dc6357a272cb430b911056272866100320cdc04e80dd0106325420a804b196213146cc82bb005e158427895f709cd3666272809d00320cdc06e8083009632c42628075192a089c6d5818d001e06e424594dd005d139664a80190d9e124c2728561005e35fe0dc82bb1b55105601e809d19860cdc00c8d7f0dc639f420a82cf279d35fe060809d00320cdc06e80750106357c6bf8d95af0a310a6bfc33700320b042b182271b5613940c6848b001d357e36d86e118851986060809d00320cdc06e80830cc23cb436d86e10d9e1b8c68cc4c51885198604e8cc302e6006419b80dd00ea12fc6838b43013a330c0b986609a0f06bca58803e8cc3171c25fc6610096199a060c0c105d3027400c833701ba0bb400c8337013a037403a82cf001e330c0b9848b007e0ad421c821f05220a2438040c180320cdc04e80dd00ea3254167800f074a030401781b902fe0aec6d586cf03d20a3e1488289282d030622b84e309be1b842b097950a421fb204ec0c1097e3934060809d05d21b8c26284bf2e0a3254147809f059e003c2468d0701420064332803d0a8a07a426f817f08ae00ba683c3a5102e4cbc291c7e90a5218d2147c523097e028404f80c1192a0cdc00c8d071a320ad4147821f02fe06bc017800f08ae348e27b951a9a330b341f84d0787c200fc248865b0b85325619b807f02ea3ada291c4bf018200642919269091a137ca6d80c1066e325475b81751861325619b807f01760312291c4bf0142027c04e83370032148c05d8175192a00fc6188457001e06bca584c95807a49a4006845703d205fc0174523897e0ba436d809d01421b84060833700323adc03f80c508ae58940d794b1007e53a432d8c20897f12fc99c8173192912fe25f8c94898b012c6cc44bf85d21b8c36d86e1013a030419b8019007605740b98eb700fe03140168523097e131425384391a0e14a400682cd2809341e0ae80c52a4e14ac56c8c428a47057406286e30dc21b6c167962508ae137c29085230a2e549c62183a50fd9324e2b7856d14c9310e5448a8715162a0c9cf8cec85d30274060833700320ba401d80a102e65e1499c8c43001a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dec5458a31151a0b349de8a1a997f349448d8c69255641ea65ed3691251147e36290af19fe50441058b7b262e173c5458a67139a28c4166851f2082551a65dcf351e1626d4653c8cb192b299c483ca31139a342c50d44f5a87a2c8ca1d420b8d8a082ca668cc6841713d41998cff15161b1427a8bab041617741998cff09ca2b2c9d48b7b14622a349348a1b09ca184448393bf0c7a4b4a483c7031b3d082e3628b7b09ea4ea41998cff146227345338a8d078a2a2c28f88c9119623544da87f70e760b341058a1b0e061f4483b451fa03e2a3227ac6c516f6241c27a804b282220643ac83351f7628c44e68a7514ce15d428f893111a2342c50d96a317ea2d1ca4e83e70a8a12fa56dc04b14ea15d4634851f9a5a18f49d344f58c22241c56d90af066a1b145bd826b09ea3304701928700fa003c9378ccb249211b4016851f058631d63a887a495b71b145bd8611120e2b6c2ee85cf05a22a2c5188a8d139a299c1e282cd059e407c1058a1b197e003c46487d1087223541a7822b16952cb60068f4495b7207ca3249078c22241c025881926121392483c611028a207c9844139827205148f085d304d62cb4362915d0b5227a44e68a5714ea32ec1a1856f0026316c4908909255612d20a2c6c516f609ac09c915d0b521dcc5188a8d13d2273452b8a8b061e0f1463a85eb1596286c1b98c930c3a241c46b88ed136a0d4496c8f0b182e051414c4907939a28c418788cb120e07748d181c9039e2dac5228343002612d425c91e90a5e2b6a649ca31061e13049de95c5134e14fc46591a31d3a193263ac6c516f628c41e28a8b04d6295c2728a750ade13044d389a1123e2e7c3fb873b1f0e316e52b83430b151306aa387d30e061d4491086b509061bea09cc2cd0d8a2dec6208139131213045968f3518af27345338a311f12286a260c6c516f6310409c8989146227a45458efd0981310694c8a66827309ac3628b7b188202ac19a8cff151a299c43b8a3113d229145458a5715060d0c50d8373061a315c46b88ed136a0d3c1a883fb079a305c13c813898af286c518830d123e232c63688670b1e0774a248f7b238619ac02181cf107202644314c418d8a178c27a4bdf8c8241ea5ecd01500962cde5ef8c9314a521de88393eb166d0abe527844f15290a0e1e28a2e84d709ac0db8fe084d7499c141849b17b21b149338283086a09ac34842838d8a0abc141887684d71e1c13593ee97bf324c71c4bd9a4ce1b1468e87c710ee10d4172869496a728ec30a8a2a93734fac17c4877997a0aba397c7f9136a26cc6368bed0b661f6453842839c261e1c570426b83921b145bd8a31001a10d42478499175e1a447d489e903ca1cac397830d04d60a0c5458cb5103221dc16681dc90ef2a341e2810b061a291453388c911962eb447689b525b231c460b8e251e6a2b148358aed14ae15b497944f58ea21f2c19a89cd14ce02546f6832f23c22a2c5d589e9060649a435984c10d6a10d424781c9148a168c009805d10ed13064e68a67012a2a3451883c514ae375c47689a7136a4b646388c171c4a3cd45658a1b2a8e0dcc30e829888fb1b7c5d540a383a611f439f86a8810f31c41e284f513690156043863d16b6023c0518f8f0c22380c02e931b17be0152051cb53134d021e2e7808700ba168430889b8813f057c2e140879e1626d445f8a8b00ab280c16e838306f22842028c5cf18b6204c04f87cb1ba62eac02880a30982021c31786270b9e2f6465b866502be171c24d846d0b460154a594bd98b9e51c45ad849b00b211b4a594b7991d22e7c47688cb1e163f0c98d40878982027c6e98c5b1026173c3e5805101462eac9438e0313a610d4236802b00aa021a4e9c5c70b86057c5ec44c1813e316c260846908c2274c7019023037606c4b0e49d39c421f7c75847fd8362408a028c09f1ba60144260846718861ff4701896b983e30aa3fece210376408a260c09f18b64a1c71087df2ba501462e7809f1756374c62d882110262de426092870b464f8ca59862f1c420174004800b00a2589c5ad847501ca18f4b6787fc8983027c6e985cf1756316c5bc84c10b3e2dc4248881316b611d44b5866500721dc423180e508b220842e789d300ba2bf45ad863d0b3e2dc423a87fc93a7329c2d0496b8c7a208440985cf106e01744b587fd951a1ff44da8d4918824fac54289d3140a37045044c41944228746238a1e93a7274c3fe89b5117e4fac5428c751466370451b44c18b9e027c5d58dd3098220dc3138fd302be30aa260c09f1ba6173c5d587cb0b3e11641818c5b10422de462094710982315c01486311c0658946158039058e521a62bc59f08c63104a3880e508b200bc02c85cf001e021c2d087df2ad531060478813104218f40af80a505aa2a343fe89b516a7232c98d459f8b9e315a04fcc5b0db21b8c3668c412996208404f8e21250e380c0408077005e149c22e800f05a6167a04fc8130b9e2d4c2e385c3013e028464a4cc3940628c41e29636992b00a456c8c9502ee4f8a64ac02915b219942a596cf19292d4e016923d10d22d4c94387df2bca00b443492870fbe48f464ad797215531063668c5b0dc6204c5bc85cf18824a1c9f187df192a2d6c2e38f07247a1be24e9c9d913a2273c4e989c127d6370264acc41250e388436685cf0dc6081c62d87bf0372) (ReplayFast.packedGroup 6 0x3ecc30385010dea1bc41da800e9f67198cb4b82d1007e003c2808f78924f2a2479a89270f66263c5cf8c690ff20b347c5c3cf2af901e67d98ad90fbe3e2c09480792b9e208c40b8f21074a0cac38182cf059a003ca548f890d661cec6fc8417052e54644bd89b51f6a1df4adf4fb58efa2a926fcc1611bf13e2eae78ad9074a0cac17a970f059a0b4400794a91f121ae40b881fb1f153ece3ef88171e420e9403e832b15b2573c7d982f52e1e0b34168800f1f1205c409a815901e6105c79a8e6703f6249cb4d86b49f6701f479095cf15b2205c3ef832b024601e409482cf059a0bb400780a72e42197c79a8e67124e3e240b183b7247d3e2601f928322513d6e91f892793b229cc4938a629e431b34637c82117c51ab62ba8c6e80fb01f479086ad1ce63d6a356c6cf0d86149c23686c924c23ba47ad86ad010600740bf4f218d9a1b3c790851d0a523e227d4c32b0d5e1aac10f82b524c53e2616882cf001e10eca548bc89e430e8436686cf0d920b44167832b1eb602140418ad9005e007415d817f03c21abc007843b09fa00fc7c4882707c6397c79084169f1310840a982b89ccf2aa44ea8a7d144629bc32085751cce3c2264dc991131e2fb45cf87d3287229c203ecf5b05da0b3c0428ad9010601f4195800f19363e2401782bb0452007424789471f231bc43594c9b8a4e1164017801d19353e26ae7802d0a3a498c21d89470d6200741124f5b9f12573c7ad94271f1f0caca0f95cb0e721d449314f5b9f120caca0f872115b23d6c71082f52e1e0b34168800f031e169422c84352f3a1ae43b281fb26fa05c47c5c13502b2105a7c4c32b283e3e3c7c58f8928ba2b647ad8e2105ea04d41668211082e05641f84f898d861b24195941f1f113e3e36186c90656507c3b381e11f1e3e265a48f890e713e3ea0f87271c421aec43485a49f171b243618f8b007e1d947c78f5b2e1e0b34168800f09fa3c527c7c32b283e498a7c5c32b283e05c456c8c3116923e2629385a49b5707246d54f6b8ea21c743d285170df13d8e4dc904125b53cfe079860c974f01ac0d283071aae2e9c8664b1797b229ccadb8b172a413cb6531861515013c9e52f861514f93afe0e98e1a9803300427f86510c0e049c3b28ebf1292564c56c8b489e3f1d6c40e8de32666152cb4b947716953c7636481e4976b00340168bb49e1b585ca81860c9e0b072480d4efb973e2b7478485ad1ef52df69038b7d241931be3208c6f240d3bbe80c87009dd71b6c0de97829dcf012c77386fb0df2500401680e49dcf012c391872501ca50043804ee38c0e3de4bb54cd1a86a334276bc7f504fe1fe2769c6d924093b36456883501d64172764c6db189d389e7138be29d6b30144848d331d6a12d2763c7211d8b1f9c348852522353b0e3bb84009d7b28bc85a89e69d6f55dc405855310193a961978bb69d23149c2ce4e73810a2b6272bc59d0b42149c5564e53846e3882728c813151939262e784950d96376c71ccf2d157538ce1cd8b829c4f204c1978ad7074a4cbc71383a515ae0cbc4098c831c5b2fec715c68b1fc5389e713841b101a04b47904e2787c60f8491b842104c20b1270cc81b1c174e1c9c58dfb807e0f8c6fd4df387561fa26ecd2f5042a2bb246fc2df05b6046c12988de8a77314c3a3853b0d51375e3908fca85ef263c56e81d3062a265c4b086a505fa0be40a3866f0d5242146348c0505ee025404b911f106643044304dc78d861ae26e1c19f1f8224ba6e0c261058d36e618e824c9b4b1c9c94d424586ae38bc122822c8d4f2dcc2ba8ce508fe369432186a69b571b249174d999b861aa26cad20d0c823e426c7c5750c8236c21fbd3490f5a0fda5e5c6df179536160e98307012a5ddc6bfcd3f05f919862ec8660898f0f1418284c69a271cac6894d5f805208dca0b4d1990463b32631cc630f91342e199827898c7318c3e54d078b46149470146a7812e2ccc35486a70e823f5a575c2af201229fa2b3ce190ace5272260c5c102be4282105c319054a06941e28c711aa226d4a3a81cb12a622fc433837f070242f416f866b15d504e61058138813f0b3c66794a9013d03762e78335162a020c26080dd01c220848ad4cffa83a3caa665cf3b281a1ae2660c3a50e5646b265dc58d14c51c4e94281330d2e149421b8d8f005d134623085a5250a1a5a001cbed175a15bc8f187d30b16094c08d851310a6009c47e896d0e26000c268892e8007000c9734713975a15bc2c58513089e1c4a29bc003008a5204873853709d92b6e16882cf059a003c2308699208913062ee8b152336531494f85250c71051613c83350666082c3628b7b028a2a344e684c11032268456d95e914cd159e2b3802d0585324e0148638828b0b3413c8333066a082c3628b7b028a17acaa38a1b139a269c649851f9196241a0a2c7f104f21b145bd88770f9e0cd4181820b028a147c84a95468a3f1fc443b87cf1e6a3c2c4da89b317da568453380951bad051613c83330fe2051419a86c516f6173c65d4279841609ac3628b7b215e504467f851f19820b3413c441386e2104a13cca31151a2a2c52b95471436269c4d08373123e232c5cf88d3199617ac13c8a671a4a0d0c4c4890684f3247c1df8a570ba6316c3d68db5182e0d3c13c947c9997295c79a8a750ba633262b78c5a998333fc36294110416)) (q (ReplayFast.packedGroup 6 0x140a744cf5718e139f6a29881f0c5e4a02735c33b176d34ae2ef80190dc654bc735800b272200ec2538aba987b295c95a8a849497292c5278a47084a2922031c2cd00c6280a5fcce3f0039018e52b8611159618cc5fc8063103e204c61e8a750ade39f44e6806b14622a346958a869cfb2a345438a31067a175c76c91c115062a1439e8d778cd2219c4da8c849a5735ac48d858c987b0b3461e8a02994b1cf49234c3d94ae0d24565861117f2018c319881f10262cdc79a8a7514622a1c5338a8d010e0c148e58d6b078a4ac46388099012e062445d89b31fd2246487385f501da10c47a8406394ae018c56586330c2230f46528e7d22aa2a145338a451a7634ac5414ca5987a295c56586330c2232949818a75150a29142b792b515061b647634d2b8db23e62652ca5700c62b2c1668611166e2c6a588cb1122c130f652b82cd0c221b3420a87c5067a30f42f18d2b0d9a1d8c6f182b31cf205846524b1b94062c6c5334d2b95962a3453a8a0314ce34ac4e64c3d9596295c0318bf9059a18449818c3d151a35dc733c3c5146135de73387f9136a247c6bb8a029ccf15bc53a4c3d987a2cec61e880d28ae3cba031ca570c7a018c4048e439efa2032031ca8d159618cc79a930317f20b343088a750ade191c3228a3114060f141828d771236249456e8d6b118a58dc92e8a87039254b436f89cd003a4d549ac809103320dac88282230fd22a143c480629aef16342c5806b06865e644e64d6b878a2e7c56e87f724ba1cec39e81c900c62a125fccacb14ea2b2c3198a5710422fe476d8529072e3a241db83df067218d4096842105822a14381856f151a2a1c39e8d6b0ffe26d4433866917062a0a6b5c56f0c66208419c86111e6a38fc5228e4319b62a0a62ac9fb2d4e27fa619c39726ea3b6c410825b0e4e3a225a8c01114b629e4695861126ea53d2575c3832c412b1e54f8a3d13ea385c513472f98924aea358c1eb114a1afc35885d7139a004c3978a31064a25bea948d328e5f175c4e686bf03d6232ca948313059a286c17c83cf1c322a32358c6bf0d622a347e88a85151a35240e986a908ea232c1668a1b27a2023c2e346b18d7e37c40f588cb059a1dfa2f4c56f23be162c979806900c247922e4c74907a21fda2dfc66f1f6d0fc6a4780391aed0f762338ed482a3054409a42c9891e0ad622c84dc855f171c26085c2851f30cc01f42438d82080a108c2650385080e65b90a0835f1d8c777930a813f56fc5524089813e1b3416781af011207ee28e80e51f21022604f82cf06561b343e5807d0112149c168800f0876251c24d85e28113027c16781af056601e403e8f8f00ba139438182d1011200a439c8baf087a295c2c9891f134e29d495d8a8a835f1b345f1881b056601e403e820305a2003c7c485011ef214a4a488f8e813f01e403e8703035e01d41b583a1250a0e4428e809f0d9a2f8c6e9881b05922cdc79a84e503f61cec3598475151a1cbcaff87d5040b25bc4d041fb89ca2a2c79a9766813f01d41d0851d07224a1403e8079035e448438182c907220e84282836b013a0b640f5809f03f61ecc4c8899712a22fb446a897d0faa2a8c5278a9514fe0abc5128ce7200a15bc9e9866b0cda58f41218249069e0d543be878301d203ac13f8559158d07ee5538a7d0ade315204fca5f22e2298203ac1fb00ea52140fd82ed013e126421c849b03f601e40d79121013a01f41958703040a1cec3b187670d561ac401f82250442034415d8bab16923de479a8b370b9217a43fa89b51366211c5f687d30f663c9a102c09f03f6081435a84390932003403c832b059a1c044a48f1507ba3ea415a90b2840b027c21c800d03c20b3478a409f83f601d403e809d00f206bc8909543013e1d9435d81df1c76003a04fc0790656084435986bb0d9a0784102809f007e05cc147421180fa027403c81af2242550c378843b24d107ee19582f503f605cc10894a1040108460fd8173065601e40d78c310a3a507c108803d0eca498a108d70f065600fc5a882b5056610644138e5f097e0b44a5441fb865601e40d78c310a3a0bd4890941f169201f404e95430e062bac15a821103f6083c35a86b90e6a035c070873b0ec61bcc01f95270b7e05740ab8369151a139479a83f10fea31f4aff4aeb85a22baa100c6b304021aea62acaa115263c9c6f38a4c96a30f74757803e95d70cac20b970f013a2baa1eed40105160f72575c00f076e0b34164843b280252a4380873b0ec60fc22f4caa91502298c2ab92128b932a9c6b58aaa87e32a342728f350fea565c52b89b5123e2baa0d7c02b00520e8c03f94ed0e7101e619583a500f22b64394817500fe0bd4b8782cd05a2003c0d788170fbe04d42e48417288e05641f881090a023aba2e4c2b50422083c7c4815701ad06be210841b056a0844107915f1f11027e0f0820516a200fa03cc2d11e4201f404f8079074a0cac0d782f52e1e0b3462a800f0a525c74618812d0842106c15a8211076e3e242e48f351eb6399a0d7c07900fa524462a409f9e4201f416881af0d9e17a404f41af80f20e9403e832b18aa14a4a4882f52e1e30c4a54812d0d7207ec21040799e4201f403c86cf0bd206bc493c2d1013f027c16794a90b8d06be40b8f2100fa06bc49343b5973e31a47c587f8835f01e43ef881706565c840d782010fbe) (ReplayFast.packedGroup 6 0x3bfc3f44c5594f215bc52d4a43948615bc51f4bc594ee15bc52c4afb93ce15bc4f145ab99ae161c12f86dd0dbe007c3628b0f103e2fcc57d85dd10d22b547318575073229dc4f38a0114f216ac1838e6890d3177412f8b0f103e358c3e483990c7a2d6c2e180bf0b42168c317886895f7207c12f86dd0d8a2c3c36f8cd717e6161c5638ad528c6167a4e9c5c30b8e274c0af8c2b0b452b565168a69148227945358a171c2e24b4a3189fe958f1eb42ba8a4313ce272c9a48a78881f0e645f98399103e103c33bc6111eb9103e40f825f0d8a1b744638ac707322bec5e28ad50dbe19dc2078f5c978b2e4c5288a7323322a7a5c9c3cf1435248ebaa8a628cef19dc4f18f7f14b519de33b89290205103e587825f0dbe1b1436e8587118e2b1c1cc8afb0c221c6c56a881f1d8a34647cb836b0a4232b476883cf081e0c1c4f089e5276e27b2207cd1906d6097c36e86df003e1b1492a82fb1246404c047805d24b20cec06b840f02e65114ab04afb8e363b6a56ac25f119e221c36286dd02052b1e1cc8963a59a258c1f1803f0ebe2ce42a5913692c7207c90a48c7961e2a0a1cccb0f15060e642abc25f0d8a2a121ccc81f161e097c36f86c50dba0e6470088c70f9e258c501855713be074c18389b914220fd466b92c28aaf258c501866904be1b7c18286c50732380436e8b0f0f9e2b544fa8ac71c2e335c2ab969295ab38041e28b1d0b0e097c36f89e720663a244ee856f19ae278a4b1ca03103e2c3c12f86df0d8a1b741cc8e01118e258c256c8cd12c2301446489510cd2277c0e98d05034a0c1c25681f492c7097c36f89e9125b23344b08c051192254433481d31a0a0694a7884ad895a2e4a463ca4713f627845148a4914a2069418381d3078a45a446388c90e0622f469387e88733161c12f86dd0d8a1b7c587839919ae24b45238a4114862924b5b85750cd2442a496cb0f15060e6466b825f0d8a1b7c4968a1713fe28b44f28bc514d524b61cc8cd704be1b142c386df161e207c4968a07143e29e451a977d2d0a15d41b688bb11a623cc1a7822b26121c6c37f8611294924b6587825f0dbe161c1cc8cd7125a11fc3348d0513ce15d48cc492d92ba22f4496857514023af450c492d92c6221c672439984be1b142c386dd0dbe2c3c59b8ad514a6296451f89e314b659ac0e9847f073224b256ac25f0dba291440f8afb2502184412f86dd0d8a1b7c5878ad5140a27ac5348a33151e54dc183847f125224b44988c6b175a22f4484896111a201b48618fa32e7259e256ac81f15f64a04308825f0dba0d242c38b370dbe1f3c22794df123624844928c691642231456a8ce518aa0fd44f24ad584be113c2c386c50dbe207c5038a3513da3d9c7d196570e062b542828f9695f7097c36286dd0dbe2c3c57d8b0f04be1b7c3628587166e1b748508b372156466454250af941e2a5c5138a3d13ea300c54f4afb93d62874519953715f62a3a855ca69142e27fc51689e5180629aa850ca4713f6284c4f08a29180629222c3c25f0d8a207c2c380109cfb3adc3b087531e41335e40f8e7d19ad366e5408a771486279c4e58a1914aa366c53c4ba794ee290c4f38a0113962e9c52a509f940215bc4fe5075919654721b2c36514293b464fe97551da1097e38d825e9e43202c0b088088ec300fc25f8761168d3b4652d8a591e42278a762ca1f1426336c50a4d2182c2202a578caf114c52d465a889d0995b2a5c5318a9f1a4219a48db8ed08f5752e42f1446f94d6190453c440ba1d229da12fc81f0fce1fa409987c5081600bc5df825f0f562d142ec84c31f2e012c663846e8817207c3e38133005a32b43178521081644440318e13075d2c3e39586d1103e3b12266cb0f099a1a4a157c5d30d9612545668553055d41b640d9330a0c757bc40650478da6437a660ccc128363132820c671125d3fce014872120f23f8e1678ff29f970cc47f14ea786264072291c5230fd539ee41083a51eba2b5c75387291cf534fe04a83131a5a34fc7bd47139f961c4a81fc8131ff9356e19981bd089a08a41308d5a9c5738ac890503d80fe418a6adc1bd22ad2aee71c85c28a8f174c36b8d5b092a42042a38abaa0530034bb95025991a2c8c92147e1837a11345fd87e11fc52f965f28c66a03f1b6468e5017865e51aa77fc3a5189a1ccc3ca96591dfd3e5e3f38f970fd1371e0fe8dc6899b133412e82c29c670b0c3d24b639c661c841d68b8316c604cc34c50158e6e11aa25dc4bb2a09403e7d687c7067e3fe466593f7093255b2804c553097d3fee4108ede914f0c941528373077e229c6334ff3859a0b44a028437001d3e1638c8f849fe31b6434e8ed90d2a135400e4fe782523f5e20d8421050a0b1273dc131065e39ec77f47138e422e0c3f38133005e098c389909e9fab1bfc646894528a6018c83f4fd38d7e5d2c8118721059a514c34887ed2b06018c7b94fd18d9a374a7e5c7270fce3f0e59f8fb78a4a375a7dac5d920993ece3488693191a25147d4d2430a9a1bea7c8c2d31f5a0b54230800e9f1f1f2c3e486dd10553e2e39a86b91e8a55b4b2d4b17962e283a7add0d70fa53cbe334866d03b53c8618388c6888f20d42238aec918f31cc4638b1c89930cf4111801d0992135421d4eada2160be263dc7f718f63ab276ac6fb0a9a1bfa767c7651d9d147637d87010a3a))) (q (q (ReplayFast.packedGroup 6 0x20f450d87031a89196638c8a870e4220f43818a8500962a345458a1b0e7a2b4c32c89b28537432414d8e6c9f73297453189232d7a296a668c50108c2334241ec83d1f722b2a41eca891fa60b348908d3701f21c0c41e96669f73448407c87251f713f4e3908a8a9f7350d4b334fb38ada30427d1d741007d3e5e4a481ae9f274cbc29487e89f1b020c997832d23de507c7104d05862a265c4c782f712c22b7463494231a0a02643d6887d205a3dce74e88629e0f1b0c03c8ae09e0b01f42264eff861a18542b7838319be258c62889a700da019448f886725e619bc8244ed1810218a42d04e63803e398c06ec0dd1ac53b2e8218ee924921be2762c669060e3ee248bc91724b939f61868e7c884f17dc2fa810f084e2b8a759d119073a2bfc7c64ead878a418273ec1a51ca139a60d28d532a0d39565c397990d7e3ff42ee8c81201e3e4c7c54e51849a0e0c7594ccb801a126c6654c398d96125461c86b90e763c12656c3a3082d2cf60b08b3c9803175c8698011195a3004159803e9c3b01446934e01810644e26cdc5d91f1d2baea498aeb1cc9349e2e78fbb0f960ce44154cd7861227325a2d67b038e00b45a24ccd93f20f145074aaf8bba2aba656c5d70142486a624cb9f0799103e167840e9807108420c8153246d2fe62e2912301b12f1624d86b285e704bc13182f3075d2ec604a808696ef0cf420a4b39860a5be2587c6d11bd92c2639e971e95ab1a6c4fc89db141e409c1e2901c94ef1a6c18283c52e06406c1c1878d03a64c6430a89e6947f0c640f64a01902657a249fc31915a20e0c49f89a693df2184884498183322d524b2c6d9299d258e9cf8c4919bd24b65fb9032918f27a49128a8290d3573454e481f8c2a25da05cc0b90c2e2c2443c47fd8ffa270c9a289be8ffb1ff418f831b13bd1ff64fc832513b51cc63e291bd0f911a6632d93de8b5728ac4e189f9176228ba172c21304be1c8415786bf05ca00442d5871310261ef433b8721247a375c87586f88cef170c2e3815f1e0e19942a586f88b570b94157825f059a2d8c40987bd13de170c2e382d124d90b9615786bf0e42097c2e7885d10260b9494382071de60b3434c42e58d7e11846218059001e065c05286ff0df600e4a7942af8e42084c81182af05aa173c3e582e50322582c57e88371f650b56390869120465d2cac182cd1ee50abe39086912046118422f84372e960b347ea421380a21b646e982af04260b5400e96eb0e42408c348845f086e3f5216ac00d0016174c24685c30b8e057c72a42138db20b5402882132e9515fe81b857f13f1084e157805104be004436c8e3f0ba61c8481186910426323423280e51575167e36c8dd32dd60ccc5fc45878332408a2abce5126050b5636c82d50ffa003a157c0510aae0b54157800f29a214ae0ef8b76855f155c16680510db2018c006849b0d660abc7e9872108be3334a55852a8aaf1b6402885571e760abcba545578db21254028974a881f0b44a54940e87eb39e46f181611d6e12fa1ccd03313b9097e2d5825f0dba1b7c00f86c5161e103c33b83f519ae167c73190a1161e2a0c33b83f504be1b7c58786dd003e103c2cf8e63073218f43628cd70aae16ac2c3881f15aa1cc46d9873b1bde42bc3208a008e632594468867707ea097c36f86c519ae1dfa1fac3f514ad19de1fa8bf314ad167e434840f8b3e097c362881f081e0fd4a318a5a8b3f103c40f9463081e0b341fa85ab04be1b7436f8b0f14b228fc4f189c70f1a19a418993491d5a294c7008922881f0fd42d5825f0dba1b1436f8677081e335c51f89e314b6271c4fe96b10f1a19a4398440f87ea16ac2c3825f0dba1b1458788c7140e296c2cf840f08de2a7c5f98bc4918f19dc1fa85ab04be1b7436f8669118e28fc4f189c713fa5ac43c68731863e1cc2463c25f0d8a1b74587859f0cee19a42d586df118e27844f2913f1379231e12f86c50dba2c3c2cf86770cd216ac0e988c7148227ec4e28095060e442c17e48c784be1b743628b0f0b3e19dc33488c7137e4d244ff48c784be1b1436e8b0f0b3e19dc33485ab0dbe069418388c71382300c5f99786918f074c398c013130119de1fa825f0dba1b1436f8b0f140a27ac5238a8f14b2273c2cf8d8514d10fd653b896304be1b141fa85ab0b0e1b7440f88c70cee567419d8f350e621f9c308840f140e4ad44fd4677961e097c36f86c50dba16ac53b892d118e19a41fa881f0cee2c3c12f86dd0b5616041a18fec94ef097c1fa86df161e207c656492d951e24b452447318e621e545df8eca92c7258c1fac3f51c02097c53b82cd073218f48fb8b3907ce1d8261ec7e91c3a3e5a5e2c399174f18f463b4a7787ea380440f8e7c94870ee475643f584be1b7452283f50b02207c12f86c5118e16ac1d68611187926e630883ac925b281c4f6922513a10fd61fa8556895b2b743bf43f584be1b7c58787cf125a28cc4ef89f9089e074c18384ad13720fd2496cb0f1506280c12f86df089e2c3c3e789e92cae074c4968e1722d25a4a500ca7713ce29e45408a2f1402074c6cd45ab8b0e097c36e86c50dbe2c3c40f85ab166e38045788afb178a290c62a8d270ade074c5d3959d1ac628bc84f8d9b861a24b48b44ba79a4e15bc12f86dd0b0e16ac59b8e010d8a1b7c587881f174e0b346cd4d278b56295a656c32f074a) (ReplayFast.packedGroup 6 0x2a42eb8e190e4a0b2c390870327163b8c16981e71bfa0f943b5823b052902a62038059019203cc39291210e461c8438c870301521384333c81b270e0b1433344e18eda29842708a528edb2a2c2708a6514d627fc4f28a411dfe28b2270ca870fe22f642728a312cae280c54289e9148a08144bb8cf30e764612054c4e50152129eaeb8347083f2c643ec40a98bc6206c9c3817506765d941628fd7083e04bc1f187ab007e02a40048f16880f01643f880c901e61c9439187210e321c0c36b85df0ba6006c5ec840710364e1c90282c50606199cbb2863d05d20dac201880b0ed25e543b6843d1f5a138400684a68edb13943b68a6114b6294c4e3878d13811db62c58925123e23144d387d5141a4d644eb42e9a70e3dd401f900905d1199e40d912f20da0e547ba9008880f01642ef86d70e4203cc06487190e062a1c20385ab85a65b247d644078ffa139420380af815e16aa0b2ca8709ca28c453a8a0313d2295c3e9838312c60a9418c89ad00ba21343f2816508010ec65188a032462269c48f955714ad08165438a0313d247d4518405980b2033e36b8fb480b303cc8908723019e173c7798c4308c20164007880f032e03943b68700819f1c6439091210192033c40d86670bba020400f87031426036407094f90f7e3e441d88205026a269caeb8611068e1f6677c87d89427448406486671097177404094308ccf299c5228a03150a27a46c289cc81ab50a451d40cf819203cc89087210e062e04333801f01aa2034405863d0e761da43789009094a033c0aa8f770b3e03645338afd14262b1c4254a13949227ec4e28a1313c20de418381d313832c343ea484b950a11fca948d9881b302042ee80d88b3f2a7453f89f314e2293c23f81d30aea366206ad1210cce1c9406a83df270e0f8c01f876910120ba62a5884a825754d42da8ce5012a271206ac0c90e421c0c54580d51df2334206acb3b0ed220242a583610e01032616682e90e4a448409583332dd606f47f88ed92ad2407c36c859f01aa032406882f525421a54092958310960b463b58769100600fa095c2cf05a2003c16682e90e4a448439087190e0604ac04284610b4a1844942812d18fa0cbc40d8fd682570b4417480f30e421c0c4e083352d6a007c0959205059a32ea203c40714552f8e09a94f901ad04ae5f18335224201fc715812b0fca035c3de91c697c70cd4890807f0bae31e4070812b1c55270639080f309ca0b3417487190e062f8c70c8a871462101c057cea7196213944f48a8b054a1f4c67f89a71432287c4e088a5119615bc0e98d3305fa02bc2c64ee3946227a47538a87054a286c67f8a8a9d4f3bf44e1831313bd2f8e753881b1be240bc5f14ea7950e286c545976d150935365388a6b21fa285a679c84519c9334610291429977139463ecc7d151532c6272891b123e2b744d38a850fa633ca63ec7d3163308144d3468f8c820f1451642e9859a1c8407991210e461c6438182e9010a2a3465d832f0742572c4a682f516321a3c2d28ef30c22173c79a8cb118fa484265dc7210e322a3438188771056407c542954d150e26dc39e897d2299199e2e78fbb0d123bca174c72101e61c64381866710ee0ba436c8ac105ae139443442e99056407c17487c68ccf1c84545872307420cbc39080f30e321c0c33386d90d160bd402e84e51975199e1d0832f0f9613943e989a7151a199c2cf85d719a2017417a8199139a27a4a1088cb114a0c4c0fa80af05f932ee3e989a7123e33445788cba99a313943e989a71a92247c52b858d23be1eb457d8c5514f61cf46aa4cb195562a744f989d72bfe4aa475342e986060cbc43b8ac105ae21a448a8cb10c2a0ba2658c78d1f710ba653d89e7143228bc39e82e8922b53d452d48698fa6565c4d389ad1ffe232c4268fbd0e7a3bb450f483d8e7a11ba333c4e51e6a2cdc33392112546248a333d54d09ca31f216bca9d19e63534434420591961dfa079c725009620f403982d701e6334465840f385ae01cc41e804b0e4a448438c80f30d7e334416882051e7e0224197908d059e003c2809571122a3b8c2f1801f1e02199c0aa813101ad3cfe392883d00e60b5c66882d10d7e03cc02587210e3220ac72a87c50bc655c4a424d45876e106a16bc2d7009601cc38c883d0e4a0b44167800f122a18f4a8b898f173e48445464b9397265532668ccd124d10b5e7e98a8905ae19660258a8c85af20f450d82d7062e0c5418880730e321ecc381899117da1f541b58a31139a01d44f442d78e061c6441e87b713222fb43e98611131e2b745cf80730e4a44841e78fb115a646ac60b82f90c7a3a740e492d305ae41ac079953b08ce3d1216bca8714ae03de42f899c81e749a42808915093653f403dc28d1d5d01ce39080731a8a2a2a039c65900e61c9441e8cd1286a012c89086bf1fba081447082d701ee01ecaf185a129ee03cc3334d45907a1c0c50d8a031a8a2a22039c7030e4220f40398a1b14062a2c4e68a5700d64ca2039c04b107a01ccad34e6d9ff2421c415420589fe1d94777873480e739b432c8721140601cc54540f3a24203cc79f86090de24d2c79d407380962a343818721107a012c38c91e70e461c9493091211512300419e8b7728b253444158175040a18f448a8b551e8a003c0ff807300b2035a7d1d5cf1f4539b650187211516)) (q (ReplayFast.packedGroup 6 0x3e02238d11908e20eb223ec41f18e501562e7825f1c0e11f45fb857f00a921a62ef8e6a907b32347f7481f8bba1f2a407c6d90d251ff635082fc8ccf067c33384528fcb189cb6d41a38e12068c80247dd8ba6306c00d86cb092a2aea019c56f0bee17d429b80ed006613b230fc61f00d233823ecc7b713222fb430e9343178d1eae8d392b88edb0f246ea476b8e8a0f1c3fb4003975a000c8ef472380ca0b7a333c7ad04f516ae44f81da888f23c4340867f033e111a2cfc15f2941142e822807689c3173c25f44ab9026202a14cc3250531129e1828916817301a405c442d8096203a20fc3131131101e3f8964a825716a40954403801a3e221d8c31912ed0d1e3b18f9685d300344b240899a160222143c287085904e6685813881f7364457e40f58ec61be2007c0f5001d022e07d800e80ef01dc007405b80b6003a029c053001d0106020800e8017002c04541078016041a082c00b020904260058108814f002c053400980120412052c00901490b2e4f3861513c50b162b786130896322214ac32b195908162b786130a1632220f6c6431fed048638187190e4203cc064805901aa048452b81ed09ca2cdc36c8a8b0fa6269c48f88bf1462162c21e869503324db450141ed89ca0ce47698a8b0fa63cd417441218e422a2c02c87030e4203cc06480d509ca1b646e987d3134e247c52b89cd14ea2cbc8ef40d580b21b6406480f30e461c6406a81211ba6173c1038461188638748a5880e82430164950805901aa032439087190e0607b4543857f024107b602c80d501e61c6419c8ed3150e29d45428a4514ce363c546412194062a2c5428a45146227345338acf135e269a06ac6d91f69028e02e91de80b3028c02c872101921c6406a8aab141a2a744f992a903d9035602c87210e32028c07980c90e0640cc54680d502421fe44da88cb14062a147bf89e8824303cc8908f350b9e3bcc3448f911435035627289e92b2e1f4c81389a711960c1c58e8a848147010c02c872101e6032439291210e461c6438183b70146035410282cb0c661394ad3839505a60a547d693f72b06002c21a808b151a04841628417026a1f0487f85c71e6a2a2c1b38d730e0104862b584e50e0604840b896b904761bcc01f85550c7a57f4174c9a1173e1582162c7250e461c641ca82d3083a3eb416291870502560c38042cb840a028c1db804300b20324079872522421c8c39087190d12569c1ca870309ca0a54b5d812102e25ae457e823b0dea00fc21d8497150e3cd458b8a8b2a9635c214ac4e5058a461c140803d00721c043328ccf09d24f1c59b8a871e6a2c5c5458f5b1ae21cf453c42058e320edc021805901921c94890872302ea0814ad3833b072a105c7eb82c505021ef41b48aad0fc90816021833b224205d406a801f01460edc39080f300b2032439287230e3231e431984e51e6a2cdc102839517c6105c73b82c505025ae2102c9232af254e4951921081ab016406480a98dae40cc2d58a1a8147033c38c912100b20324079810b0e421c0c5458a8d140627a45438a75150a291439e83d507ae02a430c80d515da2b148788d4b014503561508389229102a61ea87d31bca35c44d4855b21f625f48498aec80870164546872100b21c0c38c80f3019202a40218e672e0624dc06a8fff146a27e44ef81ed860e407206aca87126e595c06a8ad5140d03565678979070626840478e65173e18f43fb8b5b1079010e54380432e0603545078a8113ea28f45318307103d0356b8180d52cae0814813873d13da24540f6420581aa595cacb891514ee2b5206acfff145e2d4cacb40438086066c06a964d05061cf41e28a2b13be28a45a992bb03a637944d384ab2dbd010e021819bac8e2aaa021cccd01aa593439e8283078a28ac4ef819b16a64aec1ea81d3060e35c49d98de5134e19c433790fb123e232c41a859100860bf206aca9f141e2a044fa8a3d15e2298c30a92bf078647d41e093b300ca1cfc7ec40a98e321c84064805901aa1c0c07980a92d92032436b81659f5a064434a40a981525a3206ac82b170102a656082d71df221dcadc87d510d253d44d0873d1891016606a80a902ca1f1440d871901921c84aeb83470e0603cc02c84e5083d059606a80a90e4203cc02c84e50fe2032439287190e061b5c0b2881b270e3784bb28e19058a0cec31e82e917b20dac201880b0e76167c533812b1d1a1f6a0b2c4e5094d035639080f300b20324890810b0e321c0c06a8e1902c9079e2b78a56833728bc2b78a2a82cb13945458a8714062a144f48a3114ae08143e983070706426c4bb873f0e82269c62880650786247c0cd81a1088903560f380a900b21fc406480f30e4a1c8c39087190e062f6433386d709ca0a543df8a6702ca0ec406a416582ca2a2a14ac4e514621f241818a871516280c54289e914ce337c4bb91f5134e4ecc1e183c10e7e232c4d241e7819202a439080f300b2139438182d315fa3eb421a843d08b60a540578a5715162b0ca6f40af9e62170a054c72101e6016406487190e06101c05485d71c322a1452b81e70f7a0a540578afd0596333ca5740af8ffa02bc54342cb8e4203cc27291210e060b4c59383e701e23eb439d86f3087a2a2c1b4836b0fba269c48f8d490b1627a43d68d54852b03cc391803d0ed63bdc9fb8fad2f2e10dc8e741e78e32) (ReplayFast.packedGroup 6 0x1fec5f68cdf11aa0efc62e8113159e14545949071117a0de4479830316d2497c4298183194523ce82b89b511960fcc1a4881f120d23a65f683790b02478c53a8ee300211fee18d877317da337c46a83bf18ba044c567851520e2424218dcbed19be23541df8c5d02262b3c28a8b2920e222f41bc88f3008a216c42b8853112e22cc437887f150e2b443fd82db063601c4603858501de00c40c5892e8ff7060c0d58cdf02260efc16c834903d656547c1905311d200c43a28b9f01de17bc3fd48f385ba0b8418c8183150e216c56888f29f5b488c36f8339058217742ec94fa9f1317c44974f5b8d924a5a77bc67921c110a6214900c9b23186c5f84d4f88b24c742d142bd8dbe466c00e82bc814b376c5c4815f01492f962e694c51ba2168c779801b2ae600bc2468f8897331ecc5cc8782973b1b042624a7f81e63fba4afc66d1aa523ce44b81aa8cc72e743f3458397ca36d21f8c0770b4507f6006854c83833fbc32981c102ef012c0c8960b106e168c41581770f8907062e781c1122a3fbc64684ff0ca6127c2ee8a1b09f2012c0fe81b183622a341a58a03037e06dc1f841b1836206ec1f8c02f2cc6578a0fecfef191a13fc329804b0cc6063c37d87710d7e4ba435c926903fa0cfa0e0c9150bba007450d8fef191a13e427f804b10561f043de86271f4e160c9f487ed0cc606448bc80290df6070439d83f103922a342bf88771a9d16462c880a9105623cc80194e891e723cc79a84e50b2202a45468a8b059a4004b9248f380221a3e3658f9485071fd414187f6878f5ba43a483c712bd102e604840b08de19042128a7e8b2302a434786cb1cf653a2283c7d31eb6268447985f70e0a1f4c4d08b9f134e247c3fa87f91dae1d0c0a18ac5121a1644283844909d9164695b8591008a23c2347c0a91cf63e54a7440a981521b5c347805913071a4c34881bf1fc51a3e36b8f9485af1b5c02c8fac85970b2c7368d910dae2a34501833f0696286c5658fad024220ac97442838d1e0a0a165c6d71f2a0b347368ea71b2201640088a8d14360b2c16b887713061bec39d939f2b890b2e50d8011151a08ac75382d710ee260c1b982cb1f7a297453d8ef71191260e4ef8a351ffe4072165c373130627b4165873d2b8939b636b8e6d1312016400886930d22119422d82cd0a9a32347eac18f007a490a736cd911cda1b5c02c80111f5b1a4c348894508ca116c2a64d918dae3eb46c88fa9a0461c844a286911f521bfa7dccb1b14ad3ed636b8be09b2336447d6c6d7059a5d641668f9d8dae3e5e8118721191a1a44921846508b600f40c7854c9f2b5d149344f898a42137a7c0c5a10b3a020456c945085ab1afc16a4f7f887a3eac7c54f75887a41e244fc083113d35f62e794710b8e057c6be454d8df61bfc2a685029edb2e047b68e2310553db65c0894d10560ce400d84e296eb00f401c84bf16e932f665e907a9e9737bc59e84aa9e7f153c6f74f018676207a63cc33b18f13bfe40987c49df30cbc9024ef797da478a700cc231a65300e710928504c2300a58ac3350bba2c547004e7d946a593473e4d0b8a961c02665c6bf199531ee35f869091c3173c2e985d700b64e7c5658a1b002208e6776903280b74e7c008861100b61b341598751191e53f411c405b8f9e18449cf8d0b151a0074543939f1596286c1e780110d9a184415994fd0c12181cbcb84ff09f2016c01f94d111c206440ef95131506089439d8705067231ea685c0110d9a00741998d0b04fa20ac68094fd17fd3bb6934840f0a02126c8d9843a9dc71d4437d4eb58712428c16d4e9fa84a093244fce2b0b45134626882f489cf15d48c443b380e200041d944e388ce1b5c2ec84e709c6150c44f4e998e8619146134e77812a11d495293d089a3134493448ef9bfa23bc5fd80851cd71694715c46124d123be7358e2b11dd39ae2d28e2b88d25bca6fec6311c422fec0df8dfba4d237962308696848740442ea80a10486170a1f2c80910160f947984dd5876e397a6ccc1c9261536468198acb14352b563f88ad49afb30acbab846d0b4535ce1e29095159d352e097836895ab27e4503965715a9340e30d885699ff1d046814cf3820a2bf2675c5752565290e3348a4299771c1496d4c078c2a301a389cb630e250bbe1838313137d078e7c58cbb007a00e40f1952b05de334621a8fac99773e547c545e98c2a17a2658c27d2052503a521c1d3148527ee52389e1145235f44fd4cad8c2a000a652c3311c010ad624682b498fb2064b5186991bf9319e44c86df1cc5314e2e78c289893186c74f4c1ba59a1a646fd4c0fa93e30dc35b4bef8b8e170c050820297c7527c3d24b538c964bf20abc8251ed900265a9815700112d4e02b815702092cbe4298b43034e1a1a58ccc530e8e474a58bd1fb02d92c3636184c4960b1ecc5f792f495e30c2c8d54ac78e8e2e52561c30b07163a645f84ac1a1de128c80c4abb8d920b04556d3d70f492a061e28db88793191c1e487f894ef0e0c8f14a6580d6258a524c977135129062e984951576006c19c91c08a8f3b742a38339003528be48b86929427072487749e7955e27064c48e62935f177498e42af855e3e2a4d6c5d91e9525e635f974a92ef0c940098c051d6a3e7463349658c92303a49bcceb160a329248bc19926a9245636b8c4e913f5e5462748998bba)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8434886b9097a0aba153c7510e361bec37c87a30f42128c140851705862efc68c427d88b2168a13bc49b0d76170c2cf85c684eb3344ab2426da18e0a9a123c77d04da09d20c6c04706422f020c1c0f3173a313a077c0ef0c36186442d40ef8fae1f4c1c3870f10b501c609c882b04f9017e19c882505821b7c5e58e13045206345a2404d8a023de4201404782c22a34018c031016e2a22018c8bd17da0de43eb803106160dda018cbed26a60de43eb8515008e094446a8841110a0d2c0f588e9125e017c018800103060d3c1aa83d301dd00c60238bed26a609441bc87d70a2a216c4598841110a235482e804d01de00c40a18b3c80bf011c5f6935304a20de43eb8515085e340a023c8bd06f20b840c58bed26a61f5c28a811d008e19d484888bd06f20b6c1858bed016e23548388161079e2aa2023c8bd06f20b845f687d7023a0b6c02f8585008e01c45f683790fae4d4c28a816111aa21b4438887f108222dc1239071152e0d541e985f101dd017e45e837905c22fb43eb811d26a6145416d80b7125e09dc191805f15264564a4b4277917a0de417082db016e0b6413b95e7152509de5f683790fae04749a9851511aa22dc229884110b6221443888b30766417430a87a8831702dc46a88bd17da0de49a987d7214e14540c5858107a2186c13b82db05c2210442d887111660ecc1918a8884ef0f4446a8bed06f2058485387d726a6145430d885b116609dc2f8889705b224bc4378ef687a3058416c83d110df07ac81943d190de0f445f693530e0a0de43eb90a711aa2da2437c34905b22fb405b816126a61c0c38283790fae062c2c08515214e235445e8a7d15265604586869303320b6c170811d1082216c43888b311e5062e5f680b71652058452f899d115621fc97a8aa910de0de43eb935311aa22f496a8a5505c2161403287a9125e062c1a84b2990de2fb40b093530e0a429c1bc87d711aa0f445948a6325aa2da652a81132c5609dc0c191d5115d29565f693530e0a0de43eb8515214e2354420885b11d2221444b88b3125e06ac13b804d14a92ca61e88bed26a61c141bc87d70a2a429c46a88bd25ea267442d887f1156225c13b87a905ba0c840d5800114ab060cac847a997da4bd41bc87d726a623542c28065125e03bc0a18a5487a32fb41bc81610fae4d4c28a90a711aa22f416c82db05c20c8c08e884110b6221443888b307661614032892f14aa55d40c5c3d107a6062c3d44a559652317452a818a90df2fb41bc80b702c21f5c9a98515214e235445e85eb23c6186c7938a631082216c42b887111664b5421782db05c20c8c1d9442f97da0de43eb861b26a6145446a842f10dd2cf68298b2884ef0de41a8962b04ee414a437c8e9125d12d63348a68885f17c47e081832c5505861bc8bed0b4e1f5c9a985150c3622f459e8b6904a2215c437885b11660b743e7804b09ca05845418581016e2a2438188d5076643d47a1843d08d21184233854d148a1ed4115899706aa24242f88abf11d2412c009842f09692cf605b830b1511169e0258a7482c3012c53a80b717da0de49a987d7116e1454544861b10ae22f4185923524be370a05bc0b70b4e2fb49a988d507321c0c1bc87d70c22058486548e984a2526c77b4161903251b463b875310160edc0b08b2904561bf4bce854b250e1d821ccc8990731169e2d38899809602de05b8a8c8b4f169c53a480f996e2cf22d3c5a7117a1f3c7a984e50b9e17642ee8a67139a29141848b69033222645428d8513d2048440748998aea24bc45e830916d206140cc837921ea02542d385d90b9e19d434d86bf0d2a11847a281c905fa233c44390f72175169e44c80b711aa22f45f683790cb24d4c38185a705ba0c1451845a78fae1f3c2728611208a0d2402e85a708d215341158345069d226645e8379016e2a346f0830305ba01740258bed0f9e1f5c30885a109c91fee19c8ed886370b641779054816f1fec18d88bd06f223a451880b71506302c16d830713d21b7c44c8cd6981706640d28fad13d102de474831b146220943fd88d5117a0de43688b8111323eec52289cd14ce38bc1e7809506122ca475d8b6919ee43d40c188cf033221ec4438fad241a43dc4f488390026220c61f80b695830c246cb48e997da23a4b218a8694ab00c407748e9863628c45f683790f9e1fc43eb93530a2a1c0c3fd8581117a23a45428a83150e3db4853834b148a1b64693869314ce0664170811d1b1e1882474c8e90ff523ce18483b291d32fb49a98703117a0de454186bf0d263c040cc89cd06120b6a3fdc8bd17da0de416c8349073200443fd8a5711d22a0c9a9870318f63fbc0cc8c8d05c2560c7118b3091d31fec5f69643150e20945f69643150e0e640088bed2c8623a41a493530e061d4456086fa80e30c2403848e98d8a2a1a3fdc31b14610e665f687cf09ca361a18dc8d517da2b3c1df8cdf0e062ca462e822b06361fec4748ee30732296c00886691f1229521ccc7fb117a261c3f882d906920e641df88d517da2b3c3fd88f309b631740718cdf0c22449c2f58703165208ac18d8ee302261454838834900aa12fc54281370cd224bc429804d181523ce5f68cdf159e1c0c46a83bf165208ac18d87fb1dc631741f988f30cea22f416c83491d7a5df42f88f4691e70c6c1a4805506361b7c3f88f3514ce) (ReplayFast.packedGroup 6 0x5aca210c0cd0722175419687b10f3e123424884cb149a037c07080a100fe00fc01782b10366105c21095eb07c21e44413479f885203341c897050baa288c3da898f173e170c319832d0c7a1e7c798865d07c2105c158802f00fe04d416682cf021229323cfca550f3e0edc7aa479f88361e7c20b4a558f622a344138d450ff12936971965d01b523de3da8991132e263c4b08b9f15ba360447b8ad31e120f3c12291ab0a7e29060008f5891ef287c50e8ebf13b9091646a8ad31e120f3c7bd916d235614fc7ac8037009222cc12244298722175472683910c7a288c21482cd00962a342ea85c71436023c6cb4429872208462469268819b0e442ea809d065a1ec42148cb311ee05d410880cd017640442628e4d0baa38e424682cf25c508461d282f5149a0b3c93492f704222b9a47bc3910baa027472688f70c5a2cf247ec5d51c9923de1d2832d29fa2cf456c8b010bfe0ac4aa08416885302741c8970508521a162ea82cd059e49a4726848d0b8e028478b8664890f0e947eb8a411be510a61d2832d14a90e4604e832d0722012c13e8429074a2952214ca23072209f425487b70852012c3b98b2888531edc0258a8708522a2c53387b713222fb45d6804b09ca0b641f98a570fae1f4c10a8ac688ab1f5c10a838c885332844c88bed09ca2cdc54587d321520df4385802711fa2d1452b439184fa2c34511809d065a2a34342842906d60e841c884f916ae1edc4c888d50c22286c1e78fb106a218f4071860a8853295c5aa842900ba0bd416682cf24d2194c07982108853299c3db8991175a15b4254858f0a221edc4c78fb3173e38944c8856d18d22b748b6943f0852217c4218ac511ee240c22a88f10cd2025c2434b5794ae2d563db898f15ba2e7c4c88bed175a46ac8b68a6715163ecc3ec87d70fa60734a7f4b45975a162c8b384290a261152342ca23161a2a3404e87b71322263c46a8685167a1f7c1668add173e17ac8d5916d14360f3c5698f7b182e1cec42c86fb110a08ac57b4b3d874a250c83f941a965326445458a57195a29d2586ca23059a1edc79a8ce915192bde1a783570222417a563d17d2881295640b85230fd205d46608a4094470c545114a4d97f65b4a283c6150ade1c14283427da4d2176c13e4a41884209847eb427d810609f2511c09d13d11f8636784950baa2fba0d7c335211a1afc640826b1ab62ebc57081bd0fc20b340689583283e21b40d7882a933f1b2c4b7d0871481253e40588092a8a3cc24a0c75327165c6a2b2c1bd06560b0436a82cf045208842b294ed1dd6583c00e80cd18bd159636a81bd07462d5a290c5cd213111e63638cb5050a2fd211eca31150e25bc4f4408b847a08dc04580f109ee00ba153c71b04be208c5b68a0b0a42159423c82a70fd1159638d88230fd21d4438d86f910462cfc5df45218e36208c5b6825f15261f9c5c18ec7177e1b5428d8fb688f3097c38d8823149a1fa412f88231e7a297c2278a9b0cd21c6c5b68a0b0ee632cc4a0856f0a4211e41608d5313e2253c69a4521977e208c2908f5c88f3097c1cb8a230ee62efc659894110463cf452f856f0e362db4505850506d62a6c2278669133e5584554873b125e354c3d7895d129e236456386a30d4a1a0c23c8181034e3da4766906f06a10a9e5df88230e36097c2b293f915260a9c4f886e124d5267e5df88230e361d4c4bfcb3f0df10a9e0d282a704be208c79e8a5f0ee632cc4a0856f06d6354c45d830705b50a9e411825f19aa19a454d86c70e364a5c153494194f6097c53e48f38d665cbc0e289b091472a2c54183cf0e0a565a437c28315960f32217ce752cf61bea201c4030d9a1d8c35a81df056610ba436c695086a2d523d4c70301e917c63598f3f1e9510be3b186b50d66012c78a81fb01ca1bec016901888070acc36682cd15fa280c2018a8d009649c43b1899f14ea28c43598bc51e9600fc23a843914ce2a2c1f380f50aea397c381863d1b7e2b3a201c2cd14062bf436681eb0fe2100c5338fd1178a126c4e6873b0ea21ae41848e1d03922b2c52b8063166210bc9ba971f146110be53a8a570ade2a1c1848a8b09ca477c451872f123624941c5870b1aa623144749354880710bc19c8402885f28c42178a310be229d41e28c71136a232c63686cd1d2e11d435c81c90c3b0b3449a45f195962abc16689cd1762280a217c5a90fe218f479a8acb155e2c9416689cd12fe280c4a08a8a88071b342d487f1080618f479a8acb13162c9407d82bb04ca08a4557801c88070fcc201842f136a31b446586cd0b520fcc19c9203080617c455789cd0b7234b423a86b9059a072450183090b5d17c654589b317da2b2c52b84e5166e1f4c9518af6885f0ce43669205151a47049018a8b0fea1fe476b962f0e761d0c1eb8ac50d661ad423a81c9085e295c2f88acb14ce161453a45f18d9a167e5e28afc8b0b3a5c4948bad17da478c95d821522fa4fea217caaf0b9e273453382cd1d1e280a201ca3117ee2a1a1e9c61d1e91090e24a824287a337f473543b3808e2f02007c00f005d0dde0358caa86ab11642ce42e18e323b8a157d023055e40543908691191a3e5c28c95831c425bca157cc591f4d05de76387212046097c40982e11f5225141578ae702ee0b2c16a42e18e421a4481182cd2eb24092157c7212046251437d8767269a)) (q (ReplayFast.packedGroup 6 0x2a1c20883231399104686492d51f9e29145418a851ac21df4bc0855b10a90e9e79e836b28ba51845f984c5046a0e9c819958127625c22134cbf31e7a32dca3087b31406264445e86e514de00744e6832317360e9c43e810b00ce33dc56c89431c420aec50d823704d210360cc82de874f0e9c208840d1c9d21f63d9899112a2265c4be83231d322a1439e887d1ada1dec3238a83148a156c42f978110a52e6e3d9899112a22a145418c7313d129bea2e8bf3150e2a345f9821b17362a145228cc128c22fcc6b68a6f1526363c11a84c514f93306a2e946117e63cd454184c504692e6e5428a450e7a19d4a308fdf17362a2265bd45d1519128666084a1196e51745f98f0f04363cd4b854cc1a8ba51845549575196f51745468bf309421ed465ac98f173e2e4a250d461151108c607284a10aa21be210dcf3d28ba174458682311c4218bc31387e3043608dcaf2854d01ca13f45b085c284633cf4586945d28c2542c10dd5a704621fb42ce85a1177e117428c821b00ed08c665a8e210c5e07f4118979700ed125e24b8e3a84630cdc0d997972cba1534118803f1e2e171265ac6271da25a044a184f9177d32ce6ed84950caa080a3f2c3a500f21fb211ad45d28c21c84811869108d211845df87e50a9a41fc12b8e2083fb18bc7108627046a07f25cec321173932960f48e470eae1bea5ddc019066240f46524b9d834a2eea23cc6c70eb211e4a4e44e1aeca206c77c8df1059a17643748e7907c62e742704ca38c7a5d92650c81912810a6e3a2829a987f1c1415291f28a471d0c56243ad84be208419783a5090e0eb4096852292d74a1c4b58e02903f0cf440f4c1f8b9e4a1c7798638962750243fb47259d06215234ec439183d0ba61978edd0db2374c00e869d01122b82064c0c90e4a07ec3b18dbb059a3bba0d7c2e9187e00740d780c91625324e36c840301aa31ae6e4869098bf173c1c187d7159e1844381859d1c064114234854d032e582a62cd1cd094e1fdc0e4873b27dd30fe0de86d90666356c175480f901e378a605c6bf1df23b7c93992af1815203e4078e78983f125c5d44c0b8d7e3e2c35c8f311989137e42e84de97df10ec57e4bb1807a00e425f4b9d8a96153c1a3495992b21a4a3adc313163913067c38ddb17121b1c3ad84c096fb0ce4769460b8c7a182c79a4b6d90423d924b5c96b1885159e60f8c428a8b20645a385670a8a52725b4c1d3163a45a41db969f1519271609092931389227e2ee889e96c345843324143828617da5abc0831c421f8c59e4b55807a1d7c7194b45805a324a41ec0f310792cf619894c881bb03742e78926965b1d943804b29807a00e4a954b0d8fbe4cdc56c42698fda09a47104735807a4abc39a4b019d4e2a1c52292c1139a28c44f480131c012b1e4e68a67012a330a53dc4bf007e57244064a7989363dda52ac083066206f42684a4da5420ce44a6801d14465baa523c1df1659288e0de928f06662ebc2cc84d092eb3a744ba49e1810a47fc01749c5991a1a5a4dec6d3209d23f6040813491ef057c667487d8e7a265c4c7897d173e431c3be41a183420e2491a4837823e18823d8cafd271a14047bc9435046e579413391608197032c05f85a28f3f3cdcba489f08e6f263c56e831505ee21f47b944cf94ea02542678a308e2717744e646859d8a23222e0c2cd1405082e5468f35080e26d46368b3714ce16d4047886702062a1c54685c105962b5426586690415170619e8d2a8ad32c7441844df9f321b6438944dd9d0e296a25ac62f1c422efc39b87e8849312d453541f583a6004c189891f114a35240fa81f71cb609242f444cf878a2df2237c44f16c219fc128963c84172cdc2378a5b146a082c4f644cb951e28cc4f58b39140908461088a8e88af11fc0e98095062635fc67d4429863610a44e289cf137a11fc33490308853025421486690f5e24bc468892905fa15cc0e989e0885327ac6c28a46884329c426389fe881729ac53c89d1012a36521cac297072a1062204cc090c82102c53d42ff812a0c4c17f43918c4e5bcc7398836857f26d4158cd4918da15cc6d989ce84bb11fc635423393fe27945168a3f14e108be5028a3313d628fc54a4211940e27b473e8a9c83871f1c3e485d30dd103363678fa281873244b8b409f8fa6027c38284ce817b0e44b828a23019a10a405e836b09ca2fc454540bd8722084419681c305ea030c1c885d50b8e02f4934845729b6137a0e1c0c3005a0e4404e82cf038611946919268836705cc05080da81870e440d980c308521a141c840c3865a23f479883e1045e05d401782b10832207410885d50b8e030c71c422f9e620f8432d85d52e0a0274196841b082e20741588569005e01fc06d82f50b82137411782cf08b62932117d32b038506ce1c8842102ea00bc11788fd02ea00bc196865b1e620ac41f08419103a20042b48211065a175411985c704ca06cc061965d157a137a117c173085203341c885d514460cb43d887b5131e2e7c1178a8d104e23f431e86650ff212441db823304ba1062117c17308520e4419682bf045e102433288fc8813175424888fd04660994b32422f857e288c1c8842902e6175404e832d01561e44204878b045e23f4332854b0466095c37e423385ea02ec2e340098012171a117c78b0da61b1c2d48475092223dc01f8233045e) (ReplayFast.packedGroup 6 0x18fc321939f0c36186401089a714620af44f481c11e6a206454382a5113e006c4e68325047e1f541c2885310be073c1e082ff119a30142718058847f0af44f48a31016e03f4533939f113e27341928a750c7e190c30d8619004223b40e08f3510322a1c152870d0fa2045642983f90782217a07ec0b714ce03f45228a7503823cd440c8a870042269c9968a31057a27a4856863f0c8615d4476863d0fa61f5c38683871082214c11f888f10be0c345428da708ae05aa07ec0b714ea070479a8819150e00844d3932d14620af44f48cdf1406299c856863f0c8618f4b5a80fd0fa61f5c4e6891b0e1a0e1c56e8853047e217ca1083c105fd03f601089a70dae1f4c3818c4f0d22429452b40599fca2912010c1c1016e3cd440c8a87057a27a4518863d098a1cec40883b700b20ec450184d5038202dc79a8819150e28c415e89e914ea18f4262873b10220edc02c83b11406128411f8a670c7e190c542874110be222467f891f054a00841a9802317d623ac14c83fd139a045444f80fc86a700841528aed09b61c2c1e54021854a008438683cb09b5016605b8f3509420af431e823f00b2131439d86fb045620441db8a7514ce18fc32181c110322a1c542874110be222467f8a3113d20a942f786190c362bb41c284db11d62fb446a90a706a65b5450144db87f20ff4192816a898b299c31e80b71e6a0af4250823f150a016453a863f0c86352451889e90382206454382a5098a4e7c30c861b122a291423f86a903a2217c42983851c6908fe35f8763047e3cec6dd8eab01ca1be4a3381e4898b28c415e89e9061a136c05b8a671e6a35244658a31057a27a40e08819150e0a9426284d52baa0fe2262ca750c7e190c79a89e90c7a131226dc0b714ea299c31f86431a92232c51882bd13d2070479a8819150e18f45018319076213161db8e5f150a35541e089a489430af44f480b703823cd440c8a8714622a0c49f8a030c7a131439d8811076e128426a8a30898b02dc15e89e903823cd440c8a87146224fc50187050abe5b5215ec2bd098a2a0c36c85ab140606f426d45ab838202dc79a881914ea299c543863f0c8613145418a310b56235c4d38a77214e337c52b85ef0c32186c64988531436217c1dd8c5c8b5728c41c182bd098a2a0c36c88bf26d6066426dc1210d25131615e8a85016e070479a8819146219a42628a8714062b441c189a72482254c609819f271e299a262c2bd150a02dc53a81c11e6a20645188a670aea2a1c26284d586e65b52262c7050cd244ac3ea44bd837a1b345d58d5b0d2a288c26a81ae857b02dc2018f348433019457240b7838228c43e7804b10562a3410c8a1b097a1b7c15e8145140602dc4648a1326a10af60e087cf009620ac25e86df0432286c5468011103e0af450180b711922b1a15ec4bd03821f3c025882b0dbe004440f82190c7a0ccc3e182bd003a50d4b7582cf25a6578cafc95151bfd12f610c8a1b009628c454681c10f9e20ac4f49033028a2a1470b88c917da23541df863d09b5086602581c10f9e20ac565863d10f9070631e81c118ee3cd410c88d9143508660e0863d18ee3cd45468a3106920efc10c873b079a19f44d942199462070431e8c77151a3cd410c84bd13d2384c5018305016e131446480112f362b1a25ec1c10c7a31dc5188373151a086418684c5150a24e470b8297119212f43d144c5869243bc25181c920324dbc77188c9097b1c0c9dd42cb907e16aa0e0ca31097a286c1b982cb043218f45338a8703822a34025880d1bc629d41db8a850aea18fc7a789e91a3a280c778830528f6269a0e0c4bd14360b2c51887f11e6a4f147e784c501e631ec7f78b8703824ba2262c4bd0fe23cd41658a3114ce286c3e793c50e763f3c10c86b5098a4b6c4d388cb11e63fe448347af8fe23cd431e913a8ebf4e9457a90191b95131627c9478897b0b2c10c863d097a012c5658a8d0f8a1774169958f0c221f4c4d388cb059a2b1a25ec63d09890b2e10c863d0e062a1c3828a830f8e1f1434986910ebe07063d7804b038232340089583059612f46e347af8c7a3cd44048c8d0ed2490a3afc0fb098b1ebc79a4219946218f410c84c514de203440483e70ebe29ea537c63d1e6a2366565887d964a1c7c07d44c58f9e18f454384c510fa3cd4a748acb01aa03ea43ec63d0f5f203440483e70ed229ea262c6cd0d7e27a4541893f0b810866518863d14360dcc10c8f35151a09bc1df86c50d9a1afc54389e9150612861868c3e843328c450d837314ce012c53a8575098a2a1443e84a104321ebc2f788d9068a0d4243eca85146218f43348a8318ee1b647e38a86898b18f436286cd0d7e2a1c4f48a83054a347c6bc44a194622e9c5438a67009629d42ba84a114ae44ac60344a194ce012c53a857514620dcc31e88090e763d3c4f48bdd0f862912134c77f067a241a061c269059a5174a308bf3151a3f3c0614411865a4c821d3cd49064729147ef8a848187030c5444269a8c22a241918397074e32dc79e945d17e61ecc4c78b9f04d218c4710862f0fbe08dc7e787f7076e1becb5c8e0d19e509a65f98323072e0e9ca2e94612a1641fc3818a7504d22a1a1d3c6271742250a191cbf3150e128465b8a6f003a51845f983f30c4e0e9c83f89430fda042c3818a891436280c3d9899112a2263c5cf899712fa))) (q (q (ReplayFast.packedGroup 6 0x31ea12ec6150ade339412e892917da24bc3eb8671070a109a0fad15d0d62269c27141438ee601cc54686150ade29144e684db0a6a379c4f48a83028654a458096d4828728c416686bf1492551a039c5eb0b0201cc5188143140607d4225ca65139907d60a18a0300e618542b78a4508aa1f3c3f88773105628c4bcc8a3f13d1050e3e787f10ee601cc41586150ade29140a18d630482379c5428e551505050e3b98073146218542b78a450b0227346f38a83035e27a40a18a851f9e135464241438ade18546f38a830d7e25dc49088cd135251243eb83850bd101ce30a856f0b02112c1978073134e247c0a181f518b6423435f85e305d2103a0a1c44b00e6269c522846b02861b6435f89e9150a1ac4120446b8c2a15bc22a8a44889718542b78a45089611566f38a828897112c3f885eb0ee6050c36c86bf150a090481985d71436048457e869d0ced050e30a856f148a31e45338021048236bc54292a3248e481c76b873b1e7611d45ef858512522b1448c81428897280c30a856f148a27340fa8b311bce16343978a83124a1c0c35f88c5145d01ce30a87d30e0a2a0c381807308961512039c32f0c2a1f4c3828a830e0601cc2eb8241150a112e35f8c7b08d63f8a039ca450f9642340398241150901ce2c0801114ea15bc542939f0ee63f3c039864508aa24844d489b723be162c3e987f70e1a112c338886488ab16040088a75273e15bc3f88a850ee63f3c03986450db227a44be8961212611542c6872f1236247c381870b173e269c3fb920909ae175ca9486a908ea19da22aca850db227a43b98fcf12c242144be90930b02004453a939f0ade01cc3228647084e26cc3fb844b0b16247c4d382150fae046c57683d51589112e36c89e90882112c10c8a030d62269c3eb920902361152213c56f175a2fb448c92f30b161f5c220811b10ae214c41c890b0a6d01ce36c89e914ea1fd44da89b3136e247c358897d23be4bcc2c590411406424c0394241948a363c53340339c46291419d85810096206c8808a75273e4ba459b8a6700422a14672847f04ba24a465e8919087a110422585f70bea4104022810f09d220ec41c8427138a0484442890f048250141a480328a8b16040088a750c2a15bc2b38a8d0a8a158426d454590361b5c7da8ef90a89159e4e68a850b02004453a86150fe207d4054823f197224dc7758a0283eb29142c0801103ea29d22b0c5810abf37c470c85e289b7012c53a856f0b024e7c26d854580423ee229ac04b14ea15bc2c0939f148a379c54187730a6a2a245be8a31035e2994501453594ea15bc2c0939f1bce2a0c3d98c89132210f46718bed1bd6280a271c2cd2a8d136e4e6804b14ea16045018a651c3228c20fac56f0c2a379c5418a85139a0fcc3b98fcf1b1e299c26b891f0b1a2cc417481f513d1135e4e687731f9e1fc42b78615134e26d495d91e3042a15843fb870d09ae163448d8921124a2d9460288c5079e286c1668a0326aa0e2c26d88e91aa5136e54289cd00260bbca1089ef0d51135e30a806b00d211561e7845489ab26d44db891f1a9225f484290930bd1131680580291fcd1286094817c893f493c1fc44938d7e25da244c91b11763e7a241c99f1056400a212c4510c2634921fec9b3123226d448f86170b1a043c2fb42bda0a245620a6c56f00260c3c05c83fd039e109415e86470792059c049814d1375109632287430ab237a42c186791af5073e3a281cf20350af62b78ac510be218c5a1890112b619ac478848900c20af21fec6411b590f2e3668d2686a7176471e42ff8d0a2c7215ec9050b1d08fe3fd80a88383012c3b186b50d66124c247851d03630a2424141158eb24e9c5d8854481fb20643628759186a03ec5a386990cba16f460740fb90322fd205bc0b71d96159c57940b78096307c943802d0a362d2437c8b8f0ed23cc401f80a116b501ce220821880631cb4bbf4021804218f4bb28f35151a00c405b80f314fe03ec3298c8d143613e40d840318c7a0084bb28f3500222b2c50d8031027224b2018c63d00425d9479a8acb1436004454680fd140600c44d9811500e61afc3498691191a560c05482b3031e372c5694115804218f4bb28a8d1e6a2b2c50d80fd140600c44d98a8700221f3c54181b52c861b344d088d315a6045439d875f0d69045631e80212eca3cd45468acb14360de43d740fd8c7a0084bb28f350f9e49a40088acb00b22f3496980f30d7e4e5434840b7950602dc50d87f11e6a00843e7863d01fa04545438705038249a428092d30c2218941e797011361070654180210fe23cd405b80fd022a2a1c3828a1b0f9e280c018837926a626cc4d088d3036a0ce4366898b15a61ebc39d862511e506d69bc8a1a822b05145fb86610d8a331cbcb8735093d03f650d87f11e6a008431e8a8504de10945438b7b125902de3f88f350c7a2b2c5928237016e2a14212887d150d02de57e8501165a3abc26b40598a6a4b4a010c63d1462070405b8f3514ea206415e89e9150e0a94010897b134e03f49cf8a670c32186c321863f022a2a0c49f87051a5206d450187d50e7612a41c288531cc63bf4408885f039e27341db82ff1846016208ac23f016e29d407e8a670c7e190c30d86190042269c4768a31057a27a40e08f3510322a1c1528a0307060c648538114847f02dc53a80fd14ce) (ReplayFast.packedGroup 6 0x10e5418581008600445428a75273e15bc02dc033150e19a438293b28087010c53a8033150e2a0c02d80210172141c54640b9800601ce20181c080b700cc00187cf29a6120a021c03300061f3c02584830066012c546858115962a1c54187050006299c010962f136a26cc6368bed1a5e3bc44c489cc8067160400186dd0066174c6f68043140604e4008939f1ab20ccc4f48a8522ba2734546947314620f143ad88c917da138a021c0030dba00cc2e98ded151a51cc51883c51ab20c0c16c84c7094e2cc4a2c8c392a5100ce0218a8d103216040198011273e008400186dd19a61f1c18189cd14ce16046208b1b012a34bc9d48059926254a48c840438b0200cc008939f0006010c8db8e6128b228c419a89e9147e280a021c03314ce1604008939f0042000c36e89cd099e31045bd8fb880671604021939f18820084001803300b22a3440c8c351ff2016c261847927523ee202dc7591e2501660198a310086160453387f1027206bc50140338b02010c53a8c410042299c00186dd236e2dec59891df123631a401940438b0231040108a670006012c5658a8d0272286c5018399125226cc4b48033a36e2d02001c5810006010c19d80590066055c008403380060164412858100864e7c7af80590b0200cc1a18a83148a299c010805b0d8a32fa02cc003150e016453a8073151a206c9c397650b024e7c0198a830e0a29141a18043067644049028a670042016c3668e930ec624a4a41907b051e11d4a994059950e010c2c080b900b2299a05ccacb1436012c0088c01047101662c08acb1436012c546803315060d0c2d480212c5e15b438289b51366254c48f8c6d17da19fc2c782bd133900ce0018043067629142c0803300b22a345338021188202e454380731b6229d45428acb01e620f4ac18c7a817320947fa405b8b020044542939f0285016602185d700060cec2c0908d0f9600cc00886d1151a29d40398a868087000c2c087cf003a010c50180b9019229d402d8c41159600441978eed05d21b34680926929fa016202dc581019229d45658a1b0172012c5468011150e010c50189cd148a04345418de700b6299c01085e31a7e4a3c4f4405b8022012c02d8eec821b16040648a750022000c0218a03065e42342f182e91dd9032605c8a870086280c001858100e6157c54640b98006010c501832f0b022734522877326ba09e45fb8a830686004454289e914ea4e7c33480130ade316c4aa8cdb123624840ce870f121247a4b768912808700742c089cd0006291405c80c9151a010c53a8acb14360de41cc88791192160453a8acb143601ac1f9830926b2468c7bd83cf05f222ec0e488d3179638bc4f48cab021a417c0b688811115010e00180b9139a01ac2b791df00862494462935503323e12064c003017220942c0804b14ea15bc0218b0f1836178a05cc2d909b62a1c4e68581151a01cc53a8acb14360e6446489b3061210fc1e791a300e343248df4043803a2734522805f118d000e2c08a310006280c02189cd166202e454680c9159601c208ac3430b1d03262c0896314e902e62c0804b0191010e0018043150e280c5188581031620640fa811501725e641828a85076227a449888d116d104562c080031406010c543818b03ea012c9cf881914620e0c5228a8302862a145bb8a83140628c44f48319148a351c54286c5022907d640c80fd0bae21ac63e8a1b0efe0e64464418b951a07d42eb8003140628c41e283051b8a129c7288d7320fa19e45428a830173000c0218a87140628c405c818b151a07d47e889e9078a31620fac003140628c42c08a67004206bc5658a1b073256ea0d7cead14e9062e40c80fd1ca902e60018043150e160405c80fd0bc62c3a05cc9cd140628c42c080b9159603265328a7481732a345018a31139a01c6a988a1a800728c452285810f9e01c4001826b097a1afc54389e9019229d40258acb151a20ac50d8c81196227344368199114d000e0388a310b02004453a939f01922a1c368800310324ea45878c810bc631f450d877f06e623245f6918d0999000e0388581002229d40648a31151a2a1c3688003003a16044e6801114ea15bc9cf8675148a5baca94830f13d2004c05c818b119245a20c5c56f175a2fb497987d30fae094c84840038b0200449cf8a7522ba0ec4001892880e316040388011150a29d49cf8a83148a15bc95a414394ce008469d40718b0201c40258a7501922a1c40c941101fa30d419a85e280e316045418a310f9e2a3409c8071150e03243828a7515963bb450d8021277d010e51887730f9e280c1c18043150624fc56889e9134e254c45f81af105653a45bb88c08087280c51887730b021f3c02181f514ea012c5658a8d1056286c974818b11d641944f4833d1662131a021ca3114060e0c2c08011150a29d4039814314ee2a344d388bf119631b41d885d721a60c1402189e904ba2c721d8c0210205097650185d7068a2bf45959583086a2e3c05741f580e62a3451880c9140629dc4d38953035e22fc48f81430c2a17ac0fa89e9076209746658afd0689097635f8f7f29bd07d635f8dd329be10f47cd936c835f2914541893f1b9a27a42018a84819318542b78a4508aa050c518877300e62a3430a856f0bd629142c081af13d207d4533802104ba2a1435f84e3134e247c2c5843d0192)) (q (ReplayFast.packedGroup 6 0x2bf41ad82cd07de1774af885d920da197ca308a8b00420d9c53a823b0e061bd42948bef005e04b40b1803f093204845a48bf7025627fc5358a69139227940e981a508f904ae2ba8845025501660bc82d306b208dc1f38afd06b60fbc2ee85d920da197ca308a8b00420d9c53a823b08ba16547748437086a2af40178bf7104a04d40f281710d7600fc2aa879b08320c0c533857502560fb402c43efa8c218dc22e8ee9157a0fbc01788250b4204b43e287952d7518de2ce8ef50a52146c37c43efa8c211747748abd005e209491c87950f890fb604a871287cf08ec11b87b1286a00fc1b3912686b356d41f3835902f20b3457e8701086e16742ee931d2106352a1f3c17924960fb437d8ad90c710d661f3835907db14a428d86fc86b305e41f3924b06b10f9e2d085a50bb23724bce4359805e2bf4a0b93cb1dd218e42d2417986c605e2141c76529d105e631b865d15fa0d840bc83ed07de1c0421c84fd28e22cec332417986c20d6432e82cd0c6e29d41db82831d6619dc79a8a8d0ff226cc48c817907ce18443ef86ff09d217d4342c57514cd0f9e33b8a8d0ff226d4465894311fa2b1a0bcc15302f217740bd428386c21974166863715161a1438086ff0e760fbc38183e7151a0a0c4d98bed0be11a1657e865d059a18dc1db84f7086e13f459d8ef5151a2a2c2ee80210ff219f64da867b91962b1a33cd2bf146119de4098eb28cbb2bf41ef94612dee13f41b087010dfe2cb43aa812129d1194e2e78d0687df2bcc1f746378c6e5bdc89384ff286a183ca5197348c6f1ec402583ef2cce50d4b898afc8be31f545018383146117be3b185f08b7b514c57f897e8b5716744d785a486ab38841aa407780ee16822c8c19920f10c7618e916e8b0b0e0416e45839b3249722b3c7190df636dc37c93d729c1127624e911e848b305c52082448ac311d4985455f8f5a19ec48e454d8fda0daca7345459d661f7c2a245478fda151672986fa8a6b1d4c40a871b1a2a514c1cf8b3f1e31149e3fe85b68413126c35d8bc5041259fa283d2751e61138e9198af689b7205c93a8c3b20c5135e1db96f71d823b3a063c397102e0f7c063880b1622402226ac6a50d5219bc24244cf902e382a25ac817096a205c5c544cd955a1be2263c81d12811316b7b836889870e9468c41b78e4207f40db96f308d241e225ec5531c1a199225bc5590e7e1dea241d4cd0b8504ee241813a894f346c90e858f0a223fa442943b188fe217c90584b686ab0d541d841ad933621344c78add132223541dc81ac80ef3e0403b41ad86e63854795834f039206b224ec579125d1226b72854c8117011c9ea400f847608dc045803f09e613f400744839082223a23ccbfd2c1103de86480f688d719a458c87aa88c702742ed8bbb25a111561e18ac4889720bc73c442da64e0be2213d32703b5106e36d904c87bb19c441c426b8cf6354a106c98f18d2265c4be902d25ae387c6b041ff81320bec0a58c2e83071edc4c78c110fb22bba06bc337222a035a0b2c4950b9503163608c4f08ce1c0c34a94b5209a17642ed8165175e0f743909121018a581c9b88183076e09ac3b18afd1dce08020c1c0c50d82313c0b29121084e1c643908467175e41342ed85d9296a1a543818183104e07fa062c6c1189e1c6423389470de203120ffc3dd2c0e4dc4096826b041a2bf443b41838d82313c38c904d0bb2060c0b283dd0ec607ec24e80c515fa3c52062c1650d82119c34a848f018a07fc35b420d8836083420e426b8c2218a479a8c9b04d61f4c4d389a111962e7c3fc95bc884f04bc942937082cb1b047ca8164818b119c3608c4f018a251c2a0979482cb1b04233816481130cac04443b18b3a1684231961c8733367c57e432787a2166434b431b90221bec1b086fb0df259c40cb923d08c25e2c2e542f197d2173c10385a305e21a5203dcf0d00f50bbe36290ef0362331c6ef86610b9e06745a542d7888619fa15ec6df103d09ae5538d3913ad01ee28092d30b4a3c5c21a807b007d09760ec83c105f108fe4cd884d131e2b741e1863707f508e63bb8cff027b0fe409e840083034bb435288570302475205ad0c5016908c6578885e844b0c9c0e987b515be4bba044c2cd037a2b8434a87030a4e49a4ae5845b08c210dc21a805d29c6007494a9785044a18343f286b303921cec3b18089047208fc4918a5f138e08c4531423993ae2a9c5128239155508fe11f8f2d13b22aa418b8d6e847f1cbc53e89cb143208e61e78231862e406a0fac1552246212c0bd41e3931e2b745cf899126de072c12240d588d21184233804b01aa08c421641c5956a2bf20d7c457151d067659181c4832b0bd4262926883170bbc18d89da82871afc0f14139834a4d52087c42f0df23704114410d93fe29a44f2893f1459032627691a48173206475b8d210ec101ce0ca8e0880b74a9c2c54043808a043c076403380423c22001c581000600cc54380430dae016c5018073151a02a4ab489cd16620c242638a31047e15142a38cb9004231042448c691a5d01ce02d8a030086000c2c0804b14ea01cc5be9569089628c2039c05b0006010c039804b05ad01ce00180430dae01ca02dc00300861b5c02d80730006010c36b81211305016e0218003006616043e78eeb0b21010e2c0800300861b2c0088a750ade2a0c542939f00b5) (ReplayFast.packedGroup 6 0x11d42a884a50ec62a343fa89b518da044674b8a6681770b4c0bc805915fa05c453a8081059a108c029873b00ba4c742ee812b1516008405d81f5046e08ec37b802f0a0a11745f7859d160611d430881110ea61d8c9a38a870cf228144278a068223154423a873b02223c047b2878b0d561dc2088ca8d0aea2a2c3fa89b5136635c46ba8c6d10ce246412995590b7617dc336809702222b8a0fac3690dfe2d7421b859c82e30f9c573412b9d663e0407dc7e31cb2388205dc05314cd02060bc805915fa014c05d812f02620204094836907321fb4af8823b0dee03ec21e845908c204aa0afd16905fa59bc516412b95161cec09580f50ea62a0c5338a45150a2a1c3828c6482572a2c010873b151a197c0b19445007e1d943fa840b18120afc52540fb82f201640298bef1de615442ec84a5007e1d8c21040bb82f2016457e80bb086e1bdc92585a4817700a40bc805915fa0b3402986ff171e0f9c1ad8a75017617642ee801d025619dc07a8af30ea61da454584a500423ddc21d8e750b2a04d40aa8171101a2a1c16387c10f7a08a407d412b80a605e402c8afd01761774af886ff07ce29d41ad8b8f059a1cec546865f1e6a04ac3f681350b4a11840af817102df19f43fa415f951a1ceca22803f0eca30241f68d94825716540968bef02c62d3a05dc17900b22bf437f83e7171e00a416680531de616840e284590c22388409680bb0256197c0b19445050600fa095ca8b0e7603d4579875310061f243e286e9067204aa05dc2cd151629d402980590e76023c5eb80a70076057c05d976501ea1d4c095ca872eb602fe1d389a681771cec05d87c90f9603843c5801f0d9a2ea205dca8d06760cf46ca823280a7016405d805315fa173c779802b08b2118421b84351afa2e3c2e385c31da202bc05085530cc9014e57e82d3017602fc017865300a6173c02c873b08ba13dc166928717de125c5818b8f280e4c743088e2108ea123424d803f01422d6c31e8e4b02aa2a3425e87f51c0e26d400f8d4901be0cec1178c450421014e02984f72d4102fe05d85cf017e1674065cafd086e579205fc1790b9e02ec004839d046e00b457e8ae70c71002611b836915fa57945738439001102ee2e7805902f2043c37986f1222e0b3457e836901b200bc56c8ea92242098454580bb0c2202fc5f785a3091a126c02e9083016e2d149b0860116b619e40659694817f173c21a85c30c022d1205dc5cf0b3a380c21a90830b8e170c05f80bb1c965dbc3e440d98052492c72b405982f20b4c1ac823704760f9c1668afd06b601642e780d90e06043c0178ef308b2118421a85c70b8602bc6be815f151a020449d83ef0c22388421e8a8b1d96381c2f8828f0422269c11786692219043e2948e9081b31be455e84f71de600ba02cc35906ce0d6c57e82cd02f20b4c1f3823b046e016406c86f9157a2c0c27b843909fa10bc017803f1de617642ee95f10a8e2a2c010810f0cbe058c09681290b49043e53a8a8b003a202c40c87c10f7a0b1c54382290d6603ee0868a030aea10a454240d986b20d9c57e817907ce08ec095803f01b210d407d84ab0a8a2b6432f85a5081204a4b4440fb95fa036421a8359047604ac01f805906ce0b340bc82d307ce08dc0b785a50b3a17642ee84a52be24c7425081630056197c07d880b0806043c39c416f95fa036421a8359047604ac01f8367059a05e416983e7046e14a431b802f0bb2177409684a52be2058c32f80fb1016100c5a4810f8f7a09d206cc359047604ac01f86f50e0601641b3835b15fa0b340bc83e7046e3ddc21d845908ba00bc0878a8b1d9605bc3088595025a008406c95f10e62058c40c865e81b30af400f80d902be204420c8a8c82df07d40b788fc83eb57c40fa87310b42206409484218cbe058a0fac599026a07d44088a8d0be219ec4d3410f95fa0d6437a8f77046e10ec22e802f08b210f411d812b007e1c0c02c8367059a05e416983e704be12ac75985450c162a3432f84092be200740b181290b421f043de810f2aca2a1c2658407136a254c636867f27421eb4a9a44098bba3e02095c12b0e06016457e8359046e05e420484350a9e169440886111c422a34545802108334f34518440986b21bd402c8afd059a05e41f38f770876116422e84090f9e3b2c20c88191015106654687030cbe15542f887970f26269c3e288cb0bba2b1a204ca8b04be12ac32f958482570d6437a805906ce2bf4166817905a60f9c53a823b046e0174204825f09563acc2a2872115b21c9c163860b0cbe2a342178081025610ec2aa84590ad504ae23a848b086a126400e859d1c8e101c3e089b5043e31b474b812a88130d6437a870300b22bf4166817907ce2a2c20c8ee91e222fbc4088499151a04842048aeb26c11066545805d0e0629d478c808108fa153c20c881114e61084516447d8876166439888190f2e197c2aa441988ea153c4088a8d1d2e3a342f8405986b20d9c1ad8afd059a05e41f38a75047608dca30906d1516008432f83ef0bba57c402c805d0b324c74015812902c600fc27e86f917de11d424c812113622fdc09585751506465c542412b93fe29ac53489e504922d9a02cc17906b208dc1f38afd06b60fbc2ee95f120da197c1b3823b00b2169409586f909ee13f40179691007d04ae0bc80590b4a18441ac823707ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2c59481e48197273453380951afe02fe01080bb9b1a299a043c5cf0ca6168c23684351af9014e80186cb104a25ba005c0530016020654580638006295a02cc23b244207ec757400b80a6016405f8a8d010e0b4c0058edb04be02ec06c81050fda018c07889b515fa020491080ca81032b2c12f82cd11962a341a48ad5146229d404093510ade1e3462a410580162bf4a2984f71b1103c620387f524421cec57e81e5294d036605d80531596016405f8a8d010e002c76d82cd04be137c33187e900c60dac06c87f50e7616f206ccacb069226d44dd88bf109a2a1c06c89f913be28cc183898481b329d41e2965707f20a944ed8afb010102fe40983e51efa392c40640bb8c7a02fc05d8a8c817f0b4c02c800b1db60b3412f8053150e280c51880bf0fda1fa403189e916722a149108afd0197079424d82770f7a503a05fc00b1db6014c5658a7514620f141668a03060a191c322825f150e295c1b594530a0a02fc3fb89b5137622fc4268fe9093d02fe1cf80be810f002c76d82cd00a62b2c53a861114621fb4331836b073e514c4098505151a0f1404387f7017f1cec1ad9416810f28c41e289b5137622fc465884d14ae280c66193590c2e0c148ee813b07f501660058edb059a097c0298acb017e016430887ed0cc60dac4098a8d14620f146388a8713762134043965707f20a944f44087951a28c463889bb109a26d446588bf078a280c563893526d60c14105833d039206641fc86cd2739016605f805300163b6c166805900c6198c4098a8d15962cdc53a83491462020450140598016014c5658059010e204c5428fa101e9021e2e080bf00a62b2c59b8a7506922a34040800b1db628c2040c30518e2021c7448d51136a26cc0c488bf123217dc2fa8049028210c441c8883008616140764059817e014c565800b1db60b34501825f0102204c3f4836b00b102fe0298acb0c7a3cd405dcdef1026390a02cc25f0102204c02c40818d3629d454680bf0b7e26cc2034059966e137c5418a3113d219a4734400b95b2002c33181270e422bfc12f80810de60da41498f7d0176032c01d85530aa20162065c6f30de22bf40298acb0ee22d8407840bb80a62b2c53a808115b2002c331812715fe1bcc1b48f7d151a0a4c1db86f115fa108c09680630c220b4c39387290e420b3459b8f3501763ee40868a6708ea1ab205dcacb1e6a2cdc546873b059a097c05f87711fae0cec29693c10ffe0c0c1248d93136a51ec5a8408195fa108c005866300a6018c166825f1596020405d80cb017e202c6f783611a162cea065cafd04b60d84b7b84fd0e0102ee0408afd05a62bfc029800b0cc6018c56c812701760b3412f8acb0d7610e4380823b06c25d4425580ca81032bf41698aff00a6002c331806315b2049c05d83e5294e020205dc1b11c120da2040cafd00a6002c33180630e420b3412f81c30102123421c86e90e021f141b085d718660cfa040c72104be014c56580bb01b237e404040d98cca016205dc25f00a61c845658afd09fa1c041b0808198660362005c2d30e42014c57e800b010200f405d400b95fa108c0298acb102620843908aff059a097c37886f3020a2d8400580d901e3126c56695430875002e0298acb04be0b34409882115fa108c08286f30de21cec53a8a8d0fbe0b4c57f8ad90e4e1c8405f886f0ece26d401f8c6d01e20da40a981350016043423a8110821b10ecaa195db28b2503a082c03b0aa615443b28059017d020639082d300a6020411d8afd0177208440982cd04be2b2c06580d9093602ea06cca75151a3f3c52b8a8314622a142b78d768197108c5468a75017e02ec23a8a671cce1ab205fcf35166e2a3410584070afe26d44658c6d150a299c0af85b520562cca040c053159629d44098a8d0fbe208456c8aff05a60b3412f851d16c21c04274843901020da40719587166e3cd42fe89191366562a040cacb06c6020401c81531bf204d4005820b017746c43594081986e1aec02c820b02f6002c09a40598b86172c2eb8cce80a72bf4040817906ce02ec37f843700a6492c839405381020d9c05d86ff086e13dc2748171059a038c2d58a7500a6016439d86110c7219dc5468f350bf223d43fa40bb82f202041b380bb24962b64294870300a6016439d8a8b0c22008431c8d710cb102ee1668081017616942ce8123135d02ee381808106ba0b34169805300b205e422e845908c210d4b3d80bb15b23aa401782610196168498e80d9017e3c04b5d814f021a041205fc2cd00a60164545873b10561d8c05f85f081b30b3498e8a8b00a6016439d81790f8a3d948a986e90eca1d9c01f87b100420362065c2cd151602041ae82d300a6016439d81790bba008472280cb083a03643d8810da012563a06cca8b020a056c2f8880d2dfd032e00e8a8b0f821ef420b8229140655948dc8a31021a47d42f889fb13da0ac44d340bb80b21bc40408367059a014c39d81790052444c06c80f10bba2bcca228a8d1e6a1ce4a30816e81030b4c02c817915fa0b3404086f30de20da4133928515fe02ec22e8461005e5ae439c81c7025e2d2c3ab87870f121e142d081e90f8e132498640bb8b4a167409789ae810305e457e80810176032c2d185a5025603ee07d8eb281971174065802e825717640b88a751516014c01080590e76165431c84f717de) (ReplayFast.packedGroup 6 0x45402881e70219045602a804f0b522a2c0018a570b9e0d4c8e080b8821b1fc454180ab00a2204c2ab8a57082a29145428669021a2ba466d89b9166104363f88557148a014452b88130e061f9c056c61125690156081804f009a02ac005833300aa2a2c0288a5719ba2cc44618bb9015a1fc40258a750aae15bc08a40ad809a02ac199800b009e0154545805119ba22ec12f8a871462280c6b58a8c80ab013c005800314ae173c05686df1bda015454640ad8016286c1998a03008e23ac464830302062a0c0268a31150e1c1467a80ad26b5040e027804d1462002c50d82130db22a2c001837314ae173c5f48bab06060d145018047119223ac5ed8cf5151a012c62f89a7117e0b74056c0ad2769013e02680ab0016286c027810304be1b7c54580030042295c08687c706a6047440c801d2dd62a345018969008e26ca086c10304be2a2c0278a670016286c199810d04d10476541810304be2a2c0018a570042002c50d8a3106e61b7c533804f150a1f1c1a98819148a2a3423f83bf1cca25a49de86ad0e1e1c444d9862111aa044c1a84103809e299c02680ab00160d1448388cb136a040caa68a8c82070134055800b14ce241c4678887009e012c53a80bf151603c6005804b14ea28c4026830f068a2a14533881309be2a0c3348cea809f100c027406f8a3e26d2027ca67151a002c50d8a31077e1b3402680ab009e03341f589072be2232c4da92071b6a415c53a873b1cba18f435a848f03be54540b18609025a05f2027c2b314ce2a34366804d015628c40058a1b148e241c46589b51b6a002c39d8e5d033a3c52026ca310016286c4e6812b009e51640788a6702061b345bb8813151a0efc02689b5240e36d482b8a750e76397431e819d20cd013609589cd009e51640818aaf02420d0c54180f114ce2ddc4098a8d0016286c51883bf1882295c366891f119631b4692858f0566184408e806f009a49a47a281c912690136005804c80df2a340058a1b077e1b3453a8f350d5a414423a86b9039237a49a8915900dd048609589cd009e040c0059459155e25e2081c0f102562734027945904be28c40058a1b150a040c54683bf1f9e55344da8d4906461b64950974a81e3013c095825f139a28c40058a1b1fa201448aa8213150a004452b8813150629d454686690ade3f3c7ab8db4809f04ac4e68a310016286c4f48121009e280c1b6831901e2012c40981270e060d140a985d702822a146fa84df1505054e00580f10256204c081813b150903c602780df8016569a027c1210256097c5438a3113d20a944e6800b14360cd40788989003e054c54683bf009e175c18681cf1dda29d40af88cb080a023c06f908b02aa17120afc8ed136a045c1ff8c1707923032027c00b143628c40a98a8d0256097c4e680f113120cd409089e9150e299c62082d5148a36bc1df82d914ae0a94541834302be29d40b8891b124224945cf88d312be2c844be876d1b6a1dac0d1803710b21cec56288b3110a3694116911d267a19ac57b816f009d05c653a82a50f9e34942c78611023a05c482b863d17fd05c64da89b712a625f40d1893d02df156c84b415fa40e19044da83fd12a6247c63681a3084a163c42b90512591054e09580f10016053e409813a81e304ac4e68a8501e2204c6b1810281e304844e6812b029e03c4522801114ea2a144f4825f150e28c40058a1b151a1cf46da8241136a1ac48ae414f8256097c5438a85139a320c4098d4082432734090827d1cc504864e685dd13d204ac12f8a871462002c50d8a030632053c5428121151a204c08185a9068a0bfc05c8b81150504860909064829f002c4e685dd068a05064f4812b04be2a1c0058a1b02822a0c35f8eff206505065188a030632002c85b8a1a827757a41fa412b939a28c4545800314ae0504095813b11d62a144e089e90006295c2ee800b14364d5c54386c51bda40ca0a0c9cd1516000c52b85dd1462002c50d833d25420af45578c6315062a1c5428cbb0e0a269c4a993a1087a2acc0018a5728b229149508a830e0a2abc542800b143628c465d89a712a64e84221866924f2304c4d088d3009629d45019781033e3da41a2957a82772a2c34d800b025623243bf412b939a000c52b85dd1462002c50d8bed008e280c19a8b15113e1f2c00f8a830dba32ec5434103939a1a6c005881302562324494895d0efe5e6cbcc945902060c8c31e8d1e8257204c5338951175a22f4095979b2f32516452b834315064e847a68d248257204c12f869b1462012c0058a1b13d2137c6418a83130e280a093c00b1879035612f8a8b0006295c2d480b901a9048e05c8a8c82431cf442440d58016286c06a81211d4d03560058a1b151a0354090ce63206503560058a1b0b9e0f3c5ed8bed12d61844518825f1516002cb7040b994ce02de025800b1c32173c05c812100a202dc4b58b4501aa021c5a481310b3618e4103851b059e501206ac5cf0db2035417840b780a24a8405b411183d6002c50d8111017204845168a6d1e9e35341b588132231048600585cf0246048406a8ef30b461a5c0c88adb2f2e582a091c5cf01721ba477f8be9016e021c173833e8173002c63b88190ea602e49c585671016173c798828b050a5e7499a8ef31d51044670c8a66821b280c02388c8820b0ce45db40f184be40fc73640d992b2)) (q (ReplayFast.packedGroup 6 0x3c454580cf00c503c6026800b14365d1c80b903280a7014c0268011166e03f4078882110d23cd40818e7b1eba04163088b1a8207004459b8a53138e137489a40fd80a6004459b8a8d0016286c12f8a8b1e6a000c26e8de880a701340058a1b0ba6014c9118c292065014e02680530ba6002c50d80f1020a3a9481940f19516000c47c40dd9c32013206ac3390695033e522804d0016033c4d6898b10363572067c5d9009a198406a8339065e0cec0678a87150a27a45419529140627340d2841f28c2304c54540d5809a252c6f08bb729d102de02389288163332c4c0407b80163e72037d2691c9a123447b8b7080ab170c47b85c6809f14047bc807a809b002c50d8a31009a02ac02789e900de2a1c0588a67120e232c476935715160154409813b01e1015602a80b700de2a1c0058a1b1462013c4f4804d015602c45338907119623b49ab8a8b136a233c4438095068a2a347848ad32a9a3cd439d93ff1b4a1f043df83911cba310467e40b180aa013c02680ab067e002c50d8345009e27a4518806f150e0a94026832501aa2a340258a7501ba2a143bf8f4f11922334465836b06e62eb460288ed151608f41ff8813016211c43f58a570c22460a06ec04d0156013c00d80dd01aa2a340058a570006053c54540d58016286c1a2804f13d228c40378a87009a0c9407e80d5021a072408a8db5136e2dac52284930205045654389e9064a1cec61c8dbb02050436518804f009a27a4192806f150e002c50d80fd068a02ac61c8b0081fb2a14a948b0881ab002c037804d0156013c00d8a1b1c922c040e485cf04ee49a2037c04d1462013c4f483250016286c12f8a8b00060dcc52b806f01fa2a341df810d150a0354067952912722de4541901b053e0fec7b1874702ce1c3c14c410d809e015402680ab067e097c0a28a8a81fb51b407e80d480df097c545804d0156002c5338021024e26d4037804b14ea15d462b40b780aa013c6b4804c80df002c69e8a1a80ab013c518800b1436015405b8a8d021a299c0378a8704be2a2c81980030042051452b8121150901be08a8a83016e2a340868a670016286c51883bf009a013c4f483250ee60a94037876b182e1db4aa68ac510be04ac476897b20ca045c2408a03168626ac2ad868f148904ae08681278016299c02680ab0a3d01be005810d14ce0134055806e822b02dc546800b143628c41df804d009e27a41928675022a049c5438fcf2a9a0a944db89bb12fa2134694878107f2045c967850f06e652f2093c115150a02dc546810d14ce0154518800b1436097c54580030042295c090d0571b3626d44958a44822b02dc027800b1436045454382792065045697486bf016e013c3b9817710550436027810d1dba04548478a5700060b545454115809e27a4026810d1dba291400980b7151a28c4192800b143604547e78db5136a229411e410d8016286c51880b7151a0efc026804f13d20c94541810d150a0f1c08a8a871f9e0a946da89b5136e26ec6a4897d109a311c694878107fe045c5a1852f02ce217a08ac25f01aa174c7c7410d9506002c50d8a31016e2a341df804d009e27a4192810d14060db40d29475054a2a1c12f86c515162fa4031410d8016286c51880b7151a013c02680ab04f21f745438b010392040c2e7808704ee5a2a081c9e91506002c50d83bf148a1a6c52b83431dda040a05bc04d1462013c4f483250016286c086812117ce20644098a8715160dcc05b8115150502de086812117d21afc76e80b6824304340268a31009e27a419280ab0016299c090941113162a1c5228013024e072469988a115ba241a093c121009a299c04a856114ce013402a80ab001616dc49888d1120d0486533810d009e27a40268a31150a04844a683f714890486542800b143601540268a31009e27a41928a431505043602680ab14ae000c54588130f8e1f2408685e30d9603c2086c04f14ae000c545825f10261f243e3804d0156174c0868a5700062804545410d85ca1ba202ac055150a1eb40268a31009e27a4192800b1436043454382a502422a341df8fcf1b6a26d44db89bb1a9225f442686a30d4a34a43c083f907fe0744297850f0826059c562412180aa2a1402789e9021a2a1c518800b1436012c53a85750ade299c52b8be710263774545410d84be2a2c0018a57021a012c53a8819023b15d45f38a66821b097c545800314ae0154542804f13d201345188d9b148a03541fb8a6680ab013c0058a1b00aa09e4a08903280ab28c402789e9150e0134192800b1436015435f8a83021a2a2c1b98115868a30fa086c6bf0d96013c543804d0156002c50d810d0f7a204c81992691602072413b8a67188215d453a86270a025a02086ca83148a28c402789e90d3601340058a1b02762a3481983bf08e24ffc52b83430207053453a40559462013c02680ab0016286c02a81c90d6a1ae439d8763151a40cc6da9269136a126c6534055950e0134518804f13d20c94055800b14360ee470a88cb11da3e0c5018f951601013e518804d009e02ac081810d151a015408a8a5700062a2c71f811d061e002c50d86cd003a097c1df82b3291e07248b4901b11921cec45e8bc524d2337208eca5700062a2c12f800b14362a0c54280111f9e19a453a8db50ade3d5a08ac0510b9e318a086c04b14ea0154081804f009a) (ReplayFast.packedGroup 6 0x2a2c38285a905362f6c5f68c9d0fa64b5c03886190c362bba010c04d004200cc79a4073809a0014001832f211e02a4031c0211515017e008800500a612a40058a1b0d36017c0f580730dd202a4545807b00c6008454386b1136a3f22031c011150e004402984a900be07ac34d80730dd20014031807b0e7a1fd435889b480c7018c533407b80c6014c254805f0d36000c0888a8c80c7014c02f806300f6196453a857508ad01ee2d4801100a612a402f81eb0d3601cc37480a915160084005808100a60044254805f03d61a6c03986e901522a2c2d4807a8153000c002804d10420e946fe87ea80e70134002800318de2a2c1978be900423be434d8a8d0022002c0398081936a4842039c05300e60134002800318de2a2c1978be900f700840318c6d0ae501ce026800500060cbc5f48a6680c7273402f81eb0d360044001800500a612a40268f01113e1ba202fc9e900be1a6c008804d000a000c526807300c653a2039c04d000a000c197804b14ea206c08e405f8d36000c02984a900be02e44f4804d000a1a6c02f806300e6004417494e880e700440018005009a27945268c0880bf01cc02f8a8c80e701342d4806315160084029847f13d22df48cb8a8280c70134a30800280bf014c2d48011009a2a1c6c78db114ea0084019d3fd15150046008804d000a0cbc13c8a848023013400288251c2627a40018053095201340028c67139a00440258003151a002c50d83cf009a0014629825f1516008483a875a80230134002800318a629d4342804d00060014629832f04f200cc546825f1516008402984a918ce2094709800b143600444e889ed1a7e29aa008c04d00060014629832f04f200cc546825f151600849ae800b143600441248de8802300cc5468a7500a64c0463689b5009a000c0028c53151a097c0088a8a806729d40268005065e09e400180530952319c4128e1326ba017c2ba8033139e06bc4f5405f809a000c02984a9000a0cbc13c80b88067097c545804d0006014c254800518ce314c4128e13065e09e401080332a6a27444f68a6b12620c4c04a88d105f61d4c6b3403384be2a2c026800300a612a40028c5300420cbc13c91990171000e001804d000a0cbc029808127fa31bc1d2959d166e295c02f86cd0066553c99e403380662a0a02fc04d000a02049fe83ac8067000c040804d000a0cbc63783a51c5a2b5a001c04d000a0cbc52b80031516097c4108c6f074a00cc7fd81950d162b5a019ca83000a013452b800315164ff453a856f00a60e94197933d0cd201349fe8005150a5d1c1d64011801600cc50d4005809a0044002805f2e8e037a008ca8b0022018a02fc05f0022001402984a9009a002c50d804b24e201cc54584e5000627f44f18307016e312c35f80b1028501ce026800509b602b4938881b0ec639e479080732d2e29ea02fc0050022014c254804d02ae377c19d85e31942004412f8a8b00060014026882513fa2a3403d92e914b21b143e6800b14360de402984a9003a271c02f85e311c25ac44f1831f18a101ee026800b01aa286a028c0bf139900460288005009a004455786cd24e25d1c546807b15150046002801105de0132008ca870022013450189e9063e037c9a389cc802327a402694610022002c50d8a8b1dca280a008c01115050146002804d0016286c0548a8b00a240cc056c50709b502a60268e190f9e00140058a1b206601342e78ddf07950046002804d0016286c35f8011104a206c0548e1d206502a6026801110362a344108a8b000a1afc780807b804200140058a1b1e1226d44d988cb18da011c4ff89bf1cee16e2008ca0300f6014c2548005009a1afc7808fbb25d20c0c0058edf1f1607240088a7514364dbc54684b501962a2a03dc04d001602b450d4011809a001435f8edf00a612a47dd8f8b1f56118407980d8800b013403d800517ee012c06f400580f6012c546800b0152004413780cf107a17fc00240cf80f6002c0258a8d019e01349fe8a8b143603749b040a980f601349fe8a8b004202a206ec89913664842054c07b009601349fe8a8b151a002c50d8fcf14061fd444c89b2802301ec0258a8d009a004400580a8819f01ec0258a8d009a4ff45458011001618f4010826f01533c0470e968280f701ec02984a9015216a452b8123019e1fc4026800b14362db47808f65104a40cc36c94e8819f002c50d83cf0b9e280c02984a9009a273410383091886023c17d80ad9192011ca308a8a815301ec53a8053009a002c50d8a5714062a1453394610aea2a2c01080471252339203dca7500a60134001856f1516208454284df1eba02b45414053948a01ec02680531036033c05486e30d961b7406e80f11c4e320c54580030042040a078c0cf00a61fc406e8bd900f602a436e86cb0dc6013440d80f1016e21a407e810513fe26fc6c99134820b03f4081804d1036273460a8a6681fb328c02640f18316177c63f40dd81ba014a05bc00b016e2a2a054c04d10363a8c5f080a8816f000c29940a9809a328c02687f117b23be40548a8b103617bc7ae8105020501ee02680531036012c3f880cf1c461b5c7da8ef917b202a403d8a8a8153002c50d80030042294c4e389fd016e34b2029c0cf151a014c054800b1436013471183391ff63b7454580030042271c3bc8ac11dd627f2029c0cf00a6))) (q (q (ReplayFast.packedGroup 6 0x14c48c082050c9908963be850f0f0101c63d68070843b09b4156421389361a72108c47f1a0901be2e6806e8287205c0a1420b80525442103c5eb0c7107ee2f58634820f17ac08341098bd604220fac5eb0a0507a62f5865e83a3183453a41cf8c1229d20e3d5d914e9070eb318a74835f13ec53a41ad8c4a29d20d1c62914e906763168a74832b180c53a40f981f229d207fc0ff14e9064e3138a74832318ac53a418b8caa29d20bcc4ff14e905de3288a7482e3140453a416f89f229d20b3c00d0936503a0b0c30b22d905761ea81ce82af185429b406f84fa01ba0aaccb31f5d054e3ef8c02810337dc0404059ac8201620a7c6d50b6105361948ca8811b1b3c04641458b9a0ad20a1c3a51f2505069428e8a8277205c7c6412b8a322ed2093c6db1129048e1958c3081b32ae406c41218c5e43ca08ec00f1519045e21a84ba822b3cdc07741118c0e29d2086c60f14e9000e0019034820b000c3cf4103800625c207ec003179103ce001950a81e3000c2f040ef800627c2072c0031471037e001882c81bb000c2f240d980062a8206ac003104d033e00188288173000c41740b78006179a058c003141502a600189d4810f000c376408180062a6a03dc0030dc901660018a9280af000c377404b80061b9a007c05900ae003c0258a750102001202bc057059a000c00280590152021c1f9800f0ee640d45458bc100060fcc81a8a8507e6012c53a8bed0be222f43f880b10fae186c30c8a8314061c4492f807a81632fb41f9804b14ea1fc41c19559070e0e146c9870f00f703bc42b89730f6a263c56e899712c224bc12e8fc103ae396c70d853d0e99018e05c8bc080af1dcc007808700b2015c00281eb07e6012c53a8a83156226444c7899b17da2b744268a85016e4bc43888a1b068a03bc1b9831111720fe412e82a880af01ec3a9805722d61d4c031805700b2021c05480b08197000c5538a25152a3dc44f940b180060fccad88a892d4a1ed40d68a1a80c7015c03d954480af000c02c800f0ea63cc4408805700c600fc0ae80b1260e1baa058c75300ae01ec04383f3009602c4072802d0a2e38ca058c75300f61be2031c00300b201ec04383f3001e1d4c24885490a861bac37e87a504aa2d5202bc7531e62204402b8063167601ec04383f30ea61be49e580b080c71d4c7988811010e0fcc03140b18a822d5202bc7531e62202402c807b0152021c1f9800f0f3a015c99d8f311022018e6fc83e880af000c3758f3110220edc1f9804b260e170c6fc808f0baa17340bd803f09ca18cc2aa84fd00ae58941f4800500c62a7411289f280c713f42798da306d6018a02cc07b0ea6012c058933b2442032c5939495019e0162065c07b0ea602c499d922101ea032c27a90cf019f1b240f2930a819702c43a98f13091e2bf2058c07b01ea1d4c37d804b016240641448193005a039478e8cc68173286c0b08a028163000c03d80f50152021c007930b23ae10e454480b10f66264445e92691506286c4f4958d140502c65128a9513e61ecc4c888bd130e49a4506407b810e0fcc025871f016201ec09d879103f643bc80c8b4a80f702c438180a9010e003c0258a750196001405c8a710aea01ea065c00301623aa438180a9010e003c0658a890156042c0258a750172289454a8a9d019e01ec3d991330b0215f42bd8991087a22f4a628a0d06da3dba067ca610ade01ea065c0b10e0602a404383f3000a55444c88bed25e22a2a05fc5a10b4a173492440b999324bc205bc0a9151502c600287030152021c54583f3156226445f682cd0be1016602c8c8f007d021e043800481531d4c40a871b1a2a02a44bf8bbe8153205498480a90a6a1d4c09983af04b2505a054c71b102a1d4c3f4897f2239021e007804b14ea28c4263807301032a145338a830cd2139a03dca9d16162a52039c4c7103a1d4c3d38f1f290612fa038c66b0cda201202fc8ab1066414c907404f800651bc26c8a38801f017c027836100be013c3a9871926761be400780711dc21a5c36a82cd043901c63a987190df2012c921854b1841018e09a848880bf018c3a987990ea61c6437c804b009e01c436a86bd00bd01c638c86931faa3b8202fc05f0009018e03187530e321be4027804b0a962ec4921965480a32c9c99d823b007e3cc402840638ea6013c031881106c21d4c03188112eba1c6437c804f031e1a4c34b8fe10da60c6cac140638e321d4c4a784c7000a1be4027804b1e62196c11d82870512490c9f780630da63b82031d3d70f4a1b5402fc7b300a712b44c7405189fa1524b2e85ca809f1c64ad2404d8e3236da019d49529ad0086001844a8023000c51e8fff174628e2005c5db209900165448003809a014c25480050006004402f800b151a206c9388c0b09c1002e026800328c22a2c0278a75000a002c02f89e70066008450d83cf0ff226d46368050809f012c0018a8d009a00140058011150e4ff450d804f0c2250d493497130a021cec41e88a2809f000c002800b00be279c167804f24d1017e02f8a848067017c54280050006173c4f38926804318f402f804d000a000c1978a8500422a3440d84db17ce018a010c0030c7a1fc40108b5b011e002c50d8005009a017c54289e700e600442e7928f13d227341898f7b119626d4466897d00a612a40438c2b026e0f3c5438a831d4a) (ReplayFast.packedGroup 6 0x67c7e0417d803e05f400196cb0f6d05f600f80030f6e263c56e8b9f13223acc06f8773024a191432389cd026b280c5188cc301220f140b09351026a512a0add7750b850496068801f032602840c5817703263acc11d80df065e1c6c0b79454814302840e781110ba2420c9f940d1951a0014068817d003e000c3db898f173e034e43b833881a3064c0be8125003e4c2438d87ed02b60ebc702825904c6038c2d2859d016e03440698af90f1608a4ad3417d82fa2a340028193003e000c5de80390e7615120bec125003e1c6c3f69453000a2a3400187b7131e2e7c0b480390e7613bc57e416982de0744097c1c701fe5112092c01f151a037c09281931c4218c488c8259000a000c5de80390e76505a092c16901be44643f38ad9025e04942d290430c160014546817b90ee48fa0b4c0df1d65056e09781250b4a410c0e840e78de608ecaf040e3a0861bfa050d069022101262d08049025e0e749af83548093250c169802906a9007e518801f07360d1400f911d0c5e0124a638a67064a007c1b58005223a18bc0db80a1297e0e6c2d385050aea1eec4cd884d07f2263c6348add132223545418a1b150e0a8c11f918906a2039c03840a1803e44743178049000a531c1cd832510ee11c406f833b0e4e18bc0b7811103a2056ca2286f88093007c88e839b000a0c9402481210141012600f911d009252fc31781b707360dac0028325068a14145438a3100bf1eec4cd884d131e2b744c888d512a20fe41fd829d054629144e68a83143607740b48d0910a602441a7818700bd012623880df0ee6007c1cd836b000a0c940718a8d10ee55444c8898f133623545cf8add109a3c2c60b81dd1462286c32391ed1ef638bca258049026b16fc56440e388e2037c00f911d073618bc1b58005064a05bc08881d102b6038c197822b069a1eda083c22b0491007e00f827d020d02863dd80a1131d041e00f8005059a01bcb1880a195ba325203dd6fb0b4900e69238a66803f001419280391c4237f400f94bf00f6020c19480570f76263c56e82cd03ba1dfc0e48e6e80f701ec1928039000a37f400f94bf0f76263c56e863102fa0074710872908e2064c1669269020e02840ee84050392023c1689417294e239c12b82230efd028605b80a70b460b4455e407b800a0c9401c8dfd003e52fc3dd898f15ba0074710872903fa165cab982cd026a0bb44e982e7093601ec175877e803f00e471084711bfa18bc3188193000a0c9406f832701060ca400f82cd067a53142e8846d02f602845fc433d90ee0cee3dd898f173e0ce45464327807218c40be847101be38840c98005064a0b34934817b020e0fac5468a1b1f621eec31e898f02c62b74047840482f7511478c941709fa587a09ac005064a1eec4c78add059a3252084cac91c3500e619d8039298e03f483f87ed0e06001419d843d066641fc3f69249086a410c16683468073169c4a1808520fe0c9c16683350b4a10d40a8948b007205ec084813486771fb4238871b01bd0ce69038a66866b02dc2d04333950644cc54243278fda250c92480850b490bce07a876309e9088e03d8e470445054687f8151199d06de39083d1036e0e6c88e82f3064e11e2197d445286d0ca61d58b3c864b0014190c31114610c7e3d980e481df03bcb5280e4863719a439f8b948633052c97d42619b5209842348e212a490c4e1e08454861f00bc71085a1025e1fb2186c5cd08350a1622c8946835f064c0acc943050e0a1205fc193076e1fc405f87f90c7a04440e781592abe169428c9043177e41fa05fc19301e65bdc1ed80bf016e16841669083039e152c0e840bf832605dc08881cf035e03e4166827917f64d7c05f422182f2044210fc21f04421b8400e430b991a095417a4309837a37ea183d2690d2e095422d9582860b0744088815b1b9d071e07c82ef1e36071a17fcabb0df10bc6564886327a221cc04d42ef82e21be2174c3d50e92076458942e5998e3dac6888c7485ab3b540ca42c7807a05bca0281d10222056c14d4195846e5794b7b81952d710afe72d86a50d46076445442bda5ca1fd487d87f6856f0aec1c982372e290ad691082b30eca5bdc01f8173014203fc0b142b38df20a1e0b88afc811b1d14291403d8eca0a1a01dc08d007600f2158c6f9279605bc01742ad973e3ecc7128ac4853f19fc343866d049e58f2132c0190dc2393c1328228853700fca2f8eae8533156c3c142938dea13f426240f78c9603da147cd3700090a260b7811081830ea4060428782f21be201ec6e1058200f42b18be309e10a1607c81d0822b0b64190811485071c0c6b7400b8db6002a13cc1c7039d09de24d843a806304cc35e8fdb0062321a0fbc013062607da13ace2b298909be34986910a4a07ec01491f881af116c060817501ad045e361875d03c20adc35b87a5022e1a42136c2fd26aa026a134c1d32e75099e230869084c31b0c758425f833a097a103c5cd08ce374497f8ef31bfa2f94016820684bf06440174177831605dc01f425b8fd21f9c0c88bbe84ab0444b0081d084a73f0442b4249869e0d5c20980e9158909060d8930a801b06c40f286fb0e020034393854b03e9075624288ff120620d40ea8842847b04842e682d328a60d5439485468467263c3378c6916ca1a9a117c0990e6d03be188830d01dd08163d98991175a)) (q (ReplayFast.packedGroup 6 0x263c5cf8c85150e2a343a2873b1506002452b8a312b160f1455883111322265c4c7890915ba01b407181c90d7605ec23a8a4527da1dd405440e38c3a0772054cbad12a212a48a38ce71b421eb4478889b015101b6558899b109a263c6348add13222eb44a88311078a1d143a18a571882299c5a9806d055a217c07141f586da438c67841e18ade185cbc741df973e2b741e481d083ab46ac0e8d16d2895071e3208fb0836f289c15790230682283a0cbc8070b7e19c441c80970a4d05ee24a86ba80db023444986490e8a217c3f987b3133621344cb897d13222eb44a8917f168601b442f8913168605ec22882050d0e19fc33681968353144c28a8d24832f2e644d582a3035101b63d9899112a222f418e898f173e2eb42b687450e861db4046885f094e01b4032844683131b0cba541878ab614543c1418586223852000c675087a110483c8673033200040c4826c82fb15bc7e6417b8aba493c3c1415f889e48ec25c93d30ab6188a0adc64b013230ba071c56d22fe18145a18da111e2339a054c2f9125e265479781eb00ad01de4789188801300240024033a5221d8c09a8b27267600ca00fcdc91b510026518801f00ee280c00180090152038c23380c502b61c8483c8ec903321ed44c88997117a30146788a1f1442453c4ee415b9a2636743958e2104c626f209ac7630df603d417990cf0d860902074c54929ad038e03b800f0152007c50185a70006286c5228a8706da1ed482c8991132e263c4cd88bd11aa258456e884d05b6017c0718a850b7e0d140ee91dd2d9a368439f8569057d038e0048077001e2a1c00f80a91406000c33a869b14360db41a2865703b902a600f807700060024054944d018a1c84764846720f206643da8997180a2a1c4f4952922a1034e6af8e2101c502a603b801f00060024054944d1406038c06980871f21038e39080e281a71c842d38e210c5e08dc10597311daa11840fa40a98e422bf42308de50ec636a4a8640779462034c054800900ee007c0748a272af21b543d98991117a161c67840e9803e00240018a1b06da0d2c3da86d5132222f42c382da81a703a405480770ee6034c00f8003151a2a143da8991131e266c42388bd173e2b7442690f107924b7c01b88b9026a0f14ae8815f23ba0aa2074c0a9001201dc395801f0006064c071c7ed28a611a42a640d3803e000c004807717aa066405480d3166a286a069c0090d7a1cac63540a9803e280a03bc00901be217202fc0e9077900ae1dd90d0801300140048a82800f06144188007106a0a944b68cff0efa089438b40099462002400f802b000602a450185a70f6a26444c788bd11aa2b7450d8a85068a07741b68cf104ba19a41a7942f03ae414c7e088ae80572a0c00f800901525e5c03b802b2f16582c2d385750f5a003c0018a031462286c5338345150e0db45c487b501a629144c8805f12a2056a03bc01f001202a4bcb869b0006280c01580410f6a26444c7899b15ba213403b40d3a3b22e5c49d4077917a28c450d81dd08a624bc1b6898723da19ac165402b8ec6169c0cb9533282e1c04015854903e9019e985876303be015c3594009800a02a406980090b9a3acc11e88011b1500265418a3101a602a403385d11d660b4c58680771c4218c43f182370012038c59d849707e1019e054944d003e000c0bd8a03148a1ed44c8898f15ba265c4b085a7150e22f44a8831d139a2a143278669063616fc0ad892f00ce0f0c04996ee80cf15f4334886321ca3f04033922882f702a4069801f000651343da898f15ba1d8c57e849b178a529c02b81258392078417e808f2915034e00281250152007c00180d30f6e26442d38a8314ce05f43db898f18d2169c53385750b6611d45ba817b0ec64c2c677800c82131edc4cb8961132216fc8c4857d03aa04220beca850cd24b120bdcafd1cbe0a1427e8b3a824b0494002415b8e0e343a092ca31003e000c05487b5131e31a456e899101a6280c2d38a8314ce29142ba8f411d2a34c47f5845308ea11ec5428097106a0c4c2c140d3803e000c05487b5131e169c5418a670aea034c54286691aa5034e054863d1baa02a400f863d00061ed44c78add126a072472f8afd2616126459d40a9951a001400f8003177a007c054812501a6056c78580030c7a376c5188a831436280c43b8a850cd21ed44c888d5125e17ccabd40d3803e000c09287b7131e2e7c069815b803e000c3db8991024a263c5cf88d503263c2c31e8a031462286c0e783bf12cd04965468125000905163fa873b0a8d049605481250242173475980df0e360c3c6af878b0f1e051457e4125824a007c00187b7131e2e7c19c803904fe1fcc63489912d5205ec2ba8e970632114c608803712e63acc06f877302b61d2a0bdcc711459056e334849c824b064c75980df0e361fb40b4945281532a3400280a9024a007c00190b9000628c45418a1b140621dc1b687b51322263c4cd88d5173e21341a8835f07f603ac2f9827311e224ba068d04304a902a600f80d10326028431e8125051e21dc0ad80e50162286c1b6905716b226d405488bf1d0224ea0adc01f024a03440c980a10c7a05ea092ca8d000a3acc06f871b024a034400f800302fa17440ad8c270e764cec2a2807682b7174431e86450c8e056c5418a03150a1ed433482e91322263c6b28d5310c6) (ReplayFast.packedGroup 6 0x23c25485a90b9a04845df80a51c4218c43ef82bb1a9e5bf402080a724223a643238a1b21922a0c5428ac511e20422053c6cf02a902960038121177e17344a187ed1ba200a4381843d06aa029419940a1859a001c1cb81af051e1edc4c78b9f011e012401c873b1f9e2bf42478cee8093173402486311a9e2bf2047c1eb000e030c34d80c9051e1edc4c78b9f014e023cbcb8a87016602fc0c9800701860284068818b269605dca50828d22e902ce14787b7131e2b745cf8991117a25441478e9925ca46ac431885f113a2a0c4e68a1b140633dc9b78b43084d023e00380c30192029c14787b7131e2e7c79e839715fa126c4e9808f0fbe16540a284970c7a5bdc2e590ff01f5023e00380c30192029c1cb828f0f6e266443d898f15ba2e7c4c8895101e6250c38180e3150e3a6457e849b07e64b9426b91ab10b22b14447808f184e1ceca538209039204a417e85a5087a2a0c0548091139902a6478867e811f042c31e85cb139a05b404780b302a1029e14787b7131e2e7c05b80a70152064c068c59d01a21682053c0b7000e0e5c0718039067207a439d83b71abe15142a38e570b3a16844a1810f24920da482181290ad610d4053816301cd038e0038397035d032600380c3003a0cac16687e503263884318862f057605fc0dc81230452165c35789d30f6602c64c78b9f015300e419c87f32c5d025e003832d090d01de783800680cb001c1f987cf00ca1c8c16e824f071d01b68c48ac510be23c4597826b0e45017e3dc898f18d207b44c88bad03c205f456e8919117a254449786670cd601c40d3870905b60b7c391868706ea162441c80b11106243c31f80c880a31edc4c78b9f21922b748d583cf1f622b4c7bd91bf011a025c2d680768063025c906402b9f62322c31e90cf022100265d68043160e3d42003c00500da003c5188031005601b45018003020e169c0048a57150a2a1c3db856f1322265c4c7899b23122eb445e88d512fa2b74634884d03c2097439080a9000e04dc1e181ed00be2bcc17d8a6714361be437d809300a22732054c06d0b4e15bc083802b14061c8c03281991eea163a003c06d0b4e00ac50185bf123215bc00181070cea1f3c0a7888d10c602a4458923502d633e400340a99106041c036802b1406169c1b5836d06fe41fc07688570c2213ac2fd4031820e01b405480311b3902a6518806d0b4e00ac50180030f6e26445d680e303c215bc4c78add117a041c34d86750fe21f3c54380a914ce47140b487b7131e2b744cb897d13222eb410689750edd05a60d494bd06fe3a82054c107005601b400487210ec603d484095831b5202a2018cd130e5600c2083c005005601b40048106829f16fc1ee892e820f169c0f38a030b4e295c0018abf150628c43db8991117a2eb40be831d08a619ac077c2190abe0b7a075c4dd125d00ae002800900da169c071802b001e1c8416682af0f6626444c78add132e242446a856f01ca28c45428a1b068a1dfc5438185037a1b6c0ec892f20f22914350843d2b060b1425986ff0ab2041a072c76301ea113437d81b1261610e4934402b95060b3400480e514ae28c403685a7001e15bc5438a1b068a0c443d98c8919c246244c8898f1336114422486690cda235456e884d030a3684015915906e20dbc42940e5859a01b400785a7001218445188a570ade185c3098a8714360d1418887b3231226444cb898f133619a4336866b11aa25f456e884d030a00ac1b5836f0fda3da4429870306ae22ac8bb822c81c7002452b402b805645041a880eb059502c65d68b07175a15bc2c5844908a63d44021406d800a2a3451880e3016201b43b98009051e1edc4c8898f14ae15bc56e8b9f051e280c1e293510fee24bc34f81de81c70014b6a806d01c631840778349055e1af4029c0530f69038e058806d0012001454683210ee628c452b8a830ade1edc1e28991131e24bc33481de81630774036871b001205a40fe818f01620a3c0728a8d14360db41a586d51c225d2c8118691208e06640dd845b029e0b6c0e188bb01c62e7c9b9418f801201b40ee816903fa1c6c0018a1b20661b54708974b20461a4482381bb08b6053c0e180e30c7a063c7d88a3c831f0024036871b03ba05a40fe8a1b20661b548118e1103765d2c348845b208e053c0e180e30c7a063c64b81b6831f000c7d8411785c2045c0c7422b8ea24fba0fec71b16c60abc3698f0302de560cb79912d03f905a6036871b02d201b438d812f045608f4aa28c18847b514c1b4823703fa1fb2115c71b025e088e143810c83bb07740024169832205a2071c0e3039e07f60ce802e83bb2a34004822303ba21dc52b81fd14610776518806d03ba000c3db898f173e0f1438d87f70ff21cec31e82ef267609e40ce82b08447077400187b713222354036871b0ea21bec115822310ee28c450d8bcf1405088e036871b040b1d4415941dd946200240ee82cd14ae21dc0fe41d1973e2b740e841fd95062a1418887b30cd20ba44c7943f173e2b748d591be83bb01b438d875102670bbc93440438ade2eb448c858d0086439a036c06d0009038e0c8828881bf1c843f38b8302661bec37c82591c5101b6518806d151a3f3c4c940a98e421bec37c89452b0641e2036c0df151a01b43908b6317063b1c3f38a030d860d2c50d8fc328a501b65468a31156e)))) (q (q (q (ReplayFast.packedGroup 6 0x5a5c01f4061851e0194548806100cf2a643348001000e205c3f8945d1c162f6455f406180c20002032c04900bf0a3c00080071406169c52b856f099e017a030c00709b602b493a88170ec6203c0638f210d9e00fc2a780671e2d017e5418a5700be299a024c00128ba001a00cc32d02ea01fc0704015819a1b3c24a818b040500065468049000e000405e832d074a02ac00a907f11de184400c87b313222eb4030825f225a06fc21e82f500ba164c52b40618f66263c5cf89e9062a0b3450d962f0c82078a00cc8ef000e0e9483f872100ee06f416692691f9641e4ac1845f157a2ea40fd8e0d0aa6373c0864001950e00540008065051e00640248061036901a6003836b177e0b6c232859080cb1c8400380a104be06440584061800e019409386db00c10196052974b0f6e1b0c4c78b9f01f5006600080150326001c03c907f177e11a40b78dd680032a1c14780150e4201a400c9033140627a450d815d0f6a3a640798991132e263c1378961173e2b748d5885f10c6210c42c88db1202221400084a90d822a14a948fcf05ee1352000ca570ade24bc00a80011489006614780150e4201a4024800714ae019409386db0032384434880c101ae10f422d907f2cba18445e38a6680cb280c0348a57051e005452287b51322263c93f8e99173e2b7497291ab158a218c421888111ba00040c480fa800321cc5d681e1117a15bc390834901e60194308814f0086162c320800080d301a40248015000e1c8410d8f39131e2e7c01c83390e761fcc37d894520f211a45df85472c5d01a603c801480c3097c03d4049950e01ac0368f250f6e263c5cf80150e42012416692692e320bba024c015000e01ac1d2907f0c221c84024806d1e4a1edc4c78b9f132e25846028991175a27344f48a5725ca15bc74c8c8919c210f4030806920f206640478b4d148a0b147918b8508820a840e58ae2811f50845428fcf03e62e9472d82a107ae1112035c04900da40cc79287b7132222f400a80070e4201ac047825f0322286c058c19502f2082a047d07f01420dac1b2406b802a1c84024806d20663c944e68a0314ae286c035856f255a03ca024c01511de01b40248f39131e31a481989cd14ce286c04a920d01c501260368f25002a001c11a872114060d2c3da8a1b131e0e5c06987ed173e012439d8e210fea1fdc04382370c7a0edca5086ab2ab60da2036c01500da49a400383a529da06f403c8ff3201501ee060907e80f31c840038ec904c2030a036c28f1406273400a8721000e1ed44c88997131e2eb445e8961173e2b749728af100da03ec5428fcf056e02940798e5b1d3216fc3088e2110c6295c583883880db1c8400386c304c2408c48b8a56802b005454340258cd217248c491eb0ae20bc200aca83000e01ec01280bd002a02ac50d8a45002e0c544f4806d0f66295c4c78b9f01f62b4c3f2873b0c2201e42b7923a80db001c79e80c316ae1f92012c01500f602ac14780178f6a26444c78b9f15ba286c00b91ab079e2b4c2d48244802f58bc5338641016100565438a8300da005403d87b5131e2e7c4c888bd069202ac00383f30f9e27a41668a03034a005c3a18c2d1ac21c1c46f40178f6a263c5cf92e515ba265c602897d1322254400383f30f9e2bc40d28b9d10be48d408d88db071e092c5a1802503f21e0c7b384b1002d005600a806d859a0a3a018c17701cd005616687b5131e2e7c9728add00f6280c578801514ce259456280a5131e31a44c8803111e24b1200aca03000e086c3da899114ae199c4c78add173e2bc497287cf002a1fd405287b5131e2b745cf8af125ca264445e8bad12a219140be81e10ade01b200ac997121226444a881eb01561d0c7e7808d10be1f84499902110a229141a1801524764f4c597861302bd01ee543807b1e4a1ed44c7808f0192569a068d269081e05c424d805704ee134c02a40c995ba2e7c4e68a1b01f610fc9b78ad314ce072439d817b0177015c207408f859a01ec06480bb01c619040478a6681770b3405d807b01931ecc4c888bd1506295c4e68a03027227a205dc0e3059a01ec79c898f18d2023c059c0bb1399023e00382cd00f6012402b80c302ce2bf203dca8700f60324059808f0f66263c5cf80ed01a103fe7e4936f1ef60f3c27140fb94363f2454240ed8c82286c5338fc915a603b4542407b80f6023c06487b3131e2e7c07d83b481930b34059c07b051e032405980b0819b14ac0b280cd21fe4f640b8810c81670a3c3db8991117a02cc52b40fba4221fd4076c73b1d09032603d8a5701920292073c221039e03fc01f40c9851e1edc4c888bd016715bc1478a83139a280c5988d570abe2afa047c7b3131e2e7c04780b301922a1c068ca1b15a61cec39e8a8500f3001c03c81328193001c04783a500f61ecc06486110fca1fb43818343066503264c88bad1992295a059c2cd011f01ec04780a5016502fe0b88213087502960508007033a064456c802f046e0b52050c007072e0562047ca57140627342b783432ce901ee05281930142023c03d80b3851e02c65438a8300a2286a052c0a1011e029464880b080f7001c1d28943010a01ea058c00700de00e419c873b0fe6484436780790fca1be4318862f2732048c934859705910296050828f014a029e05887b6814b001c79e80a1051e1edc4c78b9f150e) (ReplayFast.packedGroup 6 0x2a72066c0011555032e0008a4e8193000453840c7800218ea061c0011529030600089f2815b0004512404b80962a0a02fc3890faa094491a404b80362a140008a8b00be280c0258581015a2a1a02fc00f00d603045018a8d0f6a265c4b0898f173e2644334895117da02a456e806500bd030600d8a84816316bc70d40ad8cd21ed44c88bed116e25443828d831e8e304c3ea8f33033e047c129883681531c443ea824f0d0102863da898f173e265c4b0899101420df46c840a197da32743348b190f560f3c90b401b9506006c50185a70fe21a6c025858101421dcc3da8991132e263c4a88bed12fa2b7403594d90e0a01dc8538c4910ae214c47d8ef10ec60b4c05481eb00d902a64f481a522c638c48ac84a90082015c35a8bc516ea0792052c1252615028600d800f150d023e3ac881d1eb5006e00d8a8c80db01b4392877c80db216c4b98e9d10aa39c43a7401b9506012c501801b00da01ac04785810e0a360c3da8991132e263c5f6897d173e2b743ea838b214e1c14a6c81eb2a0243743c187450e86087411888b4811f2a0c501801b00d61ed44c88bed214e2544036804b0b021c146c1808f106e1f52036c01b140601ac5418d830f6a01dc30d8991132e263c5f6897d173e2b748538aed00d901ee15e878080ef1c2c30c8d6e80372a3400d8045940601ac01dc7b70073211c01c400790ee1edc4c88847008e001a01cca31078a0932018c7030ea21bec37c80230d8e4f5c9e440238df6128c3d182810585006e54180310046280c0358a8700961b241608039098201ec3da8d6f132218445f6801b1de100e63db899117da011c01c87d50fa622dc4c78add173e265c484895100961604533883702c2144401d8a4500ee46843d684751b56011201dc6c90076273404a8a1305f9025e0b88700808b1ed44c88951131e31a456e8b9f16a6304456282e3015100c65418045150d006e10280310e3a3aa41ed823b0035011681980231406012c2c0806b00720112047d1a913d101163db899117da1f543e988b712a201147b389e8808b144441b40398e061d441598a1a8047008c08e8aa480471edc000806b0046280c4c8898f108e2fb45cf8045011e1b2406785f10e061d443d0803922ca4f5c37c403980720ce43f9958a811f3a7c51b404580d6008c54382c10d9226445f6869b008a459403d8ef10ea2167a03dc70305c901164c78a6718d22e7c2ba8641248e30445a98ed719b1008e5418a8d1406008c03589e91ade186c3da89910c322fb445b885315da263c56e8b9f132e301448c88bd034a458c13887ad22b22bc416f8ac5008a19148d78c268047280c04780230d361ed44238a810f6a263c56e8b9f13be058403d40238002023c50195f314761ed4065899113360d244a888bd123221340118097000228ec0cd92ce8047008c28985150a121a0c16f87ad0cda19ac8d285fb1106011441c40978f6a264445e8fbf07020b6a047ca030d360fcc3da898f173e2b74035816113d201ee38887b513222fb4624870f10b622e4155885715da263c56e8b9f132e30140d281f3246a2bc40e587d1158a3f04322853880d3360c38287b513222fb43ea811f131e2e7c972899712fa3a6430c808f15da01ec1e48068811f360c30c87b5131e2e7c9728add132e25f44c889190e0a093c1258d170efa1eb433591ab00d2218c48688f1113a13b479782f905fa1fcc7b0407b8f6a263c56e8b9f13222544576838d11360f3c9b7916d085a076a03cc3cf03a901de08f86811e66093c310406da3564b94034cac5011a30b486e40678ade053a025c04b000900ee033803a80970a3c52b8a8314061edc4c88bad17da22f403588b700961eb4336806880d7000454540698cd60f4c077406785820cdc13240658716416c5f8406181f23aa4097405f8cd22c6457887aa80971ee44c886670f6626445f688b712a22c1491588531f8a4622006c00d0f6501263db898f18d22e7c5a98182807f1edc006ccad132100260b88276800f36e45084001800a002400084c3000d0026002805f0096017c0038bf300be0124030800700be208c147800d150627a45338a0314ae1ed40d28991131e09ec45e866718d219ac16d800f0e3607b41b58a8d007e1fbc32083490c220022030c05f00c2001c411800d0e3639fcad3404b800e208c0068b8326123f0c5df403fab4e0036003800d1046012c01f86d51d8d012e0038823074a30945e9403f800e00345f98007001a208c38d825b007e003400382a714ae55740254061898e001a01fc03f0019012600388230091012e147927e8093096c3998c4d04be32ba01fc00710461d4438d8f5a803703e4b5c400d800a000602f803f000e000440b932f0286169c02481fb025a025c03287f117b2006c1d280291fae0c0c5b786110e4200343dc804b13222eb406e80eb0b1610f481c8342807f001c000805f02864cbc2d3832b00c207ec003800100be4cbc40b8b6f065605041f083e3007e0f7c1d281312e1e3c5c579880880c3001c5b7932f0276054a02fca870002017c0038065051e018450188170b4e1edc4c88997131e258463488bd150a299c2df86a7170601a452240658002133c00340618002017c00388170ec6037a02fc0650002280c0308115000e517402f8067152101960008061001b001c26d9275102e169c3b18f21001a)) (q (ReplayFast.packedGroup 6 0x280c2d3803507e600fc147804d0f6e26444c78bad17da24640238c69189204148538a1b14ce29142ba8077004e214c488887f0126007c52b91df0c2a322402191a5088218fc276401f8d36299c2d387b7131e31a403b809310a615d456e899712fa006c3f8801f13d201b4123820d12e901b63818134803f1fc434d81eb003e1c0c036404d806a0a3c00d80371406169c3db8991175a2fb445e8919008e312408290a71436022c03b8a5710a6477c2b7861510fe46943e984e90f5100fe01b8a030b4e1fc401c803509520a3c00d8675018a090c5ec87b713222eb45f6803f1892429c5338a57042a201c30a858b004e10ac707403f995a297201bc28f140600fc01c87b7133221ec4c78add173e264445e8bed006a006c54683f3006e2a1c4e68a67214e4b9457889651d362164562888f009a2bb458b8a570e16489c06287d300ba02dc9454037807e00e43db898f15ba2e7c4cb890912fa264445e8bed006a006c54680ab006e2a1c4f48a67214e4b945788ac312ca21645628871009a2bb452b870b018a1f4c52285110a1a061c25c81f103de0b7c9a082fc806f00fc01c87b71322263c56e8b9f132e25f45f68a8d07e607ac03d8a87148a299c85392e515e225940328037158a22e4576821d0e160a6203dc03f00721edc4c78b9f13222fb401a801b151a031452b8a8714ce013497282ac807f0a3c50187b7021e00d400d807b20662a341f98991131e26645f688bd173e2b7443d8111020a429c5228a1b139a27a49728af1158604240868a57009a00fc1bb4111806a006c03d86c12102125435c8291255d043e03d9033151a1edc01a801b1322263c5f688bd173e2b7408290a725ca2bc45618a1b0212022c52b804d011a0af43fa8d610c7a1c0c15a4107a576295a03dc28f14062a3408387b7006a006c1f98991132e263c5f688bd008e25f45cf8add020a429c9728af1139a3a6c08492e503d62b0c03d8a1b14ae043657e817114f1041e54687b7006a006c1f98991132e263c5f688bd008e25f45cf8add020a07ac5788161158601ec08341099d3201dc57741079436022c52b407ba14e01ea082c039150d03ae0e98991131e0bdc4978add0e7e08bc17e4099a31e08cc3dc40938c8602647a0407b842a0134046807a808b15bc022404da14e376201ac06b006a00e41f98f0f009a280c5428a8713d254a44e687b5031a0684ae88991132e263c0328bed12c22b7417e80930122238c6aa8e5b0cde20e442b870b0fa614346b0404d806a3c3c0258675007207ac02685a714062a1454389cd0f6a01dc4c88997131e16fc0328bed117a258456e90a7012b216c42b8aed112e01840d58b7f107101860eb8e5b05fa024c67f404d940600e454680351e1e01343db8991132e263c4b08b9f15ba31a47e78a85150e27345338e5b012a4b948d182fd1c6e1a8424e404d80722a340f580351e1e0fcc2d48fcf150a2a1c61387b5174a052c4c88997131e0f540328bed12fa2e7c853807b0e1601dc5e8403580d6013401c83f3020a01843f885a714062a1454389e92a521ed403b81a12ba206344c88997131e01942df897d180a258456e885b004e0bf44728903028e238c1ec82f70d5200d47418861090a12bc3c04061820a00e45468a031f9e2a1454389e92a52309c3da8ba503420bdc0a58997131e0f540328961173e1aa429d910900ee1932026c06b00c2280c2d3828f009600e40268a85150e1ed403b8991132e263c03285bf17da22f44b08c69214e215c0338a570116299c00586a71489019e30a900700cd022e2e882d301d618446b78703011503ae285893a8117071457e805d081a3792026c04d140501860358a0307e6018401c80d5151a0a3c19b81eb1f9e2a145438ba50f6a0f541db8991132e263c0328bed12fa2e7c853807b0a0a0e54112407b95da215403d406180722a34147808b00c203ac081c0d301f72e9406b408b851e00e45038a09211227da030c039151a3f3c0458a1a809b01ac02687b280730a3c01c404197da478c0204039801e00e2026c991008e286a022c6151a85010602089fc807f222c58b4039800a2a34022803901f60134081806b0ee6041c01f8a56809b03ec01c804d00c2040a026c03901f6040c07d80c505820132081c2e1128a3f82030c7510e320acc08b8fe0809b1af43a881088073001401c8a8c808303740238a14807300e452b8041150a280c0358a6718821edc4c78c69173e2d4c4c88bed25ea22f475c8eb503050106020803914ae01ac07d87730e3200fc159875702ee018411140419406040c0354039800a2a340838041140601ac51889e900724c42020c10700821edc0268a85148a299c10889e88137068c017404d809a03ea020ca03151a041c819806b143603ec02685a907e61dcc38c8a85148a27a4a9487b50342265c4c795d1180a25845cf8add07aa0f5c29d82fd171a21640f981f710ea066404d82d31bca0102083ca03020e01aa084c7190999041e07d81031b9203ec36a8ee082070ecc50d40eda7160f9459d8e4b01d903ee025800480030004b6340218002008207cc0011d9503ce000819a81df000415c40ed8002040a040c001010103ae00095fe81cf0004afa40e38002499206ac00101a9033e00080ce81c3000451d40b9800202e206fc00113ad03760008a6081af000455140d38002) (ReplayFast.packedGroup 6 0x7c02280070b4e006c3da8991131e2eb45f68039150a2a1c50d89cd148a295c854856f1aa619c42f44039803e006c02287b5131e2b744cb897d13222fb402480070b4e2a145438a1b139a291485480770b7e00ec6b784b70c362bb4a7782fb012200e201dc0010e060084043826724d1006e00f8045000e169c00d87b713222eb45f68919020e2a145438a1b139a295c854899d0e1615bc30f91df1216215c0ab814e8037012400f80070b4e1edc4c78add150a273400d8a67004209a44f4401b861a00ec00d4049803e011400385a70f6a26444cb898f17da258456e8a1b150a2a1c54189cd00ee42a43348d830c36354c576885700c23f0200fc06b003e0124029401f8096012402280070b4e00dc04387b513222eb45f6801f020e1c0c52b86150ade016a00fc045006e012c00385a7003e2a145438a450132299a025c045000e169c3da899117da01440008007008a1ed44c88bed0b4e017c01b832d00960132024c001008a001c2d387b513222eb45f6804900be06f452a898d0e061a5c21e92dd14ad017e50d8a87146232ec541404980021ed44c88bed000e169c02481bd14aa041c3818697087a001c2d38a570c2a4af2024c001008a01243da899117da0cc400385a7009a012c028d0cb020d01365418a850cd2463c533404b8002020c2e894c503662bcc07c40498002011400385a7013a118c77587b513222fb4b9280478c2a295a022c00f000d00e617c910305f500de05e8000804726445f6810680230df43ed40078072001c06980cd01ce011407d40078072008cb43802300720204011803910ee00440038675174a00dc5104023951a00e400380cf0045011601c87b5131e2b743bf800118c2001a011c0010f6e26444c78bed173e26341e687030e76318437d86f90046538436993d6807300e45464043800205c4185404188c2499a01fc02d224205bca02402f80020e8401780c7037e000418382f4807300e43da401b8002119c7d2801b0a4100e64c78b9f00722e4a01dc0011f4a14a410340398002001c4c78add14361594a94936e8043000419581bd09a202148908308803f09d4000401b93c21844141400780d62a34003801b151e57ec5d287b72bf6287451989911336007c5f6884d004256b201bcba50f6a36f44c8899b003e2fb44268021a5b64b3c86d401f877e4c12003c021000e034c05680cd0186032433487b51322263c77d892e800f2a0c001802100362a7c5398a270cd21ed4a1f8991131e3074531895117da23544978add13ea02a42bc85750aee02c40eb8d0d1072224445793e516be304c381870f154a001c429836b0fae044c82e401b8042006c00f80368037006c010801f143e29ac52d815b079e1edc02881d1131d007e00d87b5131e2e7c4cb8961264a26444a8866917da02a45d68021003d00de50f81c714d5006e01080a7003500ce3db8adf087d006e00d8a1a803f299c52b8c41003d0086010806a804f0f3c5cf8add1e1245b460b802680432a0c5468a850f6e263c56e8b9f132e25842d48669264a2c6450d80212c5e009e8d5864c80430284542401b9506160400d837d150a1ed44c88bed193a263c56e8b9f132e25848d5846a80371ed44c88bed193a23545f887d50a2a18840898e2e8017000404194c7034606b4091400780020cac16082cf24d232940b88c8d0822087a001c2d900030014501806b0072002c00383830036000c02580010f6a26445f68acf0e06009c2d380410ec603d49108020804f2a3400d80030075001e01380390016006c001800700c62a945c88a26800f001c013c01b0006012c005838315fa2fc482c84610c2201742d240078fe2006c00180068043008499d80e91675002e00d8a308003001400d8003004e280c2d3800b006e00cc06980dd193e15bc4c8898f15ba31a412e800101922dcc0ff819710c500de005801b0006012c0138a030b4e00e401980d301ae327c00080c90aea02647e980eb01963b2406040018066002c0138a0300020db401b80ac8003006c0018a0320b2006c00180330016034c0138a03193e263c56e825d0b4e26442df88d5117a00dc056800101c607d46d081d712ad00ce542803f004e280c00583830036000c02586750b4e327c03b8bf11322265c4cd861b17da22f44be8961109a429c5678aed0066222c2df82db00860a948248401027a50ac0b5404391d2060201fc0271406002c1c1801b0006012c33a85a715622fc403289910c322fb4567805f2121002e00d8003004e280c2d3803901c228d451b87b500ee26440328bed214e215c00580671455002e00d80e100061ed44c880271406011c5088037004e280c00d80e1007228dc0018a350f6a26445f690a7131e2b744cb8961117a01942d385bf00ee012c33a8a2d0aea02640758a2913be025400589c2806f006c01c80b901d900d630c861b10a63da4b3b40339d8608e408c8aec804f0014546801b0006009c01d801b007203cc0814027803600e45038ccd174a282200dc01b0009007e0e68048803701ac01a83f3006e169c5018027051e00fc3db899117da011c624801b020a429c50d89cd008a007c52b401b806e280c1478027006a00fc3db8991008e2fb400d85a7143627340228a5700662bf43818dc914f2268c3e9836b0c2240ec149403f851e006c2d380c5139a011452b4027806e))) (q (q (ReplayFast.packedGroup 6 0x2fb401c8009005a1c0c7208074805b05bc016898f173e26445f682c700621be2004c47300120112012c00101061744a6394c50366149493484830742048c24d820302ea085a00ac001001a002c00380bd004a1ecc01c8014801b002c5468cb50f65002e0038325003a001c009800d001600cc0038303006a03c400082c10d9201dc754807f02ea0a5406d95cf176500d6005806d0067000400380bd00250036003800d00ca002e005802a805f0c44070402b8642001a013c84706220c7a012c31701bd002e035800b003b0034003400b8002002c3b981eb0aca005c5468001017a1ecc4c78b9f132e258448480ab150a2a0cb178a67148a0c8c9928e250a7e0ec200bc013000d002e003800b001b0c544f4400b80021dcc0038565002602f400587b313222fb40068a570002001c18185d1253e020ca6286110366410c3e9944512921c0c7f14013862e2732005c0010006002c2b281eb143616a405580bd0f6626444cb898f12a22fb44b08b9f15ba2a1452b8a83151a2914b1786691632469c346802508de0f3c0a481d70601002e0008a1b000e0c0c00587b3236a263c5cf8063003a0b3cb02800124d205c41608f15012e1be44a4810105161c740778791044d001e0358bc3000e009c4c640078002001c0158013006e1c0c2268016805700ac38187b7131e2e7c4c888d517da009c54680330fa2551a015c027009100a6000912107461b0c03a8088804f00d40038013004e169c025870301ca0002013c02b0f6e263c56e8b9f132e25f44c888d517da2a3401c80270e061f5450d8a8706f643247848ad326de3dec1e792d70292218c046889d110222b407f919315ed009e01580350f6e00e4546898f173e264446a8013000e286c0148027139900a6000832d089a0354546803306d600bc01481751fad00be000803d065a1134017802d007e05bc7eb8173053500ce50d8ad3079e1cec83b40278066009a01ac001006e004c0038f0507e61ed44c8899917da21ec01a803b0e0635bc3ea86110c3618644f48a1b148a0dec420888f1cd6000402e8083139a02d40a6403b800200ec01b8013000e3c1400bc0f50ec61bec00b81b1219e4c2a01dc0350f6a00ac01c40358002004c003803b1ade184401a80410d12169404291208083000401b8013000e00ec6b78611059e000402080011e0a169407e81672ae500d60098035000d00ee38180358002016c7158001225a278404d85a48057001c00986bd00a60b8480c822a8023186c008401b800201f404740138056006c01d802b001e004c01b87b51322265c4c78bed11aa31a40218a27147a2a5c5288a731b7a0dcc96d85750e22257c01a866b088611dc7f585ed0865010e015800f002600ec3da898f0ee621dc003869b173e2b749038079142d00ee01587b513222fb400380650ea226343818016805700ac01b804300ae00ec003804d0ec61ad427a9478809b00ac0308012808700ac3da899117da004c02880010076001c0158037002601f4021876301ea1bec02690cf2c5208048bc8410808707ac01587b5131e2b745cf801300862a343da90d90006001c34d8069143900ee00080370056001c05d8001000e1ed44c78add00760b3c933849b0149010e003869b154a01e4510403b8f6a263c56e8b9f0026001c34d8a8d1436436403c402b800e01cc3b98a8d01021ed200bc001059e1bec93381b1294d004e00987b513222fb402f802b0b4e004c00b401f800249a40b8804307460c1200bca8d1436007c00b40318e76184404f402b8002004c01b87b513222fb400380310e061f4c308802b000201f4a6380d0806300040038013006e02ec0008007002600dc018803b24d1011693480008077169c05f812b08e500c6000832b0b4e002c02d83a124d2126c05f80430b2a0152015d543001249a2009c0130056169c018402b8026001c2d386c90089004e2d38037000e00ec037802b00f61c0c7548067021600dc3dc8991175a266443d898f18d22b745f689510faa021c5138a9714c629444fa89d914e60dec38a8ce7002634bc09f8070810f1ee43b98081931e2b745cf80070d3601e450d407b807600dc003802b0ea21be437d90cf03621aea015c03b006e001c08e87b713222fb403b87030fa6184401b87b7131e2b745cf80070056286a03bc75105fd01be000875100da01bc75480850346506c19a406f82660002036c0010ea201f417f403b8076001a033d41b0001019600087510d922f14934403b80021d441679267294e2f140b886c903622d2a01bc001000e00ec3608f95000200dc003803b089a1c0c024403b807600dc00d40158fc2005201bc00100ca001c01b86c11dd60702032c03b006e01942d390cb00950196000803b006e02f42d38063009b1ed44c78c6915ba26445f68a1b150e42a403b90cb1ade186c05989cd14ce2bb4026406380de0002030c7b700732a3450d90d9150d00de01b80070f6e263c56e8b9f151a286c01c84951915016e01681ad058d014e84e8000809b18fca778b1e8077003c01d404b80461eda024cbc3131900ee00386c7007601163db899117da26343818a1b1336213443b80cf000e1d443d182971e5228c2018ca1b019e1edc4c88bed000e28c401892da8077000400380bd22ca00e650d89cd003f299c0198a8c800f01ac02280072831006e5e1805e800f) (ReplayFast.packedGroup 3 0x26445f689510012169c50d8a8715060004001870519da45c400886110c3203f421e829e801f005c000800b0012169c04e800d00d62a143d9898f18d22a0c4c88a4512a2265c4b090cb0cd22a1c53382d70d4d003600080830012001c18185d1298e531429292690742048c21a841102ea0064057820f07c2105a005c00f001300ac00e80010016003400480290899002600380130012007c035800b0f66003400383030072005200fc00b0f66263c5cf899117da01ac5468a1b079e3c2460b8a8714ce03dc52b40158002020c000807d00b6048c0d1801e8013001c009806b0002002c00a80070606003401287b31322)) (q (ReplayFast.packedGroup 2 0x1ecc1b5899105ea2eb4051400d8006558c003400b800e000c017800b01b201643828007000600bc4c68027134d000e00e806b000200242d38003008e00343d98991175a2fb43eb836b29da01748ef8a56801b01ac00580030012169c86580230f65000e010801700020024007801b03d60274006806b0f66) (ReplayFast.packedGroup 1 0x1400082cd000e000c0278003000e5a940018007005e00040058a55037a003400080090b4e185400383031b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h105 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z4054,Z981,Z981⟩,(R Z1613 u64 64),Z2306⟩,⟨⟨Z460,Z3443,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4139,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u117 Z1895 117),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2117,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3303,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4086,Z999,Z999⟩,Z1639,(R Z2351 u48 48)⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨Z1176,Z4162,Z1176,Z1176⟩,(R Z1795 u67 67),Z2610⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u70 Z1946 70),(R u117 Z2784 117)⟩,⟨⟨Z856,Z3873,Z856,Z856⟩,Z1518,(R (R Z2166 u105 105) u122 122),Z2906⟩⟩,⟨⟨⟨Z368,Z3327,Z368,Z368⟩,⟨Z1057,Z4103,Z1057,Z1057⟩,Z1695,Z2394⟩,⟨⟨Z557,Z3568,Z557,Z557⟩,Z1207,Z1829,Z2676⟩,⟨⟨(R u7 Z697 7),Z3752,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1423 u91 91),(R u71 Z1988 71),Z2813⟩,⟨⟨(R Z892 u66 66),Z4018,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u27 Z1539 27),Z2214,Z3097⟩⟩,⟨⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,(R Z2430 u112 112)⟩,⟨⟨Z579,Z3603,Z579,Z579⟩,(R (R Z1294 u25 25) u58 58),Z1848,Z2692⟩,⟨⟨(R u71 Z732 71),Z3789,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u89 Z1465 89),Z2038,Z2841⟩,⟨⟨Z931,Z4036,Z931,Z931⟩,Z1569,(R Z2270 u112 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3258 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z4059,Z986,Z986⟩,Z1623,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z469 u66 66),Z3469,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1148 71),(R (R Z4144 u48 48) u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1772 u3 3),Z2579⟩,⟨⟨(R Z632 u69 69),Z3656,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1378 27),(R u6 Z1915 6),Z2766⟩,⟨⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2135,Z2889⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3313 u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4090,Z1003,Z1003⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3515,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4166,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1799,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,(R u70 Z1951 70),(R u117 Z2788 117)⟩,⟨⟨(R Z866 u2 2),Z3877,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1523,Z2170,Z2910⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2399⟩,⟨⟨Z562,Z3574,Z562,Z562⟩,(R Z1214 u72 72),Z1834,Z2680⟩,⟨⟨(R u7 Z704 7),Z3763,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u71 Z1997 71),Z2824⟩,⟨⟨Z898,Z4022,Z898,Z898⟩,Z1544,(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z434,Z3390,Z434,Z434⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3614,Z596,Z596⟩,(R u89 Z1300 89),Z1852,Z2696⟩,⟨⟨Z751,Z3813,Z751,Z751⟩,(R Z1478 u125 125),(R (R Z2061 u72 72) u112 112),(R u117 Z2846 117)⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4040 u48 48) u112 112),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1581 u91 91),(R Z2275 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3263 u123 123) u125 125),Z141,Z141⟩,⟨Z990,Z4077,Z990,Z990⟩,Z1628,Z2329⟩,⟨⟨(R u27 Z477 27),Z3488,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1382 27),(R u6 Z1923 6),Z2771⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3859,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1508,(R Z2142 u58 58),Z2896⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1034 117),(R (R Z4094 u48 48) u112 112),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,Z1191,Z1812,Z2639⟩,⟨⟨(R u70 Z677 70),Z3724,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u7 Z1967 7),Z2793⟩,⟨⟨Z875,Z3881,Z875,Z875⟩,Z1529,Z2188,Z3052⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4112,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2419⟩,⟨⟨Z568,Z3579,Z568,Z568⟩,(R u121 (R u89 Z1252 89) 121),Z1838,Z2684⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u25 25) u61 61),(R u71 Z2003 71),(R u117 Z2833 117)⟩,⟨⟨Z905,Z4026,Z905,Z905⟩,Z1549,Z2253,Z3178⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3417,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1744 u66 66),(R u57 Z2503 57)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,Z1309,Z1880,(R u117 Z2729 117)⟩,⟨⟨Z768,Z3823,Z768,Z768⟩,Z1484,(R u57 Z2072 57),Z2857⟩,⟨⟨Z963,Z4045,Z963,Z963⟩,(R Z1586 u91 91),Z2283,Z3211⟩⟩⟩,⟨⟨⟨⟨Z187,Z3295,Z187,Z187⟩,⟨Z994,Z4081,Z994,Z994⟩,Z1635,Z2337⟩,⟨⟨(R u27 Z493 27),Z3498,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1168,Z4154,Z1168,Z1168⟩,Z1784,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3706,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1386,(R u70 Z1938 70),(R u117 Z2780 117)⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,Z1512,Z2158,Z2900⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1043 117),Z4099,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1679 65),(R Z2379 u112 112)⟩,⟨⟨(R Z553 u44 44),Z3550,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1198,(R (R Z1825 u44 44) u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3743,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,(R u7 Z1974 7),Z2805⟩,⟨⟨Z882,Z3885,Z882,Z882⟩,(R u27 Z1535 27),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3376,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u70 Z1091 70),Z4116,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2424⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,Z1269,Z1842,Z2688⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u89 Z1455 89),Z2017,Z2837⟩,⟨⟨(R u27 Z916 27),Z4031,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1558,Z2263,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z453,Z3433,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4134,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1749,Z2548⟩,⟨⟨Z616,Z3633,Z616,Z616⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u117 Z1886 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3827,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1488,(R u57 Z2080 57),Z2875⟩,⟨⟨(R Z977 u52 52),Z4050,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1609 u64 64),(R Z2300 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,(R (R Z4055 u48 48) u112 112),Z983,Z983⟩,Z1614,Z2311⟩,⟨⟨Z463,Z3445,Z463,Z463⟩,⟨(R u71 Z1142 71),(R (R Z4140 u48 48) u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R Z1900 u69 69),Z2753⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,Z2122,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3305,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4087,Z1000,Z1000⟩,Z1640,(R Z2353 u48 48)⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨Z1178,Z4163,Z1178,Z1178⟩,(R Z1796 u67 67),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u70 Z1947 70),(R u117 Z2785 117)⟩,⟨⟨Z858,Z3874,Z858,Z858⟩,Z1519,(R (R Z2167 u105 105) u122 122),Z2907⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4104,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2395⟩,⟨⟨Z558,Z3569,Z558,Z558⟩,(R Z1210 u72 72),Z1830,Z2677⟩,⟨⟨(R u7 Z700 7),Z3754,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u91 91),(R u71 Z1991 71),Z2814⟩,⟨⟨(R Z894 u66 66),Z4019,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u27 Z1540 27),(R (R Z2217 u105 105) u123 123),Z3098⟩⟩,⟨⟨⟨Z428,Z3385,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R Z2431 u112 112)⟩,⟨⟨Z580,Z3610,Z580,Z580⟩,(R Z1295 u58 58),Z1849,Z2693⟩,⟨⟨Z735,Z3791,Z735,Z735⟩,(R u89 Z1466 89),Z2043,(R u117 Z2843 117)⟩,⟨⟨Z937,Z4037,Z937,Z937⟩,Z1570,(R Z2271 u112 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3259 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,Z4060,Z987,Z987⟩,Z1624,(R Z2326 u125 125)⟩,⟨⟨(R Z471 u66 66),Z3470,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1150 71),(R (R Z4145 u48 48) u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,Z2580⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,(R u27 Z1379 27),(R u6 Z1918 6),Z2767⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R Z2138 u44 44) u58 58),Z2890⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3314 u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4091,Z1004,Z1004⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R Z1187 u8 8),Z4167,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1800,Z2626⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,Z1952,Z2790⟩,⟨⟨(R Z868 u2 2),Z3878,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1525,Z2181,Z2911⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3337,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4109,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,Z2401⟩,⟨⟨Z563,Z3575,Z563,Z563⟩,(R Z1215 u72 72),Z1835,Z2681⟩,⟨⟨(R u7 Z706 7),Z3773,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R u71 Z1999 71),(R Z2829 u53 53)⟩,⟨⟨(R u27 Z900 27),Z4023,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1545 27),(R (R Z2222 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z437,Z3410,Z437,Z437⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,(R Z1741 u66 66),(R u57 Z2496 57)⟩,⟨⟨Z599,Z3615,Z599,Z599⟩,(R u89 Z1301 89),Z1854,Z2697⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3816,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1481,(R (R Z2063 u72 72) u112 112),(R u117 Z2847 117)⟩,⟨⟨Z951,Z4041,Z951,Z951⟩,(R Z1582 u91 91),Z2276,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3291,Z161,Z161⟩,⟨Z991,Z4078,Z991,Z991⟩,Z1632,Z2334⟩,⟨⟨(R u27 Z480 27),Z3489,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),(R u6 Z1924 6),(R Z2776 u53 53)⟩,⟨⟨(R u65 Z830 65),Z3860,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R (R Z2143 u44 44) u58 58),Z2897⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4095,Z1035,Z1035⟩,Z1661,(R Z2376 u112 112)⟩,⟨⟨(R Z550 u44 44),Z3524,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1193,(R (R Z1820 u44 44) u52 52),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u7 Z1968 7),Z2794⟩,⟨⟨Z876,Z3882,Z876,Z876⟩,Z1530,(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4113,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1715 u2 2),Z2420⟩,⟨⟨Z569,Z3589,Z569,Z569⟩,(R u121 (R u89 Z1260 89) 121),Z1839,Z2685⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u61 61),(R u71 Z2004 71),(R u117 Z2834 117)⟩,⟨⟨(R u27 Z907 27),Z4028,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1550,Z2257,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u66 66),(R Z2511 u53 53)⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,Z1312,(R u117 Z1881 117),(R u117 Z2730 117)⟩,⟨⟨Z771,Z3824,Z771,Z771⟩,Z1485,(R u57 Z2074 57),Z2859⟩,⟨⟨(R Z973 u52 52),Z4046,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1587,Z2289,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3297,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z995,(R (R Z4082 u48 48) u112 112),Z995,Z995⟩,Z1636,Z2339⟩,⟨⟨(R Z496 u3 3),Z3500,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1170,Z4155,Z1170,Z1170⟩,Z1786,Z2594⟩,⟨⟨(R u6 Z650 6),Z3707,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1387,(R u70 Z1940 70),(R u117 Z2781 117)⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,Z1514,Z2161,Z2901⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1045 117),Z4100,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R (R Z1687 u105 105) u113 113),(R Z2381 u112 112)⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,Z1200,Z1826,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,(R u7 Z1976 7),Z2806⟩,⟨⟨Z884,Z3886,Z884,Z884⟩,Z1536,(R Z2196 u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3378,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u70 Z1093 70),Z4117,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2425⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,(R (R Z1291 u25 25) u58 58),Z1843,Z2689⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u89 Z1459 89),Z2023,Z2838⟩,⟨⟨(R Z921 u3 3),Z4032,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1562,Z2264,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z454,Z3437,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,Z2551⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z1889,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3828,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1490,(R u57 Z2081 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z978,Z4051,Z978,Z978⟩,(R Z1610 u64 64),(R Z2301 u61 61),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z984,Z4056,Z984,Z984⟩,Z1620,Z2317⟩,⟨⟨Z466,Z3446,Z466,Z466⟩,⟨(R u71 Z1144 71),(R (R Z4141 u48 48) u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1768 u3 3),(R Z2566 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3653,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1376 27),Z1905,Z2764⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,Z2124,Z2886⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3308,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3510,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1181,Z4164,Z1181,Z1181⟩,(R Z1797 u67 67),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,(R u70 Z1949 70),(R u117 Z2786 117)⟩,⟨⟨Z860,Z3875,Z860,Z860⟩,Z1520,(R (R Z2168 u105 105) u122 122),Z2908⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),(R (R Z4105 u48 48) u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1698,Z2396⟩,⟨⟨Z560,Z3570,Z560,Z560⟩,(R Z1212 u72 72),Z1831,Z2678⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),(R u71 Z1993 71),Z2815⟩,⟨⟨(R Z895 u66 66),Z4020,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u27 Z1541 27),(R (R Z2219 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4123,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,(R Z2432 u112 112)⟩,⟨⟨Z586,Z3611,Z586,Z586⟩,(R u89 Z1297 89),Z1850,Z2694⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,Z1468,Z2049,(R u117 Z2844 117)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4038,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1575,(R Z2272 u112 112),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3260 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z4061,Z988,Z988⟩,Z1626,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z472 u66 66),Z3471,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1152 71),(R (R Z4146 u48 48) u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,Z2583⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1380 27),(R u6 Z1920 6),Z2768⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R (R Z2140 u44 44) u58 58),Z2892⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3315 u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4092,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,(R Z1189 u8 8),Z1803,Z2627⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,Z1958,Z2791⟩,⟨⟨Z872,Z3879,Z872,Z872⟩,Z1526,Z2183,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4110,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R Z2404 u48 48)⟩,⟨⟨Z564,Z3577,Z564,Z564⟩,(R u121 (R u89 Z1249 89) 121),Z1836,Z2682⟩,⟨⟨Z709,Z3774,Z709,Z709⟩,(R Z1449 u25 25),(R u71 Z2000 71),(R Z2830 u53 53)⟩,⟨⟨Z902,(R (R Z4024 u48 48) u112 112),Z902,Z902⟩,(R u27 Z1546 27),Z2251,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z440,Z3412,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1742 u66 66),(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3616,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u89 Z1303 89),(R (R Z1875 u5 5) u53 53),Z2698⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3817,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1482,(R u57 Z2067 57),Z2849⟩,⟨⟨Z952,Z4042,Z952,Z952⟩,(R Z1583 u91 91),Z2278,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3292,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z992,Z4079,Z992,Z992⟩,Z1633,Z2335⟩,⟨⟨(R u27 Z484 27),Z3491,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,Z1780,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3690,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),(R u6 Z1925 6),(R Z2777 u53 53)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3861,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1510,Z2154,Z2898⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u117 Z1037 117),Z4096,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨(R Z551 u44 44),Z3545,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1194,(R (R Z1823 u44 44) u52 52),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,Z1417,(R u7 Z1971 7),Z2796⟩,⟨⟨Z878,Z3883,Z878,Z878⟩,Z1532,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3373,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1716 u2 2),Z2421⟩,⟨⟨Z571,Z3591,Z571,Z571⟩,(R u121 (R u89 Z1261 89) 121),Z1840,Z2686⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u25 25) u61 61),Z2005,(R u117 Z2835 117)⟩,⟨⟨Z911,Z4029,Z911,Z911⟩,(R u27 Z1552 27),Z2258,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z450,Z3427,Z450,Z450⟩,⟨(R u7 Z1122 7),(R (R Z4132 u48 48) u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2541⟩,⟨⟨Z612,Z3627,Z612,Z612⟩,(R Z1321 u122 122),Z1883,(R u117 Z2736 117)⟩,⟨⟨Z777,Z3825,Z777,Z777⟩,Z1486,(R u57 Z2076 57),Z2862⟩,⟨⟨(R Z975 u52 52),Z4047,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1589,(R Z2297 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3299,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z997,Z4083,Z997,Z997⟩,Z1637,Z2346⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,⟨Z1172,Z4156,Z1172,Z1172⟩,Z1789,Z2606⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1388,(R u70 Z1941 70),(R u117 Z2782 117)⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1516,(R (R Z2164 u105 105) u122 122),Z2902⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3324,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1048 117),Z4101,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1693,Z2382⟩,⟨⟨Z555,Z3564,Z555,Z555⟩,Z1202,Z1827,Z2674⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R u7 Z1977 7),Z2811⟩,⟨⟨Z886,Z4015,Z886,Z886⟩,Z1537,Z2201,Z3095⟩⟩,⟨⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2427⟩,⟨⟨Z577,Z3599,Z577,Z577⟩,(R (R Z1292 u25 25) u58 58),Z1846,Z2690⟩,⟨⟨(R u71 Z729 71),Z3786,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u89 Z1460 89),(R (R Z2033 u8 8) u48 48),Z2839⟩,⟨⟨Z925,Z4034,Z925,Z925⟩,Z1563,Z2265,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z457,Z3439,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2560⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u117 Z1890 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3829,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1491,(R u57 Z2083 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z979,Z4052,Z979,Z979⟩,(R Z1611 u64 64),(R Z2302 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3257,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z985,Z4057,Z985,Z985⟩,Z1622,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z468 u66 66),Z3467,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1146 71),(R (R Z4143 u48 48) u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1769 u3 3),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3654,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1377 27),(R u6 Z1912 6),Z2765⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,Z2126,Z2887⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3311 u112 112),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3512,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4165,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1798 u67 67),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1393,(R u70 Z1950 70),(R u117 Z2787 117)⟩,⟨⟨Z863,Z3876,Z863,Z863⟩,Z1522,(R Z2169 u122 122),Z2909⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z4106,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,Z2398⟩,⟨⟨Z561,Z3572,Z561,Z561⟩,(R Z1213 u72 72),Z1833,Z2679⟩,⟨⟨(R u7 Z703 7),Z3757,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u91 91),(R u71 Z1994 71),Z2823⟩,⟨⟨(R Z896 u66 66),Z4021,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1543,(R (R Z2220 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1103 70),(R (R Z4124 u48 48) u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R Z2433 u112 112)⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,(R u89 Z1298 89),Z1851,Z2695⟩,⟨⟨Z745,Z3810,Z745,Z745⟩,(R u89 Z1471 89),(R (R Z2059 u72 72) u112 112),(R u117 Z2845 117)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4039,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1576,(R Z2274 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3261 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z989,Z4062,Z989,Z989⟩,Z1627,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4147,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,Z2586⟩,⟨⟨(R u6 Z638 6),Z3665,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1381 27),(R u6 Z1921 6),Z2770⟩,⟨⟨(R u65 Z824 65),Z3858,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R (R Z2141 u44 44) u58 58),Z2893⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3316 u112 112),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1032,Z4093,Z1032,Z1032⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨Z529,Z3521,Z529,Z529⟩,Z1190,Z1806,Z2630⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R u7 Z1965 7),Z2792⟩,⟨⟨Z873,Z3880,Z873,Z873⟩,Z1528,Z2185,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3341,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,(R Z2406 u48 48)⟩,⟨⟨Z566,Z3578,Z566,Z566⟩,(R u121 (R u89 Z1251 89) 121),Z1837,Z2683⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u25 25) u61 61),(R u71 Z2002 71),(R Z2832 u53 53)⟩,⟨⟨(R u27 Z903 27),Z4025,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1547 27),Z2252,Z3158⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3415,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1743 u66 66),(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3617,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,Z1879,Z2699⟩,⟨⟨Z766,Z3818,Z766,Z766⟩,Z1483,(R u57 Z2070 57),Z2850⟩,⟨⟨Z957,Z4044,Z957,Z957⟩,(R Z1585 u91 91),Z2280,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3294,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z993,Z4080,Z993,Z993⟩,Z1634,Z2336⟩,⟨⟨(R u27 Z490 27),Z3495,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1163,Z4152,Z1163,Z1163⟩,Z1783,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),(R u70 Z1935 70),(R Z2778 u53 53)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3862,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1511,Z2156,Z2899⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3320,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u117 Z1039 117),Z4098,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨(R Z552 u44 44),Z3546,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1196,(R (R Z1824 u44 44) u52 52),(R Z2643 u113 113)⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,Z1418,(R u7 Z1973 7),Z2797⟩,⟨⟨Z880,Z3884,Z880,Z880⟩,Z1534,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),(R (R Z4115 u48 48) u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2422⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,(R (R u89 Z1263 89) u91 91),Z1841,Z2687⟩,⟨⟨(R u71 Z723 71),Z3782,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1454 u25 25) u61 61),Z2011,(R u117 Z2836 117)⟩,⟨⟨(R u27 Z913 27),Z4030,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1553 27),Z2259,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z451,Z3432,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4133,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,Z2547⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,(R u27 Z1339 27),(R u117 Z1884 117),(R u117 Z2742 117)⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3826,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1487,(R u57 Z2078 57),Z2863⟩,⟨⟨(R Z976 u52 52),Z4049,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1595,(R Z2299 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3301,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z998,Z4084,Z998,Z998⟩,Z1638,Z2348⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨Z1174,Z4157,Z1174,Z1174⟩,(R Z1794 u67 67),Z2607⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R u70 Z1944 70),(R u117 Z2783 117)⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1517,(R Z2165 u105 105),Z2903⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3325,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1051 u69 69),Z4102,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1694,Z2393⟩,⟨⟨Z556,Z3566,Z556,Z556⟩,Z1204,Z1828,Z2675⟩,⟨⟨(R u7 Z695 7),Z3750,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1422 u91 91),(R u7 Z1978 7),Z2812⟩,⟨⟨Z889,Z4016,Z889,Z889⟩,Z1538,Z2205,Z3096⟩⟩,⟨⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R Z2429 u112 112)⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,(R (R Z1293 u25 25) u58 58),Z1847,Z2691⟩,⟨⟨(R u71 Z730 71),Z3787,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R (R Z2035 u8 8) u48 48),Z2840⟩,⟨⟨Z928,Z4035,Z928,Z928⟩,Z1564,Z2269,Z3198⟩⟩,⟨⟨⟨Z459,Z3441,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,(R (R u27 Z1347 27) u59 59),(R u117 Z1892 117),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,Z1492,Z2086,(R Z2883 u64 64)⟩,⟨⟨Z980,Z4053,Z980,Z980⟩,(R Z1612 u64 64),Z2304,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
