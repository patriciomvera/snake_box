import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2472094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792364093) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 12080021509) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472861) (lf 68725987057741)) (node (node (lf 253959) (lf 3293455) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 589841) (lf 128104447402149) (lf 128104447402149)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 7822122132367603810436) (lf 3506491) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 1572936) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 4093878299) (lf 3440993) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 46734814781461) (lf 909359))) (node (node (node (lf 1597587) (lf 901214) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 12953575583) (lf 139103053766861)) (node (node (lf 1187857) (lf 3473689) (lf 1187857) (lf 1187857)) (node (lf 3959775267) (lf 16912449553) (lf 3959775267) (lf 3959775267)) (lf 4899528771) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3342661) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084346957107568115856) (lf 16912449608) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449731147) (lf 7449894955)) (node (node (lf 14832607389) (lf 3391851) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 990910679573102740) (lf 13577312605488510795824))) (node (node (node (lf 1122439) (lf 1157563659344281824) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728441) (lf 6510338139)) (node (node (lf 5570224147) (lf 3227943) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 102265856147496) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 1603340847750348836)) (node (node (lf 101715631349909) (lf 3440973) (lf 101715631349909) (lf 101715631349909)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (lf 1712209) (lf 8389500973)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (lf 33539064422427) (lf 136354006204568) (lf 141303419314353))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 16107044871) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 123160269373646)) (node (node (lf 46732801155093) (lf 3309873) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 123157382692916) (lf 4228259887) (lf 4228259887)) (lf 119860593524939) (lf 1612349146650951718)) (node (node (lf 10404224882845128286226) (lf 3473751) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524836) (lf 1008921229322190992) (lf 1135039063399366828)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 14967070875) (lf 25233924152)))) (node (node (node (node (lf 286727) (lf 1711436585126035516) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 1572869) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697964) (lf 105180088500219139439820828)) (node (node (lf 647215) (lf 3490067) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 14630469649) (lf 128104984289445) (lf 128104984289445)) (lf 97926681115943859833552900) (lf 123709890896033)) (node (node (lf 1237015) (lf 3211583) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 15302393956) (lf 62125695688745) (lf 62125695688745)) (lf 15906513101) (lf 1117024664621465828)) (node (node (lf 6241394717) (lf 3391845) (lf 6241394717) (lf 6241394717)) (lf 1405154423310975000) (lf 1531270608053633044) (lf 132507192058031))) (node (node (node (lf 73733) (lf 7382745150) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421881) (lf 123709890928797)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 6912811079) (lf 6913024035)) (node (node (lf 31338296188949) (lf 3375433) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 100949364644900102929465414) (lf 1630363545496010794)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 6375923735) (lf 141303419363565))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1572999) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 141300197695649) (lf 6510338079)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 1477224663142137864) (lf 130307497435301)) (node (node (lf 119309428072601) (lf 3211601) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538661720085) (lf 131956697071716) (lf 33538661720085) (lf 33538661720085)) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 14966579351) (lf 3408249) (lf 14966579351) (lf 14966579351)) (lf 32439015923739) (lf 52233044189211) (lf 8892402629997261095088))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 31338833174537) (lf 16912449543) (lf 31338833174537) (lf 31338833174537)) (lf 13356277955) (lf 1843297)) (node (node (lf 83418980840616371454885892) (lf 3424565) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 120407194837147) (lf 3391835) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 696403) (lf 1957999)) (node (node (lf 123708011454617) (lf 57349) (lf 123708011454617) (lf 123708011454617)) (lf 11658900734477227884572) (lf 53332555817045) (lf 141303956054201)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 14227767301) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 105181121531399715324264476)) (node (node (lf 1695889) (lf 3277077) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 15301640209) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 9445746397716005191888)) (node (node (lf 10256524826167014998022) (lf 3350935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124826914660876304) (lf 16913006716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8707854109071898132676) (lf 1117024664621449384)) (node (node (lf 10805813403) (lf 3539301) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 121510599237781) (lf 1080995317645164718))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 139271) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 139103053717661)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 102266259726498) (lf 119856968712216) (lf 102266259726498) (lf 102266259726498)) (lf 127007486173379) (lf 59930162520133)) (node (node (lf 10330428900450345598984) (lf 3490121) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840787) (lf 123159932829786) (lf 3959840787) (lf 3959840787)) (lf 16040730831) (lf 7584194661)) (node (node (lf 6375596059) (lf 3457393) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 188022797156374) (lf 132507192074417))) (node (node (node (lf 684626317392527492) (lf 3227907) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338443943) (lf 14228185172) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595480224) (lf 778331)) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 131952670539816) (lf 12685025453) (lf 12685025453)) (lf 6107553867) (lf 129757741613220)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 136354877866086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 53328528793625) (lf 3506553) (lf 53328528793625) (lf 53328528793625)) (lf 11584825526706189451290) (lf 12765570287955625001034) (lf 811091))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 11274616849) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1613893) (lf 1585320401457348688)) (node (node (lf 99516339626131) (lf 3178809) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 120407194820755) (lf 3178845) (lf 120407194820755) (lf 120407194820755)) (lf 12819161239) (lf 745555) (lf 7584211047)) (node (node (lf 1335331) (lf 139269) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 51133398294605) (lf 140754200232120)))) (node (node (node (node (lf 1204359) (lf 141304224653533) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 15033171973) (lf 55528894341157) (lf 55528894341157)) (lf 12953575611) (lf 123709890977949)) (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 16107044881) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 9445746397715736690848)) (node (node (lf 10671546515) (lf 3490115) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 15301640264) (lf 106114751766697) (lf 106114751766697)) (lf 6376005711) (lf 7315677259)) (node (node (lf 12684894365) (lf 3457383) (lf 12684894365) (lf 12684894365)) (lf 16711688377) (lf 990910679573102740) (lf 62129722499121))) (node (node (node (lf 73735) (lf 141303956250849) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 10201653272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 9298167940976811278492)) (node (node (lf 3422724115) (lf 3195173) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (lf 40136939708425) (lf 1603340847750594628)) (node (node (lf 101715094462613) (lf 3244363) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579237) (lf 136354072559706) (lf 31339638579237) (lf 31339638579237)) (lf 14966972615) (lf 8389501029)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 34638710399027) (lf 136903762026649) (lf 132507057856689))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 15301640199) (lf 15503515811) (lf 15503515811)) (lf 4765294659) (lf 778319)) (node (node (lf 46731190509587) (lf 3440941) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 12886376500) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 32437539397651) (lf 3539285) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (lf 123709085573325) (lf 139104396091565)) (node (node (lf 88521357631641) (lf 3375485) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 12482723857) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412128323) (lf 1585320401323032608)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 981886983818403986) (lf 3342685) (lf 981886983818403986) (lf 981886983818403986)) (lf 12349390998) (lf 6107586579) (lf 909415)) (node (node (lf 6644080675) (lf 10200743941) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 68725718605853) (lf 2072763))))) (node (node (node (node (node (lf 286725) (lf 208915598770268) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 68725987057693)) (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 1187912) (lf 128104984289447) (lf 128104984289447)) (lf 55531042086981) (lf 123709890961617)) (node (node (lf 7822230218758660702340) (lf 3522875) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 14228652116) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 6241361947) (lf 3490145) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 51132995510293) (lf 7449927759))) (node (node (node (lf 1597603) (lf 901182) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15436128358) (lf 125905424130211) (lf 125905424130211)) (lf 12819325103) (lf 139103053766813)) (node (node (lf 139273) (lf 3490073) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 16912621692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 6778806307)) (node (node (lf 18143619768329) (lf 3162439) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855234388183685070992) (lf 119860995244116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6375989319) (lf 6644391979)) (node (node (lf 8117414157133615939732) (lf 3441003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 6376022087) (lf 1657386792661942320))) (node (node (node (lf 1237127) (lf 1157563659344281792) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 12482723847) (lf 56628003266595) (lf 56628003266595)) (lf 106115557105825) (lf 6510338139)) (node (node (lf 3422773267) (lf 3309863) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12886278184) (lf 7315234853) (lf 7315234853)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 119307817394325) (lf 3440975) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538930286629) (lf 136354475212896) (lf 33538930286629) (lf 33538930286629)) (lf 62127843434573) (lf 68727060930661)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 136354476007576) (lf 132506789224625))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 16107233392) (lf 31338833174565) (lf 31338833174565)) (lf 6644359235) (lf 123160269373598)) (node (node (lf 46732801187861) (lf 3277107) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 119860459299010) (lf 13208364209366475784230)) (node (node (lf 10404368998033204142098) (lf 3490135) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524820) (lf 1080978823360118928) (lf 1080994217999302828)) (node (node (lf 123708011454623) (lf 3506557) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 14698504347) (lf 25233924152)))) (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1572997) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 105181121531399715726983196)) (node (node (lf 9961593105864873607174) (lf 3178773) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 14630920282) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 141302345474209)) (node (node (lf 17044108140563) (lf 3244351) (lf 17044108140563) (lf 17044108140563)) (node (lf 62125695672361) (lf 15436611686) (lf 62125695672361) (lf 62125695672361)) (lf 14832738501) (lf 1080992019110461608)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 1405189058262794264) (lf 12544200348022960848916) (lf 131957436235982))) (node (node (node (lf 172037) (lf 7382745150) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421873) (lf 139103322218701)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 95669055742114) (lf 12886147096) (lf 95669055742114) (lf 95669055742114)) (lf 6912794691) (lf 811075)) (node (node (lf 10330320810210796666888) (lf 3408201) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 131955623329876) (lf 3557187619) (lf 3557187619)) (lf 14027448523) (lf 1630362445313294378)) (node (node (lf 6375612447) (lf 3375473) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 188022797254726) (lf 132507192107217))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766243) (lf 589831) (lf 11342766243) (lf 11342766243)) (lf 7121298999747529801888) (lf 6510338127)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 129757943210180)) (node (node (lf 6789122479188201341064) (lf 3293521) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93089501971846011145191444) (lf 136354743648356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 14966841503) (lf 3424633) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 51133398278171) (lf 9445818464107209818288))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 31339370061861) (lf 16912539772) (lf 31339370061861) (lf 31339370061861)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 6241755211) (lf 130857454854342)) (node (node (lf 102814874558611) (lf 3440987) (lf 102814874558611) (lf 102814874558611)) (lf 12819308711) (lf 6107603027) (lf 7584211047)) (node (node (lf 7084274890716363292816) (lf 1105925) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 53332555817037) (lf 136904835801273)))) (node (node (node (node (lf 1204357) (lf 16980484317) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 14228168788) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 123709890978005)) (node (node (lf 1302663) (lf 3162391) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 954875284410613892) (lf 8302034753247350751392)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 14227767368) (lf 106114751783081) (lf 106114751783081)) (lf 1695823) (lf 7449976931)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 119311307415701) (lf 131407076245678))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 1187847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389089) (lf 9298167940976811344076)) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (lf 113263053914246) (lf 59930162520101)) (node (node (lf 10330428900450345582600) (lf 3539273) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11289668610479358230546) (lf 125358956118106) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 13893198023) (lf 8389533805)) (node (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 1540282755110715414) (lf 132507191877809))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503532199) (lf 14630469639) (lf 15503532199) (lf 15503532199)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 15944596496403) (lf 3195179) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 6107521091) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 138553901154406) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 101553310987325458780586000) (lf 132507057823949)) (node (node (lf 53328528777241) (lf 3539321) (lf 53328528777241) (lf 53328528777241)) (lf 11584834533905444192282) (lf 12765570287955625000986) (lf 811059))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 11275477032) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 42336097181763) (lf 1585320401457348640)) (node (node (lf 117108525670547) (lf 3211577) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 130857387475110)) (node (node (lf 837756402579759250) (lf 3195229) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954029718) (lf 680003) (lf 62129856897071)) (node (node (lf 2617548835) (lf 1187845) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 68725718605909) (lf 136904768684216)))) (node (node (node (node (lf 1335431) (lf 139104127525053) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 15033475168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 121510733455565)) (node (node (lf 1695903) (lf 3375385) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 16107315312) (lf 32438613270563) (lf 32438613270563)) (lf 1026937276964839556) (lf 9445746396616225063072)) (node (node (lf 711652314142883974) (lf 3178821) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833321) (lf 15435874376) (lf 132503030833321) (lf 132503030833321)) (lf 7449747535) (lf 7315677227)) (node (node (lf 14832378013) (lf 3506535) (lf 14832378013) (lf 14832378013)) (lf 12416524441) (lf 120960776315028) (lf 1657386792662171728))) (node (node (node (lf 188423) (lf 141303956250817) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 9298154428528259072156)) (node (node (lf 5570207763) (lf 3227941) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 44535120453641) (lf 1603340847750594596)) (node (node (lf 119307280507029) (lf 3293515) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638579221) (lf 138553095848026) (lf 31339638579221) (lf 31339638579221)) (lf 16040714439) (lf 7315693645)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 136904298930329) (lf 141303419347121))) (node (node (node (lf 237573) (lf 3416479) (lf 237573) (lf 237573)) (node (lf 15503581351) (lf 15301927012) (lf 15503581351) (lf 15503581351)) (lf 5033730115) (lf 778271)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 12080185396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 1612349146651181126)) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 132505178595533) (lf 139104127590605)) (node (node (lf 106113677910173) (lf 3391869) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 14967087323) (lf 3080313))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 12483436602) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042021443) (lf 123710025212113)) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 100344827939109294114947140) (lf 136905372803303)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 104465954029718) (lf 1744981) (lf 7449927759)) (node (node (lf 2886000675) (lf 10201636888) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 53332555767885) (lf 1794235))))) (node (node (node (node (node (lf 548869) (lf 208915598770236) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 12482723845) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 68725718556749)) (node (node (lf 647175) (lf 3358995) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 14227767313) (lf 128105521160359) (lf 128105521160359)) (lf 97926090784102505085681668) (lf 141302345474265)) (node (node (lf 7822230220957683957892) (lf 3277117) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 14631305306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 1531274456545771588) (lf 7449927727))) (node (node (node (lf 873787397950718084) (lf 770110) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 16107044869) (lf 99517413499043) (lf 99517413499043)) (lf 12819325087) (lf 123709890928845)) (node (node (lf 270353) (lf 3522841) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 5302198343) (lf 843875)) (node (node (lf 31338296188951) (lf 3227975) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497320592) (lf 123159530176596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449731143) (lf 1630363545496207434)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 6376022039) (lf 1657386792527724592))) (node (node (node (lf 1368199) (lf 1157563659344150720) (lf 1368199) (lf 1368199)) (node (lf 10846892702916925472774) (lf 12483354682) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 141300197728433) (lf 6510338127)) (node (node (lf 5570256915) (lf 3375401) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 11274879016) (lf 7315365933) (lf 7315365933)) (lf 1477220814650114056) (lf 130307766132901)) (node (node (lf 119307280490633) (lf 3539279) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286613) (lf 138553498501216) (lf 33538930286613) (lf 33538930286613)) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 1794139) (lf 9445818464107210014928))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 16643981319) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 123160269275294)) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 131407277777095)) (node (node (lf 87421711769747) (lf 3539287) (lf 87421711769747) (lf 87421711769747)) (lf 101167217803412) (lf 1080987069898670224) (lf 1135039063399170220)) (node (node (lf 106113677893785) (lf 3539325) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 999920078253801626) (lf 141303956185305)))) (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 589829) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 105181121531399715726917660)) (node (node (lf 1302673) (lf 3195157) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 15033171985) (lf 128105521225897) (lf 128105521225897)) (lf 125907840311491) (lf 141302345441489)) (node (node (lf 1677910035) (lf 3277119) (lf 1677910035) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 16107700336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480325) (lf 1117020816129425576)) (node (node (lf 6241361941) (lf 3457381) (lf 6241361941) (lf 6241361941)) (lf 12953526453) (lf 1531274456545656852) (lf 131957436235950))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 102266259734699) (lf 10201137176) (lf 102266259734699) (lf 102266259734699)) (lf 6912860231) (lf 811043)) (node (node (lf 10330428900450345598996) (lf 3424585) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 1630363544824922154)) (node (node (lf 2080595991) (lf 3408241) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 188022797254678) (lf 132507192107185))) (node (node (node (lf 79790579942186610048679940) (lf 3195139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 1105992) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595545776) (lf 6510338079)) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 5167996995) (lf 129757943210148)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 138553766936676) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 52232909905947) (lf 9445818464106941382832))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 10200743953) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 12886425658) (lf 7449468967) (lf 7449468967)) (lf 7315497035) (lf 130857454854310)) (node (node (lf 120407060603027) (lf 3490139) (lf 120407060603027) (lf 120407060603027)) (lf 12819308695) (lf 5704933443) (lf 925807)) (node (node (lf 8264866511433774596240) (lf 1089543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 68725987057755) (lf 140754200363224)))) (node (node (node (node (lf 1335429) (lf 16980484285) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 14630469637) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 123709890977997)) (node (node (lf 1433735) (lf 3211543) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026932878448541828) (lf 9445746397716005191840)) (node (node (lf 10268893331) (lf 3424579) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 14630469704) (lf 132503030849705) (lf 132503030849705)) (lf 5436465227) (lf 7449976907)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 12953526441) (lf 121510330671253) (lf 1974385))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 1187975) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744825) (lf 8265136760400524181660)) (node (node (lf 1543675923) (lf 3293473) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 126457193447558) (lf 55531981545509)) (node (node (lf 88520954929301) (lf 3162443) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 7584194637)) (node (node (lf 6375596055) (lf 3506545) (lf 6375596055) (lf 6375596055)) (lf 9150449853405299277976) (lf 136904298930389) (lf 141303419347177))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 14630838362) (lf 11745419427) (lf 11745419427)) (lf 9445602263833815416992) (lf 6376087631)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 136355548954736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 101553901283135817486237712) (lf 132507057823917)) (node (node (lf 10625473221738958618640) (lf 3187075) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 679987))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 12080021521) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734143692867) (lf 12986944728738600452128)) (node (node (lf 117110136283283) (lf 3277113) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 3244381) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752191654) (lf 679955) (lf 7584211023)) (node (node (lf 2885984291) (lf 1089553) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 51133398294557) (lf 1153058409375531192)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 15301640197) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 139103053766869)) (node (node (lf 1695919) (lf 3408153) (lf 1695919) (lf 1695919)) (node (lf 3959791659) (lf 16643981329) (lf 3959791659) (lf 3959791659)) (lf 1630279) (lf 6913040483)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 16107044936) (lf 132504104607917) (lf 132504104607917)) (lf 5302214727) (lf 7315480619)) (node (node (lf 12684861589) (lf 3539303) (lf 12684861589) (lf 12684861589)) (lf 16711622825) (lf 118761551593620) (lf 1657386792662171696))) (node (node (node (lf 319495) (lf 141303956119745) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 11275395112) (lf 25841275035683) (lf 25841275035683)) (lf 106115557171377) (lf 9298167940976408625308)) (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 44535120437257) (lf 1603336999258325028)) (node (node (lf 119307817394327) (lf 3342667) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 125359358771296) (lf 33538661834789) (lf 33538661834789)) (lf 16040845519) (lf 7315693613)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 136354476007636) (lf 132507057660081))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570601027) (lf 123710025195727)) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 1612349146651181094)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 123705863954589) (lf 3416479) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 14832853147) (lf 25233924152))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 1572881) (lf 97318121824421) (lf 97318121824421)) (lf 46734412161093) (lf 141302345490649)) (node (node (lf 117110136348821) (lf 3440955) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 14027432139) (lf 132506789404841)) (node (node (lf 2214830107) (lf 3375457) (lf 2214830107) (lf 2214830107)) (lf 12752044182) (lf 51132995625029) (lf 7449927727)) (node (node (lf 3422871587) (lf 11274616837) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 68725987057749) (lf 16913219770))))) (node (node (node (node (node (lf 155655) (lf 208915598639164) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 68725718556701)) (node (node (lf 647199) (lf 3424531) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 14228267092) (lf 101716705222821) (lf 101716705222821)) (lf 97926681079912863791333380) (lf 123709890961569)) (node (node (lf 7822230220957885309060) (lf 3162431) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 15033958496) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 136905372803241)) (node (node (lf 4093911069) (lf 3375461) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 1531274456545771540) (lf 132507192058063))) (node (node (node (lf 1089541) (lf 7382745150) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299262110) (lf 139103322218709)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 6913024067)) (node (node (lf 18143619751945) (lf 3342663) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497287824) (lf 125358553464916) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449862223) (lf 1630363545496207402)) (node (node (lf 2214846487) (lf 3506539) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 5570617367) (lf 132507192107241))) (node (node (node (lf 1630343) (lf 1157563658807279808) (lf 1630343) (lf 1630343)) (node (lf 10847144904496058220550) (lf 1572871) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 141300197728417) (lf 794719)) (node (node (lf 82814444134824463330082835) (lf 3408169) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 116559507521576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142154248) (lf 128108474179749)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638464533) (lf 126459138850916) (lf 31339638464533) (lf 31339638464533)) (lf 62127843434569) (lf 62129722662957)) (node (node (lf 12819095703) (lf 3375481) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 52233044189259) (lf 9445818464107210014896))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 31339370061863) (lf 16644104312) (lf 31339370061863) (lf 31339370061863)) (lf 97322144410151951708749891) (lf 122610177917086)) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 102815008792731) (lf 3359067) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 1080987069898653840) (lf 1135037413527748780)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (lf 11658617006051033448476) (lf 1810525) (lf 141303956185273)))) (node (node (node (node (lf 548899) (lf 17249050861) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 1089608) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 105181121517887267174711324)) (node (node (lf 1433745) (lf 3227925) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 15033573472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377182403) (lf 123709622460577)) (node (node (lf 2080579607) (lf 3309887) (lf 2080579607) (lf 2080579607)) (node (lf 11216124826914795126800) (lf 16644571256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906611405) (lf 1117024664621465768)) (node (node (lf 6241624093) (lf 3506533) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 121510599237829) (lf 131957436039342))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744829) (lf 139103053717709)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 102266125508770) (lf 116558433779736) (lf 102266125508770) (lf 102266125508770)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 10330428896601853558792) (lf 3457353) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840803) (lf 138552693194836) (lf 3959840803) (lf 3959840803)) (lf 14966989007) (lf 1941613)) (node (node (lf 4228112411) (lf 3441009) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 188021991850006) (lf 132507192074449))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745435815) (lf 14227767303) (lf 11745435815) (lf 11745435815)) (lf 9445602264933595545760) (lf 6376087631)) (node (node (lf 84672462880915) (lf 3522857) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 126455112319016) (lf 11879686309) (lf 11879686309)) (lf 6107537483) (lf 127558718357668)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 131956831289446) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 50033349713947) (lf 9445818463007429755056))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 31338833158153) (lf 10201735192) (lf 31338833158153) (lf 31338833158153)) (lf 111063963566275) (lf 53332555735073)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 12482838586) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 3539291) (lf 102815008776339) (lf 102815008776339)) (lf 12416508055) (lf 5704933395) (lf 7584211023)) (node (node (lf 8265006124671624773776) (lf 1106053) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 53332555816989) (lf 140754200363192)))) (node (node (node (node (lf 1597573) (lf 16980353213) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 14630821978) (lf 55528894308389) (lf 55528894308389)) (lf 1432179320012783646) (lf 139103322218715)) (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276495052932) (lf 9445746397716005126304)) (node (node (lf 10671562903) (lf 3457347) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 15033172040) (lf 132504104607919) (lf 132504104607919)) (lf 5436465223) (lf 7449976875)) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (lf 12953526425) (lf 120960776315076) (lf 62129856716849))) (node (node (node (lf 1613957) (lf 141304224555201) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 10200743943) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691323553) (lf 9298167940976811344028)) (node (node (lf 1812111379) (lf 3457315) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 126454038577176) (lf 4094009387) (lf 4094009387)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 84122774184073) (lf 3195211) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286643) (lf 131956025983066) (lf 33538930286643) (lf 33538930286643)) (lf 16040714443) (lf 7584194605)) (node (node (lf 6375858207) (lf 3539313) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 123709622493337) (lf 132507057856721))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 15033171975) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 6376087583)) (node (node (lf 46730922074131) (lf 3309867) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 102266661453876) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 138554572243056) (lf 103916265447589) (lf 103916265447589)) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 10625756950164884652048) (lf 3219847) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1548349) (lf 12765561280206010400794) (lf 203416228479026))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 12080783412) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530236715075) (lf 1585320401457250336)) (node (node (lf 99516339658901) (lf 3309881) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 981886983952629915) (lf 3277149) (lf 981886983952629915) (lf 981886983952629915)) (lf 12752191638) (lf 6107586627) (lf 7584210991)) (node (node (lf 3422855203) (lf 1187973) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 68725718605901) (lf 2072795)))) (node (node (node (node (lf 1335443) (lf 7449862207) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 15301910628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575599) (lf 121510733455517)) (node (node (lf 927837191354318982) (lf 3424537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959808043) (lf 16644186232) (lf 3959808043) (lf 3959808043)) (lf 43435608825923) (lf 827491)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607913) (lf 16643981384) (lf 132504104607913) (lf 132504104607913)) (lf 6375989323) (lf 7449894987)) (node (node (lf 14832345237) (lf 3359083) (lf 14832345237) (lf 14832345237)) (lf 16711622809) (lf 120960574849172) (lf 13577312605488510795824))) (node (node (node (lf 581639) (lf 141303419248833) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171361) (lf 1826911)) (node (node (lf 3422740499) (lf 3211559) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154308) (lf 13134568224772871192612)) (node (node (lf 119307280507017) (lf 3375437) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661834773) (lf 126458870415456) (lf 33538661834773) (lf 33538661834773)) (lf 8781650092566125297862) (lf 8389501005)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 123159866671256) (lf 141303419314385))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 46731190542357) (lf 3244337) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 113263389532354) (lf 1612345298024710182)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 132506252353741) (lf 1135039063399366860)) (node (node (lf 106113677910169) (lf 3441021) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 14967070923) (lf 25233924152))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 1573009) (lf 101716168335525) (lf 101716168335525)) (lf 55530505183301) (lf 123710025179297)) (node (node (lf 6641530511650192507012) (lf 3473723) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3408225) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 51132995624981) (lf 909391)) (node (node (lf 6644097059) (lf 11275378728) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 53332555767837) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2472094 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x272a453c9d5114d31ee412852710453096045816310f60ee64eb88a880bb06b4084812500ba073c6128a19077231e62088c7298ef00bc016802904ee28344fe84c5095231345104c758e862eca639c647104931c624784d708dd0ee650483b91452316e1cc83768773282450c83b900b6000462d81611152213c4848647104a2084177841698b728b43ef89c910b6239c0168bb9186628021dcc3b918d6280462d8c268773016c4f8802d005600044f488350fbe28944e4864710b6239c412882105de1dd4045887b1866213c50088a906a20d541dc8160984b073c02d89f1000219a40eb88af1096229c0b08163184a31be3288c5788222092612ca09005a00ac6128a29073220f462a844f14020f5c62b835498db1dd44104c25984a2822635c3fd071a113a634c31f08a53096016802b186628041948c2498cf09c44fe4c658ca22092631c77710453186017802b18b1316e1948c5a98bf13144fe84a904a6288262ec49100f1316e3fc8a0498af00bc01588ed10c2255c62b89fd073a1fc42da8a1118b315a42c44c5791ce216c463802d005209da62ac39306ed314e42f88ca98a3122c2cb4c4f8eba01e2626c6ff18970ebc3f74c498bfa1632623c783188b192c4104c43840a0aaa620c63f104130fe4038c3d939230ee4ee89da987320f43f64bcd805e00ac5e64c37874a1fba61ac643104930ce1c68376986327f45f3c02d00522f2e5e5827697b32f9c4654bc593e227a441288230a4e30ca1b9c63f1049091e18f845480bb04240d6812500ba27f411d824714520e741bc4247848e27f411d805b000600044f4841105d6091445f884f115205841e283bd178a28041c78372848f27f411d805b000600044f48c3117b2091c45f884f184622a4500832902c12f6661887d50fc2271c432899312b61f4c5ec805b13e200044f48c2314020ca40b088a9109e208c43d8c338f0a022a477c86311dd30c66138c23140130be1d7831f052930b64a8885b185727243ef4c2987fe01e2613c02d005630963f089c913ba239c1a84c23871e0de2610c589183f21844ab4c1d93121af260dc8310fe1306635e8c178b1230564c689b312a9304e2c48c1186a2303e4ab8c0d930a23b2605c92b181327744a84c0787521fca602cb8911d5300e35287790db530063b8882297ff1d0c50e4bfd976e271a5fdcb950fc12fe63d18bf7939627344d74bf5894e1b6a5f9c69d0d792fc64978be79366273a460c5b50fd91dee4e288c08db320c41a5c3990fdd017602e823b024a06b4084805b13e200b4014800113d21b64514834b04f6231c42d88e717ce28140b0877b11520df4289884f082221ec04582ed10452f9e5de8bed1401214e1948350869708ec5f382df177a280402d89f1000227a4429808b10f6213c454816106522f941a58be387962f2643288f88ef71dec1be48538a2628244f989eb07320dec210841f013d1b66092802d00521b645f1477b93e627ac2128423013d1b6616f8125035a016c4f88003000227a43bd808b10f221ec43e884b109e214c45788a911821f8c0b18249138e21944ad857100b627c40eb86410b561b64410477b835a2fc45e482df035a016c000895b13262efc0b188a9109e22fc3bd4bf185be016c001800113d2092445f884f11521f8c0b189c70ae2193c432895b17df16ac292882097db0ca45f5c02d00560d425f4c3990fe12f9e208837b073228225f2c307039e0f5c1ee8a09145a0e64418845497c709ec5e5cbcb11952f862628bdb11992f7e37b87ec97bb13145edc86112612f6625685ab0a4e1b6a5ebc76910552f3e3b48822924b0e9446ac83b0fdd0f2643e83c1938a249202ec1ad05ca01741e083c9078e08ec092810900b6000446a81630ae22f3c1a5886513722f5635287d697a7283425484c4977f15c432784ad0b550d2e016802b11ca271c1a58bbf14012f461c68bc0979f0b944f8800313d20924460885310fa022c3278824979b15ac2c44bcb90be273c3f04bc990ca2f1e4e387e0978b00b4015834b17871f845c9cb9311cd2f061fe845491ab0b9411d8125021227c44f488a9109e21ec45f808b11aa28043bd899310ca271c5dfcbbd0fc628a25dec39306f12eee41c87ec91ab0494017802d005600a41a588e710b624ac50684c50a2e13223bdc00313d2092425686a50ef61b6a02ec05d00b6000c0008161054622b44d488d497730ca41ee834c976f279c4c94bb589021af25d9c69d0d752ec63a4874b00c92ebe248859306ce0fec5d6c3f900f12eae2b587d69753116c27484d5090e24d44ea891a974f1b3c366850d0eaa01e25d2c6cf0d9a14342494b998a762e625d1c69f0e621c9a5d0c24d0dfe1bc25cfc69f0e721c925cec9d91737279c4cf4b998606027a5cbc69f0e592e564c48b9393ba27225c8c9b313312d9e5b38010971f03442c34b8d84161b425c5c47b0d712e2642f898c97032e044ad4b8789522c5a5c2c84f01b62e0e4268010970321944a74b73802208645b946218c4201e25bfc9d711612df643d8b7b80ca2de6427886e96ef1dac36e4849909200425bac01116e7019442489d510d92dbe5b7887896e324d45b7c9d5128d2db64c986da96d7120458b4b6989ba11ba5b3c08b109a275c43d4b6590f6022a5b1c80316c321744ef4b5f9372279c4e34b5d84a61bc25adc0fb0b39) (ReplayFast.packedGroup 6 0x3841a74d178d7234565b1898a9a271204688c6b9126b30542c2449993aa24d2205c46b09fe1262204c40b00e61022687c20306de0d92662c55f198934361ca8d0b84a60a52614c4011851342628485050d95095e3c482570dd9341e1ca83749a0b079c31686949a07142c2494d018a16126267fc06900d602c43b387ce99fb0e0467dc04b0265188e3fb864316711886311862099f30eb40f4815299ef0ff41b14c8b9916239a67ac63f19e71da44104cf1863e1132677cb950fb533b642d8ceb93921f6a674cc7d0fb524be4d9892e99cf12c4672cbcf0de53386497885f139e1f6a669c72f0d952f86234859697bb30244e449eb87561fc2429ca2917c2214c4f54bc597ba1b6a4f5c05b13f227ac5e2837f0fe132be11d8378978b00bc0148bc4984721944ad85aa93d70dfc3f7485397c228a4429837f021200bc016802b0052282441e8831107628645168a25196a281419483dd06a6239c42d892b19a5214e5008be106fe28a402d89f9021227cc4f5802718461f945048c55177a214c21d805302a52f865148be1195d336e43289930dbd32be02d89f9073e00bc01487ef0fe22f162dd8caf141a28644a8895510b6217c495898d178a1322657c5b9196d2f865148ce5195e2f845008109141220c441d8a2d144a00bc0168029141a15442648cb51256281442d88e7177133564ef8802991727744634bc5978a322a657c05b073e27e24afc9cd12bd2f865048caf1926016c4fc81090b7216ec5088a1917c23352664cb810b55330e4f3895a995f2824084883d1432191c66e4c678aa2254c64f867097c3255442f8be09847016c4fc83ab0212336c3f985bb195d2f9e5db8986978b1bec380805d97ce288202dc10900ba28a402d8387070a27f45008bc514112f9e6688a1c978b308c6198253082233225bfc08b082e21fc4d4890c919708bc38186cc80b70174514810f0212016a451cb7f12e5016e504802b00521f7c4e489d110b6218447388a30266016c5f38a0080b71f7c4e7885f1196282402d89f1005a00a44f48c33071a10441bc8825104631cc11d865903ae22bc4258879178a022c51082e304a6319a65cc6a5192b12a436d4be797da281465a8419072a0df44fe823b17cd317e44989d5115d30c628c8c94978b2f14208837d06ee08ec1c78c30848f0e841234c498626112a60ec02f00563122441c3eb06c12166045885911052f86465892f18bd0176084805d06fe04945f08a09198628041c089fd005e00b43f78cb9189a1c144958a21143a216c34e8c1c9987042402e837f024a2f843f88cb1143228342da8a1118aa1044017802918c2254442d892b19cd32c663c8c5498ef0f741e64be186fe00b40158be11402282441e8831107632d450c8a2d144a2814323832907ba0d4c473885b141a25fc5f2c5510ced2f8662a8411196123e63238ca690a700bc01486ff17c11e664c989e712510176014802b021201746708a09073232d4502885302661e6447c8a00926315a460948f9873232d45028329005a00ac014835111ca239c432885b11f2231c4958c77197208ec4fe837b04f610445f283cc8f33042402e8ce114120e64014802d18662ef43cc8411047621944c98cc313fa09dc4988a0c90a700b4015889d1142216c42f88e7119624bc62f8852926300bc01488cd10c224c4673c8250b521312670cce119cb286441e8a0899c731e41bb4ce1941220c41cc8a2d196a191c5028ce119ba2802670c02d06520f745dc88e510ca23e41e68cdf88220dda66ecc571865336e2088c5499b325444ee897e99af327c4964cd5805e00ac2c685fd0bd228b43fb8a1499a728342a884c899970e4c3f948cf8ea601e2431c863119d32463c188209193273446443bf982e2ed202ec05d02120efc5148ccb082232441c28a0118662822668c02f005a2fca667c23b04ed332e6488387070a27f46658a00999b1d5c3ac819700f1332e611825319932884663c779104533163a987ce990b1d5c64243bf82120efc2088c5b141132fe5b088e897c328845068cbf09522f765ee899a97a72d844a943bf821201741df837f196228245e9886513262f84500838113fa330e3f78c4d0e0e1c145108a0d144a28742548cc18ee232b634e86da97c304245de823b0fde32fc4fe8a0d035a00bc0168029104a32b42d48be104e932fe11d82530e0a28845068a1d197b12a465dc69d0dbd2f4e1bf89290f3228041c08cb913f91e664c38929118a00bc0168029177a08ec3f78cb913fa09d45e98a210dee1bec5068a1d144a13243cc86c097a700bc0148bd2997300bc0148c4d17a6288265bcc611421329634e8b76877f00a401581331142217c465892f18be2804652889d10b6239c0168a09073232d450283bf06a132d620c83769967094c3764c5f805e00b40148bbd047609dc62f8a0c9963282441e8caf98e62862656c05b13e200044f488251046196432882e3184932ae64388c6995314ec3e64c91805600a4648485390a62802653c77110413296016802b005204cc1aa8ca3991a2272650c2ff013d327e42e8980993b1bec3f64c9b87261fc264cc64b192f19dc64ac51b1041324e1d287f0992304cc647c8a310c227443ef4c8d93ba239a645c551144932264958c8793ba2622642c75900f1320e4e88c81930a228a371c7790dc531fe3ee8c7d90ba)) (q (ReplayFast.packedGroup 6 0x2b455187390d76261c4c4898b10ca216c42e8993135a277c67f8b7715362a3c3b68821100618fc6dec5e70d2d33fe67f8a829b7715a42c24db7873a342a6b9ccf30f9935661ce8d7297072a0c06c8b83150e16d4547869f0d5e02c4057806b00d2191c6d98a9b1a4a1aec4c388651326138441087690f921f3441687669a4b02c40578091011e1cbc69287e51ab136a605880af0fd21fac6d44d73815e02ac6854d258e7234944168aa297071a7c6b9435981b21a7c068835914de2e0c5438a831ae715a424083be9ab733bc5da4b8381a22e0c551869f016202bc2dc85b7153e2a3c3ed89c910b6262435d872f0e622a6c32388210ed235cc3e54b838d3e1ce45c18a870b7236ac54f4b83950615a469f435981a203646ad83591b5a2e0c54f4db187521fba6cdc6470ce136462b4858697071a7c06c8d91151e01ac03486af0ece02c405786bb130e2624432885b132626b45418db10fca2e0c6cd4db199fe2e0c54d4cff80d601a435787670d3e02c40578cff0f961bec3b48c95152d36b634f8dab99de1aea5afc0af0156267e1bf8d0a8f4f1f5c5af87e089c31bec6d5435981b203446ad8db71b7a1a7c1ac8dbf151e1fdc54586431b621fe453d8dbb150e164c40e809100d613846d6898710ca256c4cf89b90f4d37063ed8a9e8f4f28d44fb85710b561f5c24e832908de29dc07a80251b8a1e9c6e38a970ef237043934dc784b21bca6e2c0b1015e024404787cd0f26370e12c86f09b830f0c4154dbb8d3e15ac2f48dba9b6301ac0338db09b7f36fc3fb8a8a9b7f02c40568091011a17146df85910cce1a5a6dfc0d1150e15ac69f8a829b7b36dc6ad835901a2036434f86af00d601a43b1881d0fee179c2c88a8b150e15ac6ddc58712aa217c4c686ba9b6f1fdc5458db7151e36e641b8a7e9b6f190c6b98db5953636ce3b688209b63164431a4daf8fbe272442d89890d7536b606c8da18d3e1aea6adc7390e622a8c54d8d5b1ae720d453f4d5b86b21cbc39c8aa30e622a6c08e80b1015e02440478d250f9620743c985910df617021accd5b0e722a8c6b98359153e0f5c06880d91b41356e1ac8a9f07ae034406c8d5b1b4329dc1c28d5f97860d526adc3d70d3e1aec4c5885d13be357a69fcd2f0902305a1acc3d71b420d6439787311ab50d6606880d90d3e0d646c88a8e86b30f5c6d08da701b21a7c1ac86bb130e2624432885b132626b45418d3f152e1bec5bbcb7715350d6606c869f0d76263442f88eb06b21fba6d5cd3f152d0d661eb80d106fe0d641aa8a769b53365c3e64da7905a369654d8da38eda36526d0c0d90d3e2a8c39c8d5d1b3f277c6cec85d13161aea6cdca9b1b331f246cbc7691b2b191c4104d938ad217f46c785869b2316d45418a870ad2120460b86be81b3036453f4d8f97a6202a676c39314ed09865b08d5c81b333b454f80d9075e0e94539821714ed036606c885b19da2a7c4d682610fde20f45478b7710762a6a5bbc7310eda1e6c2a88a8284c3082c34f80d910b626546768a9f16ee29cc10b8a770d5e02bc056806b00d21f9422a845307fa2a8c3b382610df62a6c6c6c76d1a7509866768a9f0fca036442d89ad132a02c40578091011e098468d8a9a84c32a5c39c8a730d3e1dac36e82610f392dde05780ab051e0a5c11d87070dfe2a6c5bb8a9696c32d844c54d8b87260d826c4c5510f35361e2a887a499db33b406c4d8589521b7a6c1c0af0156094c1474d8187e229ea6bac38d08a9036606c8a73042e29dc6ba838d14fd35fe2f3859e9afb11fc35c4d7b88ee12842624d798ae621226bac0d914e6085c53b820b1aea0d826bbc739101535d61eb80d914e6085c53b89db1abf357c6b9c3fd14fd35c634b87f70ccd35be1eb8d5c9adb17f44014d6b906620726b4c4710b3d359e2b6856f16e9359634f873b09061ae26b1c6fb105a1fba6adcd5b1535358606883649a4b02c4057872f0e6234926afcaa31abb1ce44024d5b816202bc048808f105a1f3c6acc7cb0df61e4a6abc8211aab1da43754d538d3e354639886b89a9f1cc454d40d981b22a5c10580af0156094c147839514fd35362d784b9025d34f6208837c909b275c4264b838aa22df63b6879a909f213c23d8b8296db2df404548e789022a0a06cc69f1a7a2a6c398876b1312082c05780ab0d72239c54f87db138e272c432885d132626bc36e879d047607cc15d828f01b20e3c53b48e79506120454385b5151e12a42a8879b1356279c5b640d984be25444738a3313e602bc05580a10fb6271c4e5886510ba264c4d786dd0db61e6c3ce823b08b213bc25b828f06fe3534427884d10de24740088065090a0cb406c856f069e063c2c34d4d85be28cc45f82449a971cb439384ed09a935261d482969a8f03741a74d4181c2316269ec20b0d3e02bc0558d3d153e35041bf828f04761de436e8d45932621944e387da9a871de436e4d418d3e082c5418d3d153e1f844e38865132634fe3bc8c949a7b02bc0558707073a0a5a436c86d00c934ee20888229a7302bc056837f1a6f10642254d359a42201a5b1cb63139534ce2b48d3181c2161a697c4810d7134b61c287de9097305c35c484990962122695c41107ae1142694c4a90b55349e5b189529a47348c4e84d258f9e2a6a691cc1f0b0d348663f89de9a3f200c68ecced13b5346e3c987ca9a33) (ReplayFast.packedGroup 6 0x1b844118109047634f267fc7ed1baa1fba4d8c7431361254e4e68952936312044c5cd270b0926263cd86391359227e27085e7131233fc37b86ff0df62a4c5398a9b15061a7c398889f0c3a2a1c2b48d12913f1cc434f8aa309c2179c40189df13c2276c4e689b313ba262c44f892d136225fc35c86bb08e2120410b8a8714ee184c7098a8f0b3a29bc2a88ddf1b0e0344025826b025e367e2d484c699ff26243f68e6109c233fc54386131cbd33fe4c48cff00d6019c2bd8e410c7933fe2708617151e369c3f64ced9b3e200a4c4c98919da33fc730c83b14fd37a63fd8a7a99db37a46768cfe9b9327344c54cff80d601a46f48765011e02443c786eb146a024425984690d963722676c7ef154613842f38e5319fe2a3c30985bb150e29bc2b4880313be27344a98ced0b0d33fe3238cfe9bd3262473084e10c2e2a3c3238de89cc3138430b8e5f9b4a2a3a4c4c6f713122a4a72ec9cd113d396e3ea85869bd71a746f54e598e86330470288029caf277c72ac9cd1259394e05880af0e5e1f3c37a8739152539460c386729c9f34ac4114e4d8832114271ec69d0e8634ba454c743100518ee240858c8c73277471e44e19b9e02c4056806700d6138431c86350c76204434c481b842e0d4231cc8a9153e18e43138a8f10362a2a725c4a91c7f16ac36d8d1b97222582454c8a90c72189c54784e11516190c4098db5016202bc0478091193a346a705c0af015a104470548a9902218e62708dcf016202b4033806b0c721a6472188a915261384033806b0c72373c05880ad0d3238fc54d8aa30bce39263a18d1e9c8f19442d94e45829a29ba61fc3d7187d389e20883749153373c05884e1015a019c0358e270c721a644548e43953e390641e8a7e9153019c0358e270c72373c05884e1015a1a644548e3f907e29fa454ce271546179c4548a9a9c7b276c4014e339a4a1f8a713c8111c662a7c71384e11516373c05880ad0bce1a645478e1915362a0c3218de49c3302c40578e189c7712742d54e398f4638de4d989b09c6b190c6d94e339c522a6c5458e318ca236ca717c4a90aa212fa713ce27011e02443c74e2d88e238ae3ed8bdd0b09389e3b484e11516373c05880ad1c4e20cc34c4e298ea202c4057882d0e021f3a713ca8f1bff190c4104c0d845e255e37c86ce90b7255c606834e89c3216c54f84e11b930d645494d578e623682270c85b153e01ac03384e10b6a18ec54185bb14de2a1c54585710d0a179c3288d5714ee29bc2f383930fde372440b88649aaf03846c88dc9129e279c4ad85ab093a12a46ab8a96978302bc05683a51781216e545865110b521f643e808a976312a42d748a99a3a385242dc4e1151615c43428a33014227cc2f38dff0fbe27244e389dd13ce25444ed89691376256c2e885d3104220942d585ad05de14940d980bd011621ec4eb88a910de389c54386271546216c4018807153606045d84e279b2205fc0b083c50e3e1f5a712c6f50d9538863fc8a7a9bff0dfc27086851bfe29fa6d4c10902951386545806700d6138431c4819811621fc4d48899022113865478e21153e2a0c2b886411c4636a454b84a90b5625844d9899919e620643808a930d3a13826d4c82d0df636a43f74e238c8236d2710ca8f10372a0c3218ce9016202bc05685e71302377c410882515361da42088a7f106a206a70fc08b10fe26a445981d49c3b1da43e5481b90361f2a70dc779104138663a887ca96bf0e1c5af8a729c2f274433c8983930a260a70ac73310051b9624786cb0dca11ba709c0ad01560eac2dc8e009c2304242d84e0f9c0e19ca706c72f0d99382e1cc84529c130f744034e07998625f242dc0b1015e1f744e4885b13b6208440187690e5e1f2a5b1c7dd0e862d8a702cbb713b126ae4f389aa9c070f5c2254e0181f605526ffc0af015a37f662b84529bf72d8c3ee4df987ba34d26fbc41914f537d661d897e9be71dac35286da9be30344238859c9bdf085c5d94ded99e61f2a6f5c2170d7937a66798819816202bc3e688190f91379e39786b887930f240454de59bbe378e4e587da9bc303841a84ddf8aa219c26eecca71535265e4e689969bb7085c1a68c05176937660708dd79a461f825e8c0af015a2f426eac39f0b7d374e24e8c229ba325744ee89ba99db03846764b818ad212a424085ab170216126e7c091011a176c3334dcd82a629ba40dc81b08a1327e6168d909397327c4e54dcb87ae201a430c35111da21844ab8d909b9315a437b8a83152e12a4664ccc91b21371610b83549b7f12a45414d6f870e1f82692ccc3138d219606880e106c629da42fc15310ca042442f4b8390ca217e4ad85ac90bb12042c2435993122e0c1ac80d90d3e02c40568d25151e16ec2da8a6f15062a1c070856909022ed453b898713162634432885d10be256c4ef89550b0a179c6e28a9b0eda36fc31f86970fd220bc1b18d6f1545371605880af015a20e43e686970ed218fc6dfc82b1ae716b46b8c41102123152692c9890d5e191c6d98a9b1a4a02c4057806b00d220b441087670ed21f22692c9890c8e36cc54d8cff816202bc6b94b7787ae0d324c4c0d90d3e262454786471b662a6c6928a830d762f9c270498993121f9406c869f016202b4048808d0b6a2a0c543856909022ed44c6885f12aa16142f38d7093131f9406c869f0162))) (q (q (ReplayFast.packedGroup 6 0x275c49b48d393ae234a45cc9d7117122364eb888c920f275448348d193aa2342449c9d51125238e4e688e2910b273444240c7939a031a4a0c9dd1ccd24fe4ee896891f7277447d48d993ce236243bc9e710ed244e4f389669207244c48148a592262292440c985110121fe4c2887e923326144b64917930a258a233c9b308cd08064d982008faf270c3eb491593821f5a471c9bd0fad23664dc87d6916f26fc3eb4529928a14a2444c9430a5113ee49f84fa910f250427d4467922e119a442c91508cd220648c84668667238c19942c791b20b1a100c8b70401031e44380c690ff22240634877910a031a045c881011521ce43f808a80cb21dc032487190e2019242bc87300c9004642b801090ab2154008485190a2004277ec69f17552ebe01b8bae99db1d0c6764be78d3a2f9a77dc7df16853a0e0238e829bb30e146ec4e738d3a39ca77cc76b19711b8e35286e298971c146254ef7872e39ba682c8371a090c3e053830e8623029c18841d5814a07520ebc0a503ad039e01580e681d300ac074430d814e0c3210fc02d043d086e016821a843b00b410e411180760442122c03d0489092601e8248895f00fc2574487805e121a5d4c02f175112160178484891300bc24445538152154a027c029009d0136014804c8aaf02a42ab455581521552072c02b01c93bd61d288829d470e847514bc190622f02735c0b11cd5340e01b8d029ab31bfc6ac4d01806e34022b2c0b10ac912ce02384b2896b011c25a4497806e125a029c04100a5159e05885668ac302c42b045638162158a07fc03301fd040e0198102820300cc080410580660412191c0af06450c860578320864f02bc19341eb815a07aa028c04100a107b605681ec9733011c5cc411b8086046a249c0370925041e0198106864b02bc19241ef815a07ba12ec04504b9125601b8494893700dc24d4239806a08e211ac035046908de01a8236846700d41194e9f815a3a7a714c4ff1c51102e01b840a9de71c143f94ef18eda208a777cddf16252f5634b869103d217024ddc9dd13762f52776c1e708a93bae29e852f0f993ba63e385310f9d256e20c895a934b26cc4d24ee39dc61f7a773c22d052d23a64e688e89dcb19445914ed5939226864ee89a090f70644227486f9db21dfc045887b13ae21bc76a87410e7e0192771c9db13913b862af86969dbf0634403487990f2022a76ec4bb0b613b6e26384c908b2122276cc6031daf0f944034ed5900a200c1f283e30c020192769c64d10493b4606e83e5069d3b3e0c6834e90eb01944bd88749d9b1944765c5710b553b263e886b89d8f33a44d74ec58e5e1b42761c73310093b062f68b229d7f1a3c3e74ebd8f8e14243e64ebb837e114a496c9cd125a131a75cc60110053ade0f384509d6b1a74593484d909a0042759c30d16f301945bc88dc923f271448f491d93ae2472758c49d0dd53abe2f6880293b727744ed88049d5b140c3b24eab8c86386a5b7c55516de022a751c22f11053a7e0dc819103d926ae74f86da92b70e544ad8b2d13563a9c7518b2b1d531c1c3f74ea78e0a1fba751c39506ea08ec1298b2912b62cb44d58b27194a26544ee89db1d461fba752c3d710093a8e593839506ea0a0c22683d707e22cbc749c743100926ae1ca8e92932726ac4c94ea1994e2caa4ccc5711645256e1ca837504a62ca411d8cb502121f6c4e789c71366279c4cc895b162612a436f8e9f8fa216ba74ec79d100a3a6e61d89ac9d3308ec084837a9d2f0fac22548cf8e5e1e923b0c755119d1d7e3af80770ec1248e4ea89229d2b1aec36086a109093a4e41d883d16562c946ca8c730ee210445948e9184a60dd2747c25906f93a3603a80730ec53a2e2548e879d0e1f6a744c7df1d0f34942d84e5193be26043018e51100d3a1632d88249d0712cc296853b0f913a06318862f00f139fe315862d00f139f628b85aa9cf701d403b84069cf3072c2134e778aa21dac73ac7330f3539ce3ee8bfd0dbd39c61b28361033a0402737c421022e0dda5d2cba51cdb00dc3674e6b8a121582689c69d1a2539a63838db09a2315ac6884e6793761f5a732c4811629398e11186cc991332242624ca1808a3282730c033006e167272fcaf115de2bcc720c56b10b92eae2408bab0d722e244df4e3d842e38f46f7487993aa21e271ecc05069938a623584de97cf1b6c5f386b89ba31f5c6e885aa9c2700cc01b859e9bbb239c551889f153e2a4c2f387db139227744ed8da691cf2a4c270861d150e15a444f8a9f0bce239c7154c1586520d32605c585182a1af24a8c481097e302c2c2489f913e2a5c4a884e10c2e2a3c70986471bb9384e27089510c3a2a1c7148a930c2e2a3c44f8a970bce191c5c08a8292a3138444f89510c262a3c54b8dd58ef236526d3c7391005263611d86de92a32a8c44f8a971b9e02c4056806700d6179c543863d0ad2369c34c85bb14de2a0c254898d1526375454d8df30ad2023c51a8995133227744d9895112c2161c2d780d101c2042453b8bbd07261fbc1b28705045209726eaca970ad212a44c68a93016202bc04780910e021e4c3e6498d816202bc34e84810b0a253c4a8895513ce27744d989931256263436d84c51c7a1da40258a9b14e61c1c3e64da790722a0c44f8a9715361dc42b485e70952369c4f389d91c29369e4ad89930b5e) (ReplayFast.packedGroup 6 0x17a478f8c090b0a12045624f1f959617a451d8a710ad625744bf85ad0ce620940d384131e562b0c78dc399023a16fc3f840118ad63c2c3ec8011160e3c6c62fc95d0b5a042462d40118ad60ca42f48f1f12ba25fc2d585ad0ce219cc28b8853034e3cbc1c08c5f0ba625ac4a9801111c5317e0d3815b02be075462f81109e5f02a428b803f042e15ac79886a10d4600444a78959122623bc2e985d1182a056c0af84e71e5d004635186a10d3a00fc2c28d910902036c0084f318152085c2b5832911c624543eb896b183e23bc2e985d11b2230540ad84e701c20f64790c1d510ae22ca78fc56b1e370ca478c4011895e0044493479786523c2c5988a5315122b2459d85690f2e0dfc1c087ef162a3c644ae897f0b56209425484a5082a104c59a88730df622cc59b85511bbe19dc2ff81d49e331a7c4a04797960a15a410b8a8b142e2a245298a151e2a231c4ae897f0b5616b44128821021210542098525073221641bd894d047609cc13b830708a611340e78c290cee13943cb84bb0aa93c561948c09191a25041a88c150d421a8c07180db07b221244368f0f8bf63c36241858490c33c2c7878b2d16862b4c5a58b3915d22bf458783290bd2085c54e8a6514523c341bf8397157603844304f0f9e163c3c57a8af1148629e456b8af30bd215ac3ed8dff1392271c4e88c09127e330c4c18d910ba617442d688250ce2038c06d8f209e1f3c2c7878f1506fe0e5c3ef89c9138e27446048c8d127e330c4c18825104210542098f1906522fb478d8acb159a2b1c5388a3b159215c478f4f1b904232346048f31164e2a145278b23155e085c2b885ab06a2250429280d50d423c6a798cf3101c20d4410b8b3d166617a46c84f31946e29b45598f2b15613cbe1ec8b749e2b3c545968a2916862b4c5328a9d16962ce457e8ae91e1a2c3a796c8af03a93c36194856b0bd2085c4128821082a104c78683811e5626044bf895312be238c49f85870b561a8435185d3016e14945b34f2b8ad617a43388673186221cc45981d502fa06142e985871e53254c4b54f0d904a3ca44c0897f11d224fc7868c149e530ca433981cf089e0f5c793cc151e4b2394791c69f11b13c5678a8af515e2290c53c8af30bd215ac3ed8dff1392271c4e88c09127e330c4c185870ba617442d688250ce219cc0c280b71e4306b40b0851505de3c761dc8b649e2b3c5478e8acb159a2b1c55f8ac9065215c451d89fd14e2209420a84130fb63c7e2f489c913a2302449f89411306161c2e985d10d421a8c33880b70a2a2d9a78ec38315ba2b8456f85e90ad61f6c6ff89c9138e2744604893f1986260c2e9882502ba104c78c4f159e1e1f7c4e489c713a23024646893f1986260c4128821082a104c78c832917da3c545658acd158e29c451d8ac90ae216ac2f485d10b5a250429285850b0e116c05a8f1b8d462d9a78ccadd15c228fc53a8adf0bd215ac2d585870ce6174c2d68525030a02dc08f8b65111a039278ac7df1042272449f83291e2a2c9c59e8b330ae217a44a0871f0ba13c563ef89c9191a2fb419489c7104a104c20a89d11306330c4e78c53042e0d341eb83db07b2113c22681cf060e09cc13d823b007a028c1bd81091e2a2c8c78bc5710b593c567898b310ad616b2789c673193217ec5b64f0f9e1e3c46561838315b13c3e3ef89c9191a24fc4128b0315862b645838b09160a15a41948217069a17a4786c3bd0ba53c2e32386511661188e3118b429e132d0c2f68b389e0f28a45a18a65153a2d5455d86730ce2074c0e885498a9e15245b64f05987a3572781c0fd07f60d8a780c387009609ea77fc76100f212443684e6d85fa0c041044e678b86166a6a1c6a51a8529ae3b5872494cf1a7c39c86b894c71a7c35c4a5f8e661ce45a44a5b806a39b252ac0990cc9198e01a803306c91986331809b0cc1294604b80930cc929360e4811a80a702ac0294a4980a60552520ca2b153e01e24e0c9c11482200a522c59d033e165a520c80507ba2b842f68ade93ab007c4ea4a3d9c12200c3a18ae294730f743a189dd146b32fc40249f7808601141bd49ef80ea05ca4f3c047008a1bca4e1c2051385277610b8bb893af265c4af84a90b5616c43e881090dbe08ec1bd49d581ea27361b2836305aa08d24e2c4950b2d27064e0880293870b2c11949c195ea17b457949bf842a2eca012ca27004926f650989bc9373282c4dc49b3945e26ca4d4ca2b13512616507898492f7280c4bd497393f625ca4b6ca2312d925a650f896892cf27fc4b34963940e258a4a5ca171295027e4fb809e922327dc488404180620102029c03100a501460188050809f028c027404d81460132027c039009d013601c804c813f27bc04f401d803a027a00dc01b013d006600c809e804b298c01249bd94a200924dcca49004926ce53580249353299c0124985949a00924bdca41004925ce51c802492db297c012496994b600924b3ca3d0049258e5228024929729540124911946a009204ac0950049024e0498024808f011c0124045808a0092020c0410049025e04b80248087010c012406592220192008c9110021022e4bd808a928b25ec4a5493b92f624ea45ac97b116921ce4d4887290af26a442b485593522152428c9c510a122ee4e288ba912f271444b488f938a223a435c9c510d5250e4eb8972926f)) (q (ReplayFast.packedGroup 6 0x16ac41086d7166a1bd47c2cdb3166d3d4670d8571104a208420a84131f0a1bd47c3876d0bd22d5454c8a611ea21f6a7c3cdb316553e162b88b511f022a5452e87db0bd23d464e88dd913063caa67fcf0b1ea233fa7c0ce1b16513dee2c4835108e2082c3674f518e023d4456e8ae115be3dec5738adb0ad217a42d58e079c0e377a7a8c6f70e023d4459b8ca716693d4637b87011e3e2d046538b3e9e3f15c43808f1f1ea23e042d54f5192ba302441087711ea22cac7c1c0e10bd2161a7c0c4a9194e2c727a8ccc312fa20944108f1b082a104c3b88b2b14c23caa78fc5710dee1c045948f6d169e2a5452e85e91bbe26044bf895312be24fc2c385d30ba2038406d815d1e3d3cbe0088f0b1ea23cbc7bfcf791efb0d2c5884f798e021bdc5ab8ca716a53cbe7858f2f15be15c47bc8ad89ef71bdc57284a915b53de61a587010dee3dde5738ae515b61db47bac6a51c953cbe7858f2f1ee72c1c70d8f63167d3db637b8b1a9e8f0ec43fa4f2f9e163d1c7978ac31c362b3c7b1c6f706953cbe79786f70fda1fbc7b687511ec61b2c247858f103a0b541198f718406370c3768f6f8a7612ca7b6cdb307322c327b5ccf31ed13cbe79786a514462a5c5858db3169e1d4438086cb09221fb4614858f10393cbe2b883290fb215ec6e8894111b2245424e895d12fe239448c85ad104a20844298f2f0ed2082c7b48db30ef23d8c5a74f698dee1baa7b1c7510e021b327a8c57b00223c2c7a88b3b168a2bac5ac8ad50ae20ca41c187df1392323449f8f1d9e3a25027a8cf5115c22b7c56c8f631c6a2b9a7b1ca0314ee3d743a886cd0d961244614881d1bfe3a043b482cf0f8d3d766ff876d0ef22b9c37a8ae49ea33c2c7b18f5d10421da43528db3159e3d445684f5d9e163d747b14f61891e11ba7aecf61127e32343e888210ed23d741c18f690fbe271c3528db319862cd459b85ab0dea3ac27b4c38317da2094209841510421f442bd8f1d14ae2a3435586ad0e3e1dfc2ec887d02be214278ec38317da2094209841510421f443ef89c713a2330c4c185ab0b5a3c6c01f84630a4a3c727b1c3291ec62b4c5648f678ae23d964a08cea9ec70ca47b089410ae215cc2ba8a1514a62a2459c83830fbe273c4128821082a104c3b48db30ef21dfc59b8b3510fa1bd442886ed041a0a8411d82009ec327247aa8f5d90421da46d9877916aa2d447a8c7510dea1b2c3e286eb0922316e296856080233c2c1db801118b62b8c5998f511eba2d2a7afc3090f453d764108b0907321fbc6d9877916921bec5a34f518ae20ca459e8a9114b22b3450e857b1eaa27244e389d1191a24fc4a08cc3130616ac2d688251042149423181b308263c7643e8f2f041a214438f8f1c98b70edc0088c5b1ea13d4e35d8b650e762dea7a8cf0b1ea22b845008a3f14ea2ba456f85710d3e1f6c6ff89c9138e24fc4a08cc3065e0cc42d585ad104a14940d98413078a21f42ec846110a13d4678583291ea21a7c7a98a1514a62a245648b39042e0e0c7aa89c9190e323435d834d1eb72094410877f0e761cf41ed8f59882a3d5e2098b6c9ea70ca42b888d9138e3d4c3ed8ad29ea70ca42b888d9138e15ec10b8f5514520ca42b88825122a246448b88d911ca25f47a98dd09eab0e0c3ef4f539e5e16b27a8c32915962cc45a18f4f8ae20e0c7a6c7df1e973c644e44c5b9e16316c7a3cf4716093d26073885511213d1e4108db30ef22cdc1cc8b351e8b1bec3f74e5f8fe20e641cf8aaa98b715c472f8c7918b53d0e2508ada9e8316e479fc39f0fe1316e62d8f3b95b20e6479d87ee9e7b04241bb4f3b904236cc3bc8ae70df62b9279cc15f16e9316e2b883291e721a7c48a89170b5a042462d8ac29e733ce463941238b72048a79cc217065215c43ec857b0d3e236448a8dd112fa239448b89190b5a214c7974f37911e21c2797c1b31e3600fc20988210a4a21cc43c889111663cdc2e9867302b63cba79bc3290bde17ac43683d906a6305405a838101cd3cd6463897f04f619dc799c307039e114a798c551098d3cbe1de81d50702305278ec0bd0bb10f2601f8413104214941e484ae9e3702a405286769cbf2b841948b070d3e37446d98b4118bf0e643f78b1709521bec59f4011802210440be4a8b967a190459949239516007400c801b1295246e23185170b0e161406d84b709de246a430c329128105f6785882482470ec43f8401190c23c2c0088af515e22bdc57985e90246302472f41619e3a0582091caf115ea2bcc2b585e914f2290c4ae897f0b5616b43388673104a208428b81a705de21cc45681230ba625ac4a98e5e8247069c05e817d02c10046785801115ba2b845718a01147e29d456f85e90ad6048c604893f0b0a174c2e8847b02ba057c412882108260f142908b6512821a8c426412395ba2b842b585e914ea28fc4ae897f0b5a19cc41281a708263cac78d8ad880230ca47858011164e2c0c59185711e322c8c2b88c5e80233c2c0088acd14b22a4459e8b330bd215c40918c09127e36442e985d101c2036c0ae8f2f1e3d246e243891b1246212435484ae9e5f330c4be882508263caa78fc5ab0b5a1474412879788262062091c5710bd22a4452c88c712ba25fc2d68673104a04240e781a708262c24795839908a60e04091837b060e08ec13c40119e161e5c2b580111596) (ReplayFast.packedGroup 6 0x3c8c4a741ff9622171456a81ff16b23c5410b8b4d0c8e3de41a54f15a05a3c5460a502d8b8a2b540ff8b59203b23b460f88e5198604745508a690652191c2b48c730b5616b47bf882111b210542098463169a149436b901c9e2b171456a81ff16b20f5c32388250ad2191c1d8811d145a2a845348411089a113c1838e5f069604f47bc837b169a08ec78a88c704e507fe58887df1392323408e8a2d154229a48158c15145a2a843ef89c9191a3c7c534811d2056406c209841513a2260c7ad8f130c962d947de887910da219c80383970822273c6298c0906520f5c2b48941089a07fc18382710b0a11f4027502b8fbe27246468f1f1eb627444c1820d201a402420a8413103e3c4a814c7f700213c967928350a04f216c6c85025928224ac4ca84c704ca1b7a811c69f2043236480fc9870d75407642c887d124e225c08880db095e400624085889e2740040ea8f12a0370ca43ef89c9191a0d4407080db1e3e3d6c5f589d11306273c62988fb10462094326864b202a401c43c8b6510ce22bc46d886d07723ef40ea81630cf20f4c2a5854f03f6013c1878270a033028c053827aa02f12042c287d11769405617182ed04e5404e1748b6ca00f1f7c4e48c09200d40363ef88250c96193441189c9191a3d6c47d8c09041a00b4194900d042600b47de90118f022d92806d005201a15b42c2900f88be2502806c85510a222b443e816320170ba41e950098fbe27246468f5b18122084411864d0c96104c803c87910fa2d944368fbd08f22144802c56f01b6375a23cc56d08f21612801c4710da1400645788b110f23ef47ffcc310ce13ff637d834a9ff712043604ff989022c027fbc77116153fd63b68b489fe71db45864ff18476350a7f7c69f042e1aea7f6c7010fdd3fae2b686ab11c53fa62b485ac9eb70ca41ed80e3069d3cd60088f350fee3d6a7f3c01d003201127adc6471eb53f961a7817f07993f8602582789fbf1c9c276872c9eb72b545ac8f5b1fbe2d32797c6cf0d96080c7974fdf95aa0e0c3ee88250826105441089c9191a3eec4e88983139e24bc62983291fce3f841a780d11fd22cbc5168aa114d217143bf8fdf16ca21e430f8b7b115e3f927f4c82102f63f7a7f0c825082610541ed8fe09fcf2b541058769154229a46d987790efe2d5c5a988790dea236c376830f047609ca7f0c8210efe2cbc5168aa114d22d9443c8b7b115e3f843b48a2f1b661de47ef8b5716a603cc37a86ed0d9e096424780449fc32cbc2e28fe11fcb167c238860f164207542a58fe3809613227f0c61f1fbf2a8c5178db30ef22d5c5a98fdd8ec23f6e37a86cc9eb72d645168aa114d23d6a7ecc69f0e761c9a7a9c69f0f023d4a7ebc1d50ce93f5610b8fd3978630527e8cdb316a93f3e10b86c09e6b00442e287f70c8e3cd47bf8b4c9efb2d5c3b88b529e6b2cbc56a8f3507022af42dc8e5e9e6b2b545978b11042e0ca463984110732048c55e8b2100963cd41a888eb11da314c64082771d3204ba79acb2f1622048c55e83991642012c7be8c73082a104410b8a2d154229a406e80d51f9e0f5c60a88eb191a314c4978f3504ee35ec61885511f1a2d5c37d8b529f9f113c22681cf060e09ec46388cd191a260c60a83d90c1f28b455086730cee13c403289790c1d3f3632b86551f2a3f26356884d1f922d927abc56b0fbe2724604893f0b0a174c2e888251042057427485211ead3f2e69e88229f93104c7e3c78110453f167b98b3c9f871bdc3808fc1967e1dc45a04fbf88e2162278ac2171e293ef62ff85fb16f53eee1c18f1f86523c7a7dcc3510b031f442c086bc9f6f17ac5bd4fb588be121a4cec12f114a26727d9c20d0426359a7d8c92f11413ebe2f4856b06520e040708d31129e256448988ef0ba60ef41a74c11870203846088d309f5b15b42b788489f5717ec7c44fa996121bdc585485d8ad617a442e4eef9dde2caa7d3c0e115493e967ca89411f4715e44284fa1991a0d44068893f0b363e642f387d10ba53e7e20a88249eb7085c34f83830fba27246438c8d0d763d6c60a4f9d952a29745b64f9b896e19c27cccc87191a1af46f883509f2f272410089ce9f2b1aac7c9c57712813e3e0ea867884032e4419486a5128215e42bb8f8d0dba1df443e8851054208341004f8d848208fc5b34f898a9619c27a8c6cf0d963cbe16b82329e5734242b04f1f87b2084c1a64dd384f609e40f9824899ff15e42bb815d16cd004678580111e5e33fc5978b3b168a2bac5348aa115aa15a42f48825082a104c5888dd316b20e0c3ef89c913a230244c1858701c23caa6e9cf1f069533fe67f8f0b1ea2374c4108db30ed21de45738ad91f122b926e9cf0b19fe3d447c785711ba62b2c5a183831c363bec7c68b3e9f1f2c8c5648b390ad20e0c70d87df166a3e364e38cc30b563d764108d55893a35526e9ce1b0ae220843b48db31eba3e342f48f8f1ba61d443e286cb0a8211c43388cd90b09374e41087691ba62b427c8cc23138d3e3e5878f8916a93e365818b2b1f131d443e386ed0d9a0c7412c82329ebb2d447c08acf169e0e0c2f487510f8a1f7c2a089d1130619c26e9c3830fbe1bac6e989c69ea33d445708f5d15bd3d461948f890ae23d445a187db1392271c4a08cc30b56208436b8b3f0dea3e2e6d98b409f132c8c59c85690fb627244e389411986)))) (q (q (q (ReplayFast.packedGroup 6 0x39544af8c7d093d424e2cd8b2c893f42341948beb1e3e215c44883dd069e03445bd8413082a1f7c5968a6516ca192c2cf8471163e151484880d5009641e424f84c0a123039c847c0bb016a16b2846c32907ba2a74542908b814602a43ef89c9139e3234497834f01a2167c238908789922a0283dc32920f6421c015802900b62fac844c8ed190204ba843d07b11fa382430083dd100a3b6420a85c50652421401d803914ca1f7c4e489d1191a3204837813107a219b438b8820a10b104c20a908390de3652840ce090c023b6420984151e3e41fe5bd8b650c9641f64378820a0e7104c20a9072a0f70ca43238e8920f6309c5144e89807e00ec7448a64a0f7382430083dd100a3b642e2906aa0f3305478f9077841a2dd2835c64711fa104c20a832920d6419c5bd8f1f057223941e88cc302c641d62ba80bd0b5941ce3ef89c9191a3c7c5bd8b650c96419a838c48f0b2d41be1948f1f069e215c05b88ad02c5419e4c088b120ce2d92836cbc31f7541ae4c088ad114e21cc457864b20cf30c40ea8676a0bb06a4339491b8022246c6398e8520ba2b2c833906b06fe208c3bb878516823d1459f506b904641a619483dd0eee1e141748b41167e0f2c37d88fd120623a44f28c1513ba20141058e0d1679419e82e856914ae28645468b0707ba208c63d887920ca382440286050c0e21b43a78b3d1f860d2a832c32913be27644718bc90e420f2a831c0db06a5418663d905f86520f744398879115a417c70488050c0a181c4368be39e3e0ae45f188e4a0bf0ca44ef89d911d22f2482b83cca0bb2b2c19483dd16860e0c77d89c9187623ec402905b87961c5c411505981c60d4a81ec5c52079415e1948f5b069e036c0b1503d8bfa38244ef88e912a60ca41ee8c1d207a0e0c5328a9d16ca0ee4822816320ab038c828c3530b0e412e1068f32a08b15bc06d8586a07b17f470489df12a630744f1898318fa23a419483dd0fbe30547ad8f1f069e299454e820d01b63ffa48dc011082a104c81e891b1596412c1c09044a09f2e4445b50458ad22c1c5468a1914ae0ca41ee9045167a085c82786050c0e41444ef88e912be238c1a986a30d42036c426889516ca0444829c6590b5941465468a1914ae20143a7874310da2d0443c8b0706961bec8238b3ea09f085c70489df1b92254c80b8b16a09b1a746ed504b960e2b2c5468a1914ae0f748228b3d13ba23944778cc313ca382440286050c0e1d3c43688790ad22fbe32c8beea09314942d55045951a286452b83dd06962c5c7e187010dee2d0459f84a9208a1814303904710f221b43a5830b1d39411e32c8c90a08b15a41948e0913be254c4af899711c636442c285ab0dc2117c06d86591f19246e209841507ba17f470489df13b2278c4a988e912be260c822891b147629c43ec847910f223c4699838a923728ec4fe8a71082610541948c151eb60d3c06d891b042208647ff5045a08a0e042fe8e0913be254c1ee8c1d13b2278c4c1847913be257c47489530652246c10b835301b6191c2b485ad1e3600ec3cb491b8c8e15a42d686710b56236401d891aa08b17f470489e31306277c4af88e912a6104c20a832907ba2fac60a8f5b1e3e0d3c10680db0c8e15a42d68f1b00763ffa81ed03d15962b4c2fe8d1d1c1140f681e8a5714322a345a1904387061f7c820c38306520f744e489c71876323470488051f7630547ad834f09f2083406d857f10e2214481fc6ab11b140f6209841508221ffc1db85fd1c12278c4c1903906fe0e0c1c08a65153a2c3c323903b8ce6208433881cf0a36113c229887905a222bc207817b03a940e62fe8e0913c6260c4ef8c7d11d2254c209841506520f7460a8f5b1e3e2fac1a7820d01b61f7c5328a9d1fff07fc23cc64b1ffd07fe43c847916c9004600881ff0fee2baa81bc5490ce140d6573877115c940ce3b68ae6a0633ba42b0502f8c8e2b82816c69d176940a643c8b651f7a40a47998dd6a053037c06b847990da11e4426501d85720f42427d00911b21af4197884ea0131a8c350884c9eff191c7f441ff802207fc79ac7f716893c563bc8b3e914313d42c443458eda2d020ffc0111e6a40a456a81ff157a2c441a28b5901c20e045168aa114d20ca4450834f11ca23b45e48c1f1e2a085c1068213169a3dfc326864b200e2d9420983cb05d2208a803cfbd1a623cce2b6856f10993c560708329070217141a28b5911420d3c4768c8111ca2f244758c53154229a478a83cd0796209441181b105d2192c5b283b91e663de667e8b209e6706c40e9866d02c615bc6084f1588220e641c08b21009633f4799827a914303841eb8f15042e2d344508c729c732d5c6008b52914310441cc834b089a113c38086f7060e073c5908b5716a633f42a887711c72228278ac38101c20ca41a888ed190223ac62983d707020e64590804b19fa09ec0e7830708a90d160708381145a2a8453483290b8a34b44e48c8d1eb63c7c1a8820d201a402420a84130efe401a0ffcad503fe0e0c5ac8b11068a04745508a69065240741a586470ad22c847bc8b4d042e0d4c07180db1e2a25742d585ad094a31cc3cbc4150f2d3c562408a2d154229a46438c091282405c36086a30d3a1a842fd8b5310a21bec438874716ad0d1656a81ff07062d64588834506520d2c323856916423de45a684810b12) (ReplayFast.packedGroup 6 0x278c4af89131306433485380d50c863c6c33990c9023e433e01f85b0a19b38244f189830af6426c796cf1b08f219cc43c81851e59049e5298a8920f63d040938ab0a18f104c20a841106520f743ff83b7210217b470489df13b2278c4748c7d1226260c5f58c151e3e0d3c10687df14ca2a7486390cba14e0354864c64308f219c45b28b7b109a139c2bb85d0a18f2c3c54e8a650c862aec1cb903aa1032ce46908a8914a628545e190809fff0ca41ee8fff186a28545298a89164617f470489d917920f2c411882518f60ba4326905e9fff430c7ff8b23160617b43218e0913be23a44ee8821164e0d2c37b870116521dc45954fff86520f742fe8e0913be2764474891317d630547ad8f1f069e08347ff86430ad62084862c5d10e3e238a7ffc0db0bfa38244f1898313be254c209841514a62a247ff50c3a0722c8c59690c18bda37e2232c52108ca2d9a85fc1ad017a058a85ecb652177151425284c6a17306cc0d48130a16f151425284c0a0d306dc3228b64923702dc05d83d102ff1c6c4a0404f92361714008804f15962c9485b817f07060e045a18c25a1722c1a0bfca8d1432295c19483dd21622d0c5f189df13b223a45e4834f079a208c4128c7b02fe02dc83481b118492f8e19483dd1c12201427c8be32166060c0c683cd069e23a447e50b7964a2c1c85b838307022d0c85cc123156542de5838413082a2c945468a1914ae0ca48588b430696048c5598b17009642d44ef88e91caa3c7c4ee8ed1167a3dcc37b87010cb22cfc5a08b6509522dec2a684c6a16b0ca41ee8e09100a13e464590b3031206347688ca3026542ce304885712ed322e1098f1f057e322c13d50b19a420f745468a190652382440290ab215f0634856cbc3069d42ae27c860912f241b4032404f809e31ca809c3291392323447d8c150796208c1619012a153006c4d44fe586520f7476c89df13b223a45e48fe4a14f3b6465f8ed097c70ca45f14f379e6e039a852ca851422171459683830fbe428e19483dd139230ec64688fb1c123b641e688250c021934837404f9236171400884150826013c5638ac3213a2b4c1a58123154a2b1432390a30c063b640e989e3130619ca851ca3b14e2428c43988ad16ca191c4fe832907ba429c4ef89e113b2278c4748e371792260c7c48b7b214a42a41a9821905762b346c3870115a142a619480d502c60a741e84f898c023e22853c9fd14e20f7470488050c0242945bd50a38c8e428c41050a58e961d3c56887011599428e3ba878315a21bec567509d8826105468e8647104228ec4fe8a7110dd419e44a906716ca257c841c52520fb16c42d580c1022121ae51d89fd14e2104c20a87df139230ec841404f92360044027886b20fa0e041bf906ba136104c20a841106520f743ff83b71cbe16e45368aab13f22ab4323909d13be278c474895f130640ec30086030a9641ac109888d21220d4a84ec64713f229b484e507d809e0e041bf864716062a14508909b08261054208832907ba1ffc1db907d13be278c474895f1306208481d86010c06152c1098353211e039c445889310f2044429285b08a972dec2a58b64a0fb191c84d8413082a2a14508907ca1431d3c3a58b271656425e380834aa11b1de45a8486b80220edc48d804f07060e043238b0f153a2994514837f08261054208832907ba1ffc26688e912be21ac4f1898320761804301908ca12b03442cd486b8706191c4358820a11b2c7c8359085911a2dec848907f84260d4a835c8b116ca07542a2867690d72a745328a29213113363238a9d14ca28a4209841513be41f2027c49f0822013c05280a3014e29f45428399024629b43238f1b1302397446481311d3209e2027c41120d63974464804f024e00ec01c803d148e04c41cc81cf08a60c1c13c412787ba0ca4474834f01aa3b4460a820d1e3e2fac4648413082a21ac4f089e3134a260c2668821024e21b464bc77f10f1049e4108413082a180423c86730ce2022c09385491186238484a44cd88261054325881f10fa2d944288b7b099a1cfc355872490d70ca44748ed11e3e2fac20984151c12180483f404f91d20f74194834f0b8a325c4f189832136425c64b89e3130623a478f832917d6104c20a804f0a97192c23c8c310c023c8433b404f87ba23a460a820d06520d3c78f8beb119221cc045887d16ca224445988c311c221ac5bd80e703aa180405d867911c615242a586a5061e013c8464c9787ba23a4194834f1e3e2fac20984151c123b64402860120de21b45bd8857116222440ea80e7000e02ec43c88e30c961c6c1e889011306325a835c5c513be382483d88e511da330c640906b210a00fc01d8039026219b42d85085a10a427e015802900b604ba84ed099104141ae835909b948e293c0918a36a0d7277c704860107ba201476c8647104241ac84c89f90246282284cc413082a21ba835c5c5142241aa83dc9df1c1218041ee88051db223f420a832917d641bc1e887171b29127e83d89df18fa127c3ef8a9c893f41ec4ef88e913c6260c63e895f1caa23241ee8329069e127c84bc603030a191c339449f8fbe0f7460a820d06520d3c78f90970bce180424f509794ca104c20a847910e6022c45988c311c2191c33988211b66075409390958ef20c3c846c24904f141ee7048ed90bce1804846907b11d2)) (q (ReplayFast.packedGroup 6 0x195432b90c720da3d547db89c90be2172447d8b7b009e2d9480588229f6f15ac5658383151a286452b83291eaa40144e48faf9f9a2502783c6a30d4213e45ba4c11809e406c2788b7a8783104c20a8c09009e1e5c0ff887d16f6003c1e085690b5e25042c286a908fa12ba14dc0110536304478390d915a93c1e4128413082a208478383811f5e2cbc5088a85149e2cb45918b031a5a20d483689c913a22cac64689830eea351c0278b7b0a9217ac3384faf904a3ebc8148b389e0f20944108f07165e28445428a4f165a2c8c5818383106a2cac3ba87dd009e27246468fbb205617bc7db502ba19a2cb2789c82508261054410877510e622cc19490db1e5a0f6c1a74f07904a40ac2f485ff0bf628545298a8916720e0c7aa8c7d20e53046321864d0c9628545298a8915922cec5918b391e0e41b47aa90c718222744209804f130621cc5828fbd116620d40ea8b370a9219e214dc3290022171414d8647104a208420a84131e262b5453889fd14762b4c5638ac30bfe20d4568877516ca0ee47de90d3070a34b45c99056a1a7208453888250826105451d877510e622cc0ea85690fb620843b88825082a27244e389d11282330c869505787b20ca43ef8c1520ae272415a88fb07a13c4e78990dd0fee2cba86ed0d1205320942098415104234b44e889831e361dfc8144f13904a104c20a882106523c4c5978a11150a293c5968b03070620d459587750fba21cc4e489d1116632344c18fbb21b63b3e1ed8ecea1b707542a486769e2717fc78990d0a1a7260c2d5867708c615441e44f13904a104c20a838320da3d544e489d1191a260c5f68f1b1d123c4a81bcfbd16c9406e40f804f0f3613e45bd500d893a401e2638a809e0f192c326902908264032608c3831eaa27246468bed20350a6e2e283290022434c3238825082a104c14d8ad514e227f451d8ad3158e2b0c1c28d2d01c220d44e489d115a232344c18f5b069e19c41ec854885372094209841507020a6c5978a11150a293c5968b031a5a41b441a89c913a22cac64689831a8e40da14dc381104a104c20a88210652038486d90dd16b228a45328b0f106a2d543ba804f07723c1c1ec82131e3e3044472856f1e662f2414d83d100be058a783ca6514520e0407090db023a3c1c4c0895311d2401c86fc20d06a143761c080e121b634b481489d1130611e26a3c32907b6351a806c0e10702192c32683291a5a40a44e48083191a40341a850db815202940518679026639744c0502981c20e041948d2d20da27244e88c09191a32045f68351041a40a401d8039025d434e00890d315aa191c86ccac3106a435e6d98ad0a1ab1e5c2d650d38022191c8158b2f165a2c0c41a8b2b219b3794589502ba19a2a748158f1aa19b4334868cb59161e20d47e850cd904a104c20a838320da431c7aa89c913a232344c18bed1e2619cc3388a69148e075441a88b114c2153c5bd502b93963d5280dc3832056406a863c3830fbe2e4c7ad506d870641b27afc3df100a0ae41e54f3b8eee3d7a027c41508262d92008c04f00222b843238f3aa07730c429284c69ee71d3c4df4011809e2ba40088a75147e28045708abf1ee60e1c3ef89c9139e274463e8c3b18a6260c32388251ca2105420990c50c02317c81d50c5904a104c20a8807100619c423c83df09e62db2835ca75147e2804209903b96ca2dec1ef8805057e0b0c7808ada9ee72ba468e8a75147e28045708f730c02180c323882510421054209906716f63f161ef8f8f8e8220127b9cae914ea28fc5008ae1100e200c1ef83e10c8e209420a841302fb33a44c0817c9a6329dc00c801d003625ea62fc77f104105f623c88790a9622bc2798f8e809f013c1db80110ffe049c0be8acb14e228ec56485ed0c8630d47048411082a104c4ef89e31586254c4af898318be2b1c6988ad31e822a9433981251e2d34c65618acb1592190c51d8a7106fe0e1481d4c5f8c860dfc2b58d31207505f60278c5f02f93b0661d8e0898bf049c1c08383009e0ca400884150826317c52b8a19151a2cc45a18ab31e823c2c59285f30ad638244ef89d911c6244c2e885d3104214840af8b6520123f1262fc12707020dfc027801118be3b042bd906a9d83049c1bf83830702004402786470826105420883b70ffe3c245328a9d161e38244f189832075317e209841508220edc3ff89c11c12277c4ec89e31226260c62f864310423b045428a4f20762c0a760c643065215ac8624c5f94a62a245828f0b207527062fe8ec088cb0ca45968b391e1215ac3218e0913be276447189130ba21c7c4104127809e0ca400883dd024e2b2c53889fd14762b242f68643186a382420a841313be27644f188e912be31f44898983182a0d3c41087df15a611945638f41154a19cc08f8f1688cb15ac06d88e30ba207e42324127809e004409389c09847272447d83cd0b9220924e0cb31160e246c78585711ee62cf451c89dd1682239462f8c2292372d0c5e18b431a420f74194834f16862cc45468a1914ae0edc4e08e0909f217e4615891b1fff3e5483c491b91f6246a093c04f002231cc7ff83b7082a104c863812711d623bc49789e51382382476c84f90bda28545298a891e822ac458a804b19162dec85e41279ffe431c209841506520f745f58c151e3e0d3c10681270bda190c70489df13b2) (ReplayFast.packedGroup 6 0x428c4ef88e91e3e19d4864ca4f14c217f46ef8a4aa1472a142fe90a28ceb0f7419488e9069e432430180e3030a2cac58985510ce94326410832907ba23a48588413082a429c79650bd8eea2c72853c6010bfa3d643ba8b2aa07b0f747048ed92079412e1ee83290702412c4ef88e9069e03847c3504b86520e0485383dd1c1240f640286010bfa28445428a4f16561d2c6368f5893af127c3ff829b0022275c4238647207a20941ee8329082a104c5048a7d148e2aac2dc839f0fe61c0437d8b091616085c34e8c9110f242044ef8dc911d21af46f8cdf106a540f641283290702429c1ee84150826282453e8a47207a2c142f6904b1c1140f62e28821148e29f450483290702429c1ee8b01207a277c4f188e912be260c1a78f1f1f1203547ac90790a4a41ee2b985aaa07b291c53e8a0920f623a481e507b9c1218040258413082a0e0483d8fe51caa42f2861ce1b1615275e32389d6a18309ac3d150b786161d2c3ce50b1805600b41a950a5814e1e8a851c0a9014a19d284ecddf1bea382283fce091bea19c2825c9df13b2278c474891313060d3c5dc8f1f01aa083486449d78536004424f904b13ad1526054854893af20ec83f89d6a133330c49449d7873220ec6d989d6a10b127483e50839e36387c33b49d7957216e43f9882508261054208882107ba0ca40298b1d21063724474895f13ae2d3c37b8b49042e0d4c06881510b3a042423885ad0fa21af2841ca99144a277c437508187ba382476c88050c021d3c436504b8536004441d849f0732412c83fc03f00762984833c5b112c224bc798504b9b660e04194882510421da420883dd144a2a6458e804b2096419c4748e5512be275c5dc89dd069e2d3c105820d169203547b486cf093a11c42d590b70ae6246a833ca99144a40f2825ca99144a20942088821207a23a44eb89dd169e1bdc5a4503d93be4262809c5690b553f5e3b8879a9f7b2d944398fbd11663f5a7eecda31619127e24f8fdd16220a6c24f8fdd00222cec41d8e3516ad3f961c08d471e3e2dea7eec011053620c44168b0d1c6a2c12784c1d116d9127e14d849f002121ae19483d920fd127e323849f099b1fdc588449f907620c4232cdb316ad0a6e14d886b15a62d0c24f8381099a2cb42328b430bfa38244f1898313b22f244ef88e912a60f741948f09104a208c1e683cb18f61934174903c9e132a745328a2916860ca420a84131df7191c796847906a6161c825804e899b21ac569829b00221ffc24f8b430702191c42083dd099a38244ef89e311d2260c4128413082a208454e8a65153e28ac1948f2d08f219cc1a988790416085c4578b4b03aa05ec3bc8fdd16a11336435829b15a6127c1c08b430c061804323882508261054410857b153a299451483dd0652133483388e912be421224fcb4315a63bec24f8c729df72a745328a2916862b4c1ee832921822ce47848643186a382420a841313be27644f188e91226260c5dc834f1e3e08348658f2c92372134027486b853621ac52b8a19151a2b2c1c1891b1fca2c948208efa9fcb15ec1c185c5216121ae435829b0706191c84e882490d70a6c8408a3b13fa29c4435882518f619343ef8fe507ba272461d8e09100a18048095081853640e4840849f186a429459150398bfa37e224fd0c32072127a840c29b2106190c86090810fbe285454490a2a18315ec24f8c72a10715ec412849f21824202839c5690b5612a458f50578dea1d443664bed8bde2fb2814c69f16953cd62a88ddf031219da78ecc7d1ea90a6e14d8b451e3a3cd4785501b8a9a1cd43cd4fcd8fee3c2a78ecfcd00212fb60ad85d28c1f174c27585d88537004432390d10c8e0a6c2bd8bed14d22a845168ad51e3a406c1c18aa114d22094209841510421f7c83689c9138e27446468cc31306415c30781d5115e224c84188789e3b2fb456a80111082191c14d857b20523c7459d502995aa0e0c69689c9191a351c2bd89d1130641b42e2860f138e330c41288211d120e0c6468d47190e28b45508a690ed21054194877f19fe013c5a686f50dd612742d8811f21be118a7a9c04b09893a263bc8b5299ff1dfc7a94bed8c8e004486c8647002233fc7448bec9faf15247eb4bed8022191c67f8beca0370e0c4128413082a3d544e489d118fa32344c1905720e617ac33984791c3d2fb641290290706104c20a8f551392271c4e88c7d191a330c4c18bed20ae3c6c839901b10e622cc0ea90d38cee13c4339501b9042149464c81d5115e224c83e4cff870620942098d2d20da27244e789d1191a24fc497898317da351c78d8db320521fdc869901b009e2dec2f5867109ce17442ea83bd19fe083460a501b9042406c870c04b2075437612d86f29e2704240974463821a21342b9894108c616aa744c3831d121f744e489d1191a260c5f68fbb1e363c4a86dc25506e9434e5828835166d3c7669689c9127e323419485711e3943360c980cb01fd3c4e4108775104a104c20a8f12a0af2094209841506520f6c7678f2d069d3c4e78988731d9e22cc86d502b86520f641858f1f11d6239471b8bc9203a1e72814ca61106a291a798c03f00723cc4525501b960220d458e500b841a3ede07383509d9f0ca47674f53842e3d4a14dc01105362d145a18fb71f9b2c1c41a8f8a9f6f2c945658a8d1432295c19487f71662))) (q (q (ReplayFast.packedGroup 6 0x17642e8815f02b617c45ba505986520f6c82c50fd89061d147e750fb8ae243e63fb8b3689130044244884321ef43b487ac6510fee2c12876cdb316191226029883716b22d5c1e0c489164227244e789c713a2323471b892f1986320423290f50706323478f8b571de2194459d8abd03d218fc6468a2d154229a41948411103e0f0459783970b6e184c0aa869301a21504876834ea1eb0e0c5168aa114d219a46cf50f39166075a878cc310a46131a6cfcd4700963c7c32d865921e2208c3bb887316ca22cc7f281d70a9a367c09850f1903e3d642a6879b09ee3f8a877c383161d43b63d183d7060e112a1e0c659191a30241948f5b182241141e044899eaa2d62008c01105363f14244883b15b143ae25490e98db61f442d550e78df61fca244c29b15c2191c24450e5a192436443690e38c021d2440150d98c0643461f08806891312244124f098aa2377c7c486770c063c22244c82105362afc57084891f8a2b9c56d87750aa229d451f8a0121a227844f18e3713063cd47c48f590e960c2c3d250d18826105451f8a750eea21f444b88790ee22b943b48a012192432c72a895f21b241f424e8f69147a180486850d9a1921dc457287750ed2154453a8a3f1402012c7f184c7093a3da45718a3d08fe43463018f58a19726047288f8910d943261ef90bd8e96201284ccdf510053f16244829b15c2191c7e242ed85c60bb413c506b90f221f446d877b20d6374a7e2c82515c2191c7e2506b861e0afc1ef88049f8b104c20a8ae914ea28fc5008ae1157e2b6c3ed89c913a231f461d89831ca23e248358fc50a9541ae3ed89d1130631f472889c918763e2441089cf125e314c20a90e120d5424613c827705760c3a841cfc51eb1122614d801115d612244188ad89f571bdc366448985362bac008848921322b645748ae115ba2afc53a8a3f140220d457386470aa21f6c4e88983139e314c71b8fab1bbe209441085ff21061dd47ac830b1e020b0c3d250858d5208fc36e448985362ba455f848915c242643ed89cf125e004456c883515ce1c442a8909115c2154402584c7093a421441087690ee21bac57250a788d613fc24a509985362b6a48ec91d16f6085474a448985362ba45708abf002212247888387106a2b9c56d85512123428c14d87db13a2260c51f8ae12132420a244c29b15d22b84008848915b6424457390a38c8e3792244c29b15d228fc5708abf0022122456d87df13a2260c84c8ad9106a2b9c2a89082a1330a6c8175083904a208433b841508261dd40c490828913179c357857b14ea28fc57087df139e27444978c8115b6012c56c883515ce15442638fe308b211c427a8489123a167c06881330cda209441090e1009d424641a8ad8a10b1fdc3218adea0cb12a425f5063a13212fa801c3510b1a082c801504b8ad6161281ec4a120f540ae4498849094241f27a4d08f1e913f0e068859e9c230b8413c49d78c3a166a24fc9a1127e17643e8872c8537004414d8061093e20ec583449f80c22d0424f8ef08a870f74761449f80220a6c030849f16822d145658543164a275c40f8e1113be278471b865911d2295c50c8a8d164a3ed44a983dd216e2c942b48a8d14ae013c50c8329162e41442c28fbd81c611f47ac4fb58c0a181c85b8f589c230f745468a1914ae382440286050c0e1d2c6f8c6591eb1275e0308b250536104c20a8011093e2d141ee8acb151a286452b83291be2275c4ef88210ed21dd43b8804f10fa2cfc44b895f164a21ac50c8a570ad2238c7088b3d1e5b085c83190089c2342147b449d787ba2c9452b8a19151a275a6f8c3dd11de27944ebc8211c1220143ba86050c0e1d2c7ac454380220a6c030849f108e0e645a08b4507ba2b2c19489d7103e150c70489df13c2372447489971c6e384455985b90fe63cb459e82170e8637c2796c6f7162e32e459f4e11903e2a3450c8a5706520e047688f1f162e19647ac854d0e921e6a2e4d01b1eb1150e40f83dd0652179c2a18ab30b72166c0688733100a3a744ef88e9069e09ac1a94543903e2a3450c8a5707022c5c2a186550b9217e42fb804f20562dea2a1c04b0702207c2bd8a8d1432295c19490b513be27844748e371da23c7c8598c110a8613e43cd49d785360044030849f108e0e645a08b4508220f7456583291042275c55985b90fe63f0c59e82170e8620144ef8dc911d237c66f88fce93af2b2c4108771167e2c5c3b48381009628e459e8fc31ed21bb424e82591ea211c42628929198638441bb449f90622c1a030c06105360044561883b0c8e435a030c49f053600444eb806118e53bee19489d917920f2c17483cd13be23a4858887316ca22b4832856f1e66058c10690589ddf124c3684cbf997e3822030c3dd0652105420980611606282453e8a470bfa38244ef89e312a623a44c18efb10d70e0468c40619076191c0304675997e0d3a030d04b0cea40f44f18983219240f44f18983214620844ef895f11d2104c20a806100be21ac79685fd16561dd4027888d2121018681e89e31306428c410832907ba277c47490b11caa254c8538eef1f7a0184071835304de083410b90cb1f6a42f40274fb592a6247479988e31f6a162a865d03b0b0e3ccc0274fbd90420ca41ee88e92162104c20a90cb217a3ef458e50cb9f12152a853c603214d19d681e89e31306) (ReplayFast.packedGroup 6 0xf74194908913be27644748bc917720d3c1e583cd104631ec10680db03620ba443e8feb10a142261ee8e09100a1814303832920b623a47f5834f01b641e282dc8fd20b541ae41e8f40a0b32a645128a611f7a0f741948669082a104c52085bb0b6a2ae45958b1d10d6038432c845f11da21e44ef8c81115e382467e860703ad3ef67de85bb0b6a36cc82c4ca3907a3d8a429c0a514da2a146518a80805300ac014885317d642244fc5061826225964528964a0b30f741948a61144a2a6455c8b2b163a0e04435856908be012c47588e511b2277c6298cc3104a20842d5841508261b5c292906a9f7b36cc5204efb948e20f484d4df1a22229f25f1d11114112e168888a469483444458645c985a20c8a239c3c907ba00448a4914b22a228a45328a9d14821724328847307022aec2db8b2d0cb619645c28efb10452e1670490c90c0e18146f84473a2a2172454e8a6514520f741948be313be27644748bc9170a2ee41a783cd223e31ec596820d036211cc5b24be3a2a22f8c2e4ca9d14ca28a440f86510b920e0455d85b7163e2cb432c914513be27844a98e37216e3ed46dd8fbd1b21395e0718f588b93207c54e8a6514520f74194905913be27844748e3717720d3c78f820d1cae2cb47ad8b1f0cb2172272bc6591cad416654e8a651452416482fc6592289328e070886b194633f282cca9d145219a459685b7163e2aec02590b494832904778914a9be32dec8944be3953a2994514866917c6196c88f9060970b0f741948bc9079a447c63d81b120bd29068a58df10a86277c4748651229645441c08abb0a8627644f08e3713be2c3c0f4881f153a2994514863f07ba0ca459c865922ae45542b488d914821e6c3a4874b1eb2430482c4a418ad2299454e804f1672254c51483290a821a4c30c861514820acc82a84ef0b163fac3568b84a0ab013c19490551eb14556596861322a9455e2f391558d26150473a51538e861e6a6f8d14b07ba37c447789e51d8537c68a883dd177208346f889d90ca20ca41a780d1153a29945148b3922062cb406d86590ad2013c46c86ab109937c678f8a9d14ca28a41ee8e09100a3b3c3a48df0a2a30f741c187dd229f27248a6cc3b1d85452e1ee83290cd22d545308a2515323d5483689c9187623ec402905b2083272461d8e0907ba201427c8c8d07063b3c7ac8655208242aa8a4c3c91b66452272bc413082a2a74532804f08e721f454e8a6514520f742db8b1f157603547f288510e92153423988051cae3f8a8a4c3dd16aa29845128a9907063d5483689c9187632347048805104a208476784f90efe3d628a3c5e71c11451670490c92287181c3028f58a28317dc2fc8f58a27f276489ec9130ba13e463ee85691f2144ee48189e4a273057c0ad80e6a26f0ca41ee834f01a238242f3859aa26b026c08d4df98bce37e2841c57107061f744e489c71876330c70485ab031a17dc244c4a521050f2624483c8a2671624898cc1f122944be0f486949f6315a45634489817a00442448fb121ea2c42812c3811cbd3ec68128b571f624442896c4690929440e309859a9f6328b45508a690cd216ec2da8abd165e2c84070865b0cb2447c5b2887311663ec44768c1f190234cc67e818903ad3ec607083811eb63f940eb854d08fa33f47d88fe2a04b440c81291110b6a16ec32d86590ca244bc1c0912ca25f19a43b6912f11d623b45c48e3718a6307c6408d57214a448c88f8ab5164e2c645b280e11a66406c4a18cfd03121832897c32917d61db488f8823225e085c6ab8c15130e0eec5cd8ba2a25f29645488ab5164e2c645b28fe508be26bc80d500181c24002812d1110b7644bc1c09024a25f1944896c7f71561409688885b50b7620f432c86510eda0d2c37b912d132a32348128822a25b1fdc58a8cb91669409688587f706522fac78f8ab1162a2c8c5298b351a8e15a407086a509523d641a8854d204943b61eb8c1489131224876445f809615a407083810652254c72e88e911c6162409783511a8e3c7c23e845f021a41da892c6950d3614bc2b14489817a00446d98488982712046095111907a2fa287dcfeb12be15a47f488e3021a1ab44284d57842e355a498c38101c2120449850d7981e1622244cb57107a2c7419490fb09122d2410b869f11b2261c5da8399165616d43f84489907a386c7b18b4e817b02f41e4d0d715aa19443fb8ac8878310541e440bd817a43dc58840bd80a6122400880bd22220f045ac5111802236cc8889124a2570eec411512996ca013c6315127971222da892c6510fee2ce2891c039007a296410b8276a243038467e50a58152429288fc41318c5313e3ad8c4ea23b12046a9511ba032085c5485119955e445e0f48397089d44463fb83830fba194431f876d1046442c32c89c9191a3eec1948beb13a232044e7892f1c6e19a458a8a5320363d646cf90c715622c8c0f485b70c4e1a526e7cdcf22213f2601980371426189c2d04dcf815a02c46e7869a817b2d5c8818b5507061f744e38cc313920ca44108825082a24fc58e8a99144a298487d85ad0b56250425085250e3e3f2405e87f70bb22cda88ac9ad0f35444e2b5832901b6057c43f5111815a02c434c510f8c4e166a886c03f007616ba885c7f7151144262778f58a20f09ec882c27705be0c3a881c65121f14406032894ca1ff)) (q (ReplayFast.packedGroup 6 0x32344a0834d0d4a082c716cfdb161522fe4198751103a179c3ee89c9191a0d341058e2d0da122861c1841308221e541ed83d9109e22fc5a68c5f1eaa27244e88c09191a320469985e7114134164108c910ed234145a94df19eb2013c27a8f330b11341637a86eb0f8a1b4c2af8469092522862088c5f01c20ca41a8820d04162c4441f8aa3145e182c7ed8b531142208431f8695039e3de2450ca2d154229a419487831eb2013c79988a12005182e41f860b0ec122fe3ca841307b2213c682460b83ce182a427c38306521abc10b87dd1392273c4e38c87191a314c5f583512246036c2c0884f128222fc46e86a30d3a37c2682c8331b9e0ef41ec83db110e18fc7968b09143a296450f8a910fee34146428b33103a15ac32a85e71eb2133c2eb8f1d12d53cb61c18f2d1fb327247aa4f2d90661d4440e85e708220ca479686511f693ef64198751103a296c73f831d08a21a243e74fb58c2e20cc5828a17156239fc0f48fa1863a1142796cc8d18120384801488787063d5441983bd07b20f6c20883291392323449f8beb1042221c2f386171f2e2ccc3a88f2c9f2f15ac2e94f2d960a285c63f4887903a1fdc3a88b3314b22a442b5877f0c1e3d621e0c411057600441e08a2b153e2d645968b0f1066189c2cd8887185210042af869b087e07a41bb888d819203fa443c833103a221c64243c1857600441c183c10c7e22345978a8714262c0c4198d05190a3cb47ea8b271132205c614855f0d213cb6597838307ae0f6c1ec83bb11322c9c3ee89c9134233365088a4f150a207c3fb8b230caa3f647ac489990662c0c5098a871422293c5428383082a10443fb8b23103a195473f831d08a21a243e786f50fba3e5c594488d87060ca444688990fba0e0c19489c9191a0d3c0689103184f194459d48998706309a446c413082a10441ed83d907ae223431f83830f2a19a444c8aa118be2c8402587dd139e2744629892f190243c4439808b116623840eb830f02660d2478048999066189c7e4910f1b9e1a54666881c87830e0c15d832900220f045508a851066189c3fb8a891132309a72bc751103922661c1832907ae0ef440e87511522085c7d08c2a87830e0c20882bb00220f047ea8899165e2a1c5098b03164e20cc3a88c7f07fe30a473f855f0d361a4421f844306ea33143e586e7060214f43c94c7f9066207473f831d08a21a246f648998706104415d832900220edc44c8c27162220fc63f8abd03d20e5c22982d1081e18a407c869b0d2a440c0a7855d022e199a63fc383145a29a419487dd1392271c6468cc3069e0d3441080d1041a440c2318b3a984f189c2cd8b9381a242b244cc3831faa1044194888d11322e4c62f8627184d317e5888abd107e445a5c9cf5507060ca44e489c7191a330c1a7834d1042034410684631725149618e87ca88c715c42d685ab08c6149402743c18706104419483d7111a226463f83c0984f20cc7e48dcf103a1d44642859b01f22ad244cc383184d22364f68a3314d2293c52388330c4e2074642859b110f065c305c4510f7a1a6a1e0cf5518be20844b583bd07b20f6c1c18329139232341e0860b009e3d64446860f0af215dc07390df1099182e29085710bb10f0620883d718be221c1ed86691cae013c4a1860b0781221e5978aaf160620cc88b43c18f2a0f6420984150116238418783db1eb22724646838306522e4c0688351041a20843bc8413082a21f43bd88731132271c66189cf18a6272483e8f2d078221442ba8dd3128212ec25c87130e3e221a796c00d0ae6435272bc821082a14941ed83830652271c66189c9191a41f42d58895113215d42b9888d2016215262fcf55104225ac1de83d907b6271c6618c5f1c6715c42d585d90ba614942758f589be30924187827298bf0f6c1c18413082a0ca43348c5f009e21cc45981d71c6603445c98df09c67274464089c7198627246468351025a08342314df1965e1fdc5914b938b360f26313861316750aee00883c903622b4415d8ef088e703846968b93069d0aee5688a3b13fa29c41ee8329158611cc88885bb0b6a2a9456380e11be2207c32c914513be254c4748d3306a6450c3a582bb1d3937c62098415065231b443e914521f6277a6cfcd1d10092f8e0fc821c88e72b4c68e854315a107fe2b48e330b5906c61e4801108e606c40ff8ef0970b3cb45b24853907a29f20ffc1b11f7a0f741948669103e2e142dd85b510a607fc1c08aaf146e27e432c9145009e277c4f0895311d238dc7da90b720aa41443a48e5683ff0ca41ee88530fb200a45f1865903fe23b44778c8113ca451401d8039146e038409741ff882610541ee832910d63d6c5dc834f1e3e28dc10680db228645145e981fe97c70ca41ee8853155e293c5898651009642d44ef89e11cba23a472a8e371b3d2e167de81b120b22f8c4ef89e11c6e2e146f8873320ab207c3cd8c31082a104c43e832907ba23a4858881f1f6a254c2b488e320aa13bc2c58feb0d5a036c428505586520f748588fb5216e41525f1cdf1170a2f8c82f505983623ef4844881f07ba0ca4520854313be23a43289059220603441a9826b0e663a72844cfbd03620f741948a410a86277c474834f01a2440c3289059a2222c12520d11116050ba685986551eb106c67de8a61144a2a6482c8a410b7616d455c8b2b0702) (q (ReplayFast.packedGroup 6 0x425c5a6445f878220e4588884f165e0e645518a2d145e2a8453484110652317c227844d0702073c0f3831d00f213940708b2108be15a467e89a3113a3024646858910d63f941a884810776013c1058b4d110e1964682484f8b6a2fa21e0c32907820f5c4278c050b7622845558b0101c221ac2b488ed183e1624238848116121d4438086ca914316ec1eb88390822382c45089fb069621ac2b487010df6239446c8a1f0d3a288a450c5bb07ae1fdc61488a1148223944768c8118262ad4558856b1e45304e1c080e1182615a47914c1396320e640258f1306ed29064358ab515622ab434f8217176a15ac89348a190721c043f7843d1989213e1e08839109e38641eb88391f92327452088a11616397c3f683810e022c2410b8c1511d62e245f9893188e2165a450c8391b9e30a42af869b087e1fc21e0c329078230142dd88a1141629fc5558b01070203842b489311612085c609493190721d44380881d0d0639fc3e782cf0d9922862dd88390822382c79388a1143e27ec50782171261228641c8f57114220727abc839190a079c1cc844e9e4f1c047de4c0590720ca464e8ccd1616397c3f6838101c21c045848b01042e12041a88c0517e5333641c8be8878320e41e0884f8b6a2c0c3fb834b16461bec3cbc6511f010f0641c8dcf1f9229048878627103a32143f681970f6e1a6a100c2bb0f2a0ca400883c1109e0f5c1008a69154228b45888b5907063d544e489c7191a330c1a6834f041a03443cb8b2f08e6036c55e81e9072e014c590814b0ad204247f485af0cb2128448d47979eaa273c4978c531392323483683830b6e333455e420187ae0ca41008a2b153e2c3c614862b0abe1d5c3cb8b2d1e4e2d2c10b87f7167215ac34f88d9130e2ed458f4f27965a20cc3fb8b390ad63c9c55d8ef717aa199c328853d1c361f1437a8b509e4f21ac07088e511da236460f86a50b122d446f8c4711c491e5e3ab83290b6e1fdc55d8b390ae20e043288e1b16a2118c5a582171e4d118e2488e24840320cc1eb841506520e0c7aa906d1faa27244e38c8d19862fac1a6834f041a080486380e101b6118c5848a59143e2a445498ab507fe30a40f48e7f09ca157c58c869710da18fc815446387060ca41eb8f55139232341a7820101b603841a6820b138e330c3a88fdb08c629f45238b0b160215a425490470f2e16ba231c38306520f5c7aa89c9191a431c1a689cf125e271c419820b0ea23f6c1eb86d11be211c401b8c2909ca33fc231803f00723c962628a4a99ff02a4051908688c70ca41a780db17d63ecc81f907884030f5c1c183291eaa2724646834d041a2fac4e38cc31faa08045938a59152216dc3fb8ab5166622fc231420187ae0e0c1948f55139232341a6820b17d6273c41984150ea23f6c3fb8cff0da237c401b82010b6e12446148aaa84032a145278b2916461de41008e338caa208270cc6270c56185c2708a1318522c0a67fc7511fb60ca46468beb125e1fdc36884711be233fc53e8a4716162c1458082010096129c2624df18122023c3c98e1899ff10041ff87510da200dc3fb832907ae32341a780d51a8e2fac6148eff09ca2a145278fff1645213e2088795109e2d6462f83831eaa41b44e489cf191a314c4978ccd9a8e3332443c72f110d33365168aa114d2104c20a8b210096226425484a510fa022c3bd88e1142f0c3c6e94899898e13146189108909f1044194884f161e22647928b2c913320cc31387f7103a2ce42b8872f0ea22d2c10b9022909f213c44c48878efe208428f8728909f41b4863838306523d544e48c8d17d6104442785e70d0e185c8028887160a29f4523856b1f5e3d5a443c61709c2179c4198451063a39fc50b91170ad637644fd484f8f2a104c836884f218e0e0c1948f55139232345f58c091066104440e87f70ea22ccc52c8a9115263cb42b580e108e625042c388870d5a19546f848a18d0e333244cc83311322c0c2db86270fee2aac40e872f0ea2228244cc8330822226431386870c2e13845098ccd88a20c7473f489991323d544e48c871066104440e87f70e5e22847f78f2c91430e0c1948f55139232345f589c7198622847ea834d14b22a4459988bf041a118e231882091430e0c7aa89c9191a351c4d08c8720da0ca41de83bb114222fc10b86c1199a0d4463fc4711f8522fe3288b3291430e0c7aa89c9191a351c1948beb138e330c4e78c53127e321c83684151042228410b9019224633fa450ca59152238cc5994899906610443a8881d0c4e185c2708a13113231fa1e0c41105760ca400883c1114228ac54f8b59161e20cc7928c290c56157c3ab88be9e4b20cc88b8abb01c20e043fb8b390ad63de45a582171e493de654f87f716723ef437a8b511bdb194470d48a188220ca41db838311420f5c2398ded15462c4455e883f149307a41cb845305a2103c0ce8a489bdb0ca41c183d708e63f546f688331b9e2c2450f8ab507fe3de40f48e7f1f6b157c34d4ded902e37b27bccc29006200cc4fd8f1d83d20e5c0aa4ded8ea20ca41c183d70fee37b4582856b1e3937b63ee88330ea2373c1eb89c9191a0d3410586d1006e30a42af88bf8d221a6c31f84431bd922861c18411065222847ea847318be20cc45f8f2d9612445c55a48bf9066373c194838308e610443a8881d1f6a15ac45f4f1d9fb2) (ReplayFast.packedGroup 6 0xe0454e8a6514520f7420984150652382440284f90e4223944768bc9198632044438cfd026203744a185710ca212242d5494389f2182485989710572229c85f83d0910f06240eb88af116221e44a18659094a3b2c304472187ba201470483811772351c1058a2e87830f0472f82e99eaa2724646838318763824767832907ba0d3c858880520da19a417485b7150a293c5898f1321550ba67aa89c9187638241ee880509f232341c18ecf06520d3c858906d0cd228dc5368aad05d229021e0c3dd06520e0c33484730781182e30582bb00220edc10087ff0532102441f8dcf07ba10443908a491a091c8630582010e42221a305c2bb00220edc10087ff0532102441f8dcf0822182c5e18a4915752f0e1008e5f0706182c15d8011076e08043ff8299081220fc2088053182634845e14c8b83d20552609c409155e0e5c0f4845302aa0b446454bc387060edc3ff84091786304a645c19d081d304e70483dd100a13e43978383065219a48588bb91e3e0d3c767820b01a23f6c8818e2d1e3a304a305c2bb00220edc10087ff0532102441f83dd0826105419486690702182c23980e110d6299454e88e511da23bc6618c8113ca38242f38607163e33f40e781d70d2a22bc31f8879094a404a305c2bb0022080414c838107ba0ca46fc8b2d163e182c4ef88e912be2ee41a7820d01a203548818b39145222862b88651114220842d588998dea3552305ca9d14ca28a4334860b11ca330c1ee88050e5e38242f383b70ffe047458f804b153a29945148381082219a47938b5119162262793c409107e3f6c16a8233081e007c7478199149a1a52305ce0907ba201427c872f07020ca46a38bb91e3e0d3c436820b041a42cc06a88491fb617142bb860a9bf30aec00882010cd20f0679383c08e430f7419489d310d50a6614c8411057600443908f57161e20fc6fc4f578402397e1c183dd082a0ca43f089c9139e431c61d8c8d11f624bc704880521620d3c2f986050afe160c4a08cff20de301638d83d08e430a6410083dd082a0ca40088669070211cc070886b11de27947048805180a2c7a14cc20107ba0aec00882990e42317c68285b7165a0e0c72f4d0595762ad4666c3831fa9317e1ee83290cd20e044e989dd21623c7c1a78b4b14b22a4458c8f55009627248208c3b210642d2390c6690e422c3c58185b71e4e2aaa390c3dd08220ca4334883f0e4244646828df90b6e3d548368a3713f229b455689c9208230ec6468e09100a0d3c7678a41a10642aa390c6690e422cb41e0ca1120da0f02390c381107e0f743348f27163e012c39088ef13ca201464588ef13ca38241ee880509f21cbc4728cc3153a29945148411065222645a88fdb148203748598ccd0ae2236244cce0900960e0462f90b48e43012c54e8a6514520e041ee83291a8e2ee478f834f0416083406880d51eae38244ef89d91caa226454f8a2b0ec218a43904f5786520f741a780d1177208341058f1f153a299451485e7145e20144ef89d91caa1c8444ccfdb16a212a444c472197922a745328a9f145628a441f84110ec2079c22881a30f7a055c34b83d10c7e20843bf8721009e23642b9884c945f3c7c54e8a6514521cbc27c8fdb145d3c9e1c083dd082610541948f5520da27244e78c3b191a24bc70488052162351c5dc872f09f2082c7ed8e2d00963c9c41090f106520f747aa89c9191a0d3c0688c3b1c12201427c85e72162273c497906d0b3e422c2388f59007e1312793d0e10ef23e72716ca8114962c6c7ac82e919210a6610083dd05760044334829921de29f45238b0f14123f5458487e1139230ec6468e09100a2ee478f8ecf21564504397820b2082324471642998576004441f820107ba104414c88871e5a34147ea8df8910f0044100888713a70e041ee88ef13ca274c3f08f239aba2d2a443c3dd0702397c194866913ba42c478f834f169629645488b1901a21f840259103110e3c4e82090829cbf2cb47ea8b2685330aec008883f0402104414c91191a0a37e43f089c91876323489b4df9a22e2aea682c37f0706113c0f48aba98272aec51b8a6d15621944841445f806600dc2d0429984020e0414c8033006e28ac5098df90b410a661c0829911de274c22f87df1659117e0088201053223bc4e983811826117a666c4f905d21c4e389882098270f7447789e5100a304c7044c5f977e4502609c5e7082a19a484a8c0591de274c7aa8a9d070223b4640909f009613e467e818903ae22c46458b7a9483012c4768c81070233f409781cf02121144747831d0465117e3ee8b1e8533004415d838104020f7420883290cd23b445dc90b11e3e0d3c105820d01a203541e091030532117c7ed860b87020f7430589d9138e382440287dd09f2299454e8a2f96a2411c7ac460b8652330c46c860b0096221c450c6510b5600fc25484a1094a2a5448d488787022ce45448d212169182e58a8a8114962c6c3538bbf1235117e41f8dcf0ec218a430543c187022cb45428a4f1626012c3ef89c9139e410461d892f1042382485a90e122810a6641f8dcf07ba0ca4881859b0bce18a43128e090ec201e44ef89d9063a31f45e4845105b61a2414c87cb07a21da43ee88210b9a2ce2100c2bb06520044100883907822c444278b2f08be0f5c66685bb157a2c84070886b0ad223b460f85890902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ec1eb8017002a004c88b845112e6073c025813302620d24084827722fb08ec1be4df99bf2282a762c25d06f937e600b80150026255c4b3911922fe25ec3ee89cf17221de48428ec5144e27244d08c3b006e00d4368872f0ea226cc50786a510063b8c1ee86db0dba1c941f183e50946129c2758df89d8b005c00a801312ae259c88c917f12f61f744e78e370f2a00dc01a87710362460c8be8ec51c4d460e00b80150026255c4b38037006a0c24762879ca2ff00cc01a838d06c944661bf8383223145f64fa89ed104630c441081b716fd255e01b8017002a004c01a895712da26e48bf80250fb6273c71b8b91141e12a4368872f22f946062f38802a2fb0e54018803522fa0a3c11d87710dc136a65098a0f006600c42e085bd0ad212a40f48da90b5d45fe1ca8703211145f618387710f3945ee1c783649f4b0bac4114df9934227d44f6802710e221b446884991bf21cb426a8851065a3e924abc037006a255a8bcc5170aad410e24090431a5d45de2f98806a2eb15ac2f98586993b20e464e50778bfa3822109c21320ed45ce32c84a50b553c1e4fa89ed004e36ec3608f070d7945c637f87f29a9b03842b48e59069e23944768cc31902353242dc0e110b634ca8acc5bb22b145be3839088a2db1db45d1516b8e9a3f3c8b4c4f5100542f61f190bca2cf0eb464551658fbe349669285aea16b42d450d51639c0a350a8b0c037006618742cf515f81c227d40138dd90b12063c27a83e987d2215c482515d906a33c205ec017002a004c05e897aa2b712a434e8dd0a2b30ec46455157890239628aac6051005322e0198031191545462dd8c8aa2970d94214836688b7116c26a5149806600c421684290295450e2b59142a0bb192482e514590ae24141f3514381c2279289bc033006a44a61fe8366a233198c50151099b2a286a769c4151da511ce1c28472a1fb15ac2c350fb831e062c6c850f18eea311286bc65918d943563208ddea18f0f7477150c1849e107c1bd50ab88f2208441289f513da009c40f82ef1ca242ac33950b5802e005400985e70bfa384c4de46b19876200c60489410d621612858c7df135142ae0d48b6ca1370e0c10b90958d3e36ba844c031006a4222845c2171b5d422618f8296a10f20f46495083873e1fca837c21713ea27b401390fd20822ed2836c6a10d46212282fc06f006200d4149829705e60c9282ac21720a941662b7856d16e541562408bb506a21f4486b4deb802e005400986fb0e0e25b46f58966a0a30ecc3f850438fa21622820c6a10d462dd24b2c965025d40fe254804b01c215a447588e511da24bc6618c1f1902131c694858719fa150431f85e7039e40ae34b87e50d2528d651a834ea047001c4d94e078ad2381c694501d8902085c605500b89661bca802c6df021e3e32801c74300493ffe241847b16e93fbe2fe88069f9323644ec4fc3839e19ca7dec6a51c7d3ece10c8da09f5f0eac7c1c0fb06c51d9e03a80730ecd3de62d78d1b0dbd3d5e254804b0dbe1e663cc84c69e4f12ac2568b669e27100c20280789df715ac7c14e5f93be201272cc56901c238b642d85889c4f1e6c5fb87dc9bf30b940fd82a29aab08bc3664d05990e26b2668c69f224e355a48ec553123a252262fcdc911d2317635d8c138fa60d320dfc1bf03d52f0e89386b896e708445b94bad994a2e164118a418476389a4c9c3e30cd71d3c40245a38d460cac4a040078e861a743b88823104206dc4c985a30db62f9c72c89951336265c01784f5190e30ec64089af17662014852879b0f3a063c160887510e201944368c310cd62384447894d10f20c342a98007007600e401e8a571bde09ac24080e91ce604bc77d8a648b471dc441189930822208434e8743148226bc4d68dc9132e31f461d8bb30d7233446528803100a08ec27a818f058228bc2d187db11c62a7419e8a7514930e4c1ba4a2f807e28ba520c7711042148c254803f1046264c0db869d0e8642943cd8879128e290435c8b8913c2200c278866b0aa5290629184ef0c8e154a517cb7b1285264e3b8874305d60b8465289930f3927961ee85f313a70d3c60785869287148c450c1b716c9221e2b984a10b5d182e129839d0525139e06a832d069d122641d90968783166c2ce81a118b90ba67818bac85331b143638510840308041ee87ff0826105420882bb065200441db8299081220fc30583c105d228a45158a9f14ca2a745a58217091234142db81e9072e014c58f8b2d08a612041688317081e06840ce814b0212045c08a84e7110a261c4728513170a1af2244c2e916960e044e989dc85d30f746668a1d14b22a448218c5f05d10f061db87ff081220fc20883c114562a7c2448abb0b6e07a41cb8053165a114c1688317081e06840ce814b0212045c08a84e713b238242f98b39110a157432e8bd4910b006c00e804289cf2cb42b48b1f107e330c2d685af0c7e12742548bd516a21f0c3d986ea89132a7451483dd082a0ca433483810912038443588e511da23bc5e48c8113ca382440285f30c0a181c58f804b19fa04bc0eb88af1162229c5bd90bf203912261c08a9d14ca28a41ee83290cd22cb458f804b0912277c4748e5512be2ee478f834f1a8e083406880d511422ce4309859f08e21c842608c31009e3d6442684e70ae61aac44247218942129448d44898096) (ReplayFast.packedGroup 6 0x12e44de8a271cc21f944ff8a39175a32d414d8a06975b01bc00a801302360dc404c81bb04ba114c37d83229473004c1ba83791457108408d49ff802e00540098df922de25b481180248973286c01b8a1f002a004c00b866312f6120425c89670ad227fc4c78c1f0b0a17a42fe894b0fee26ca4ffc037143e120400b8015002637ac04f8fcf004a038c06d874720dd12e601b8a1f0902286c00a8013002e37e48b7896d004a1a742a88d51006e287c240898f17b64192093c037143e005400980170cc625ec5079159107a25cc4278a1309020384093898f183e3162093c017002600548ac89730cc625ec41e884f1426038401b8a1f090237ac012809f13fe37e44b6869d1aa1027e10b90550fa62ed2038ca0b013e28ac46a8013002a005c50591491366198c4bd8037143e12e44b38061004a28e44b18cb5083201bc0938a2306ea096c1918071107a2eb40848743042e42d467688030fa2277c375895f093a16ba5d6c76906ee01c441e910880e3004c3fa8453037601c225cc017002a004c6fc916f12da0094093cbad0fdd027e5058061006e287c0188017002a004c01a87e3139e2e4404f89ff0526094c844823b194a25b204fc033006a3a4c8ce8061006e287c3f189cf18a627246438a0b042e467c6d08037143e085c12f8a0f002e0054009872f0e7226cc41a84b91446049c1bb83750476096c13983071dd2114c0dd809e824f0cd420c841f0842281c04f8787232a049a25cc037143e12e411d83752343104466344b99ce612e413b519f806e287c10b869f0d7946760308037143e1f8c4e48c87002e005400980250cc6355c4bd519b88ee1a8435e519993da009c196832b1091465e0848f7e995f042465751958aba1f128c9cc310aad4646433804ca31f128c262518d99863dfa8c5c7f7129546260848cdea2cf1d34859505f8ca216b24c6c5710c8216b2030ca0b002e00540098061131a25b2030c37f002e00540098061137a417c4d4866312f60e0c4ff838513f6459c88c8e90931b005c00a801300c226f482f89a906fe198c4bd838313fe00dc50f8031006a1a743ed89cf17224624507831f095226341475189806e287c34e86d5006200d450787090952263414951678b6e459a82fc37f002e0054009866312f6289c4b9838113fe26e46fc916f12da00945d6884f204700dc50f869d002a004c00b8a1b141e12a481189b322c2252c2b886410ee238fa811c037000e287a5d6c037143e005c00a80131062408a513c5b91cc1018603089df12be31f43ed8a2b20be0054009801706fe01844ef8c7d0fb628ac331897b132e00dc5d68a1e80c30dfc01b8a1f002e00540098a271456198c4bd8061132a46245d6c973070227fc4dc8df922de25b4012877117594626030895d144e28ac82fd05f0822282c8ac8c731435446663c8a1aa0bf0dfc1bb81091efe286c8ac8a0a9fdf17f46dd40619416018400a8013002e0dfc5138a2b0cc625ec01b8a1f0832281c7f789b307ba35727f7c0150026005c1bf866312f620c43f78fef12ce0e044fd91590535018600a8013002e0dfc5138a2b0cc625ec01b8a1f20be259c1c08217137227ec8ac8a1b00c2258c88c91878ff226ca88cd159143630246438037143e17f480b8a0ea0bf289c515837f006e287c00b801500263a447f7896d2232009482f80071366452641887eea2330dfc8448a0a994b32940124fef806e287c00b8013002a37e44b6869d190e1c1c0128a0f090235426fcc031006a182e37f860a944f1f6c4e48a0b144e286c6fc837f002a004c00b803500660d7c4bd838313fe30246438037143e27d44f6802718f23a4488c896d0fa61f54196832b06720cec5d986bd0b0e13e423d85fd0bfe21444d9887122ba1d1c0124df99bf227ec1bf8017002a004c7f7897b070627fc6d489b307e2281c1949119006200d4215914906e20a3a88cc037143e005c00a80131d2225b434e856912813fbe1eb8017002a004c89b8fef136537e61bf8033002e00540098035070a26e4501913706be26cc6d4c3d71fdd289e4e38cc30fb215ec1bf8033002e005400980351b52289c6fc896d1372296c4b983851d2537e6505837f223227fc37e90889b53330c01b8a1f06fe00cc00b8015002600d46fc8a231416461c7488967070636a28c3ca0b19860dfc0198017002a004c01a841110461da48c3837104a6259c1c18387140627ec8a4835ea30f0de43798109093a45fe2b485ae92af094c7488957051d37e66fc8a0a9d270d945014df98fb200dc50f857b06fe00cc00b8015002600d452d8973070a36a6501913706be26cc1eb8e9294b736a464541ab835206ac412495785ea0c9205ec2ff04b901c609e811a806f00540098017017a28ac4ab897b006e00d46fc8a5b0e0a259c0d8896300e21b426fcc0bd145600dc01a87010d9d255e019803507260d9205ec037006a37e451186d10d9e1bd44ab87d9006601c4503917f0ffe20541b380bca2ff005c00a8013136645fc01b80350da21cbc00b80150026255c4b391191dc501c603780710ff21d928bfcdf9144600d401b86cf141e005c00a80130dea1b444ab917f12cd46161cb81e90895460e0e0811aa2ff00540098017006600d41eb836712f61cbc012911900de01c43b287e3139e274471b8c53190226e43b6879d0f360c1c2a88a1b106e)) (q (ReplayFast.packedGroup 6 0x161c4018807031613dc1628b7b16ca3e963c28fa50dc1468e0d9887ca33f155433b519d8fee248a8ccc0fb0b35463e35e87d306a139ce6df8e729d2f02bc0568e96988710641c680732316064c0cb83d508960bc46218360a3170e341b15187863e1f1a8b7c70722cf0e743f751618e621c928afc379017a0dda8acc19f1a06451e0108100a2130d941b0819d221144de1b0911987e60fd403c511786ca0d8436686cf033a1434884c2d900f1318e1708c62a1d31bfc60350b59006201c3a483e110d940165db8cc3216216ac2d887830fa215cc2ba9004a1632edc66190e8a157143c0d080789f4715dc7d141918bca1fec0dc819102e52dbe32187db139227446ff8e2b127e260c24184811f2e209423c8671035e0bbc5b741618bb217440d7818302c142262b587a6a0f72074837c59f0d920d9a832cdc911d2304c35e505f853e1cb2128c6fd04a21bb26bec74d1af9076e41d9059089e076c03c50599076415618e844ca0470f741f18907882e241c43645459f1219c43398545030e2db27f3c835063e1f3a7dbc02f005a1b027a9c6b318253c4e3ee8b951aa5153e2a785fb1b353c1e0e3811a85d3116483d401380260ba277fc0131e2522160098884989f004c62743c180260f02749c0131fcd3a060098efe812b004c04a4a5180262942049c0130125010e009804293ef004c4fb40978026025a022c0130089011e009804693cf004c4f34e7f80263a023b0c0130ec139c60098e7e9cc3004c7384c8580263212614c013185118860098620974f004c5d34079802601e26a2cd451df1384e28684949bf312542cf48278c86209a6f5c2d1064936a60ca81729aff1da43794ced85620b6a65fc4811c552eb61fe84331759329632888209917065c2284c59833607b260bc013008a010c1bc4bad832e0d8a450c51911412dce1b18367075208d252dcc7906f528e6241847b16e5288e087865b0b59287e3c286dc941708541078b7494070e5420c8e9093f70844195835092cf0e541bd484f97ba1622030c0e113d900de38387f4806320f442740278e0e2eea00bccbf1771004e018801313f60e5c50540138062004c501838d141500560258fe322f21312009c0271446277c5058037143e00c40308017002a004c1cc83951352259c3f189c9191a3eec4b187f9132626ca511c03100c2005c00a801318fa26e41cc90b09437271c509ccc313fd283e3d58696940f1bf465949f586423a0a013c013002e005401b8a1f006201844fa802713720e641ca89a912ce085c3f189c9190e32345038355069a03743e986bb0d7a13dc5094a0780c2005c00a8013006226e41cc89a9006e287c1ca89670fc6273c62989c9191a321c10b8a0713ea009c507835101ba286c3e886bb0d7a13dc22e8b7b10e2237448f848500963c0413b82df1aae0c3a50dc061002e0054009803113720e644d487e31392250401b869f143d283e0308017002a004c01889b9073226a401b8a1f072a259c3f189c9190e085c4fa80270fa60ca435d86bd12c613dc50783e5142721b48cc919b1309283e00a80170026461a503c037143e00c40308017002a004c07089b907320e544d48967042e1f8c4e48c87181232341a883550fa61f5419486bb0b0e0b14400915e93db120460b809e92f712a44b9c5710c8216aa331c5710ca234a222fc10f0ca63fa21afc4a909023d4a093c9c9190e2ed2038c04b231d01be2fc880680db195c412403587ca03741aa403385e6114a018c061006600c400b80150026283c09389a90fc6271c661845f142600d450d85bd06be27ec8cb8150806b117c5098017002a004c09389a900c201c43f189c71986282c0198031006a296c0f48a230296042403689b313fe462a036c0150026005c5058037143e283c4d480610fc627244e3866312f615a4646806d00de281c1948bb9218e1acc46c406f806e10647489117107e1c42036c7ff006e287c03087e31392302424085690b120054009801712f6036c6dd818d1876321c505806f00da0f5c207880508323a443a78967042e3c1a01ac45f142600dc50f8a0f0902005c00a8013024e26a403087e3139230242b48589006600d44b980e11d250d7e01b8a1f090201843f189c91812321c50589f513da005c00a802700260d7c4d9913712f60384821858d0b1213e42ff87d120b22ed21afcc3b181200dc50f8033002e005400980350bfa36a431d835f01c225ea443c5f31c5512e6227844b0f82210222fca0b0972221c22f810922320dda22fc4b9002e005400981271352198c4bd80610fc627444c189c7198627246468c3b18fa117c50748878b6e322a22fc887023a15ec0308037143e27d44f68017002a009c00989ff129645844d989931472117c2db8a1b0c8e3b642d690cb1f12215c3ea8575109222441088fb69473004c00a801722c226cc01b8a1f0bce184c4018a1b0e9a191c8554a279afe201a25cc017002a004c09389a900c21f8c4e38cc3139230ec4b984b90212289c4ff87fb1295289e00a8013002e198c4bd8a07002e005400989ff129645847099147136527fe2b8905e8973005c00a8013024e26a4331897b0af601843f189c9191a30ec01b8a1f141627d40138cb506ee281c2088d4718ca252c63991611366264c1ee880722ce431a093c071141e282c0308017002a004c331897b024e) (ReplayFast.packedGroup 6 0x244047808d1a6202bc0568d5907320aec6fb84529c87390c3ec857b237146f63a58805057a1e72824c3951d21149e293904897df330c5f751bb84520d9a8dcc5c102412f4e5e99174a36b1464293879a9b7336e48da51b78eee2d925aec6f916b939661c08e58a36b1fdc8da80b1015a1a5c04680910ccd46d630b84e0a3671cc46d551af86ca032473051ad83a219ca8d5c331128146a61be828506ed469e3ed8b950d79437e6048ceaa0a71ce435d4edf97fa1f7a722c115029537763a688029b9b17dc4014dbf847e214268bcc8d18760f9476f83549a0b048454f4c6d8ba21c544104b8392921552094c1290ce52d7e3a18d1693171ccc4c548658be6200a390c6970c7e16a62b48e4a8b4f39dc2fe89ad187638522d0c55109021e6c68286b88b3312a45f3451b998634a211ec0af0156094c1cd8294824336fc54b8a830e420424090851b0df21bd45398a9b17061f8c4e489d11812245c11e903d235221942cc423d82421c840848dbf152e146c37c8a7317061f8c4e7892f18a61bd454d8a83146602b405580a1011e02344f980910b4e034405a814d14de043c025886518da2d7c3bd85a910a234c411e80dd01c221e46e98a87061646bc2d0886d08e215347f14b5f8b4e2d7c432c721021202ac05680d1029a29bc0908dbf152e146c37c8a7317061f8c4e48c3b18121bd454d8a83011e023404887d90ca2191c8d48923151e179c8d78dcf0c2e2a1c55188431a66201c53b83d7071a21922d3c1210e4204246df8a970a361be45398b830fc6272460486f515362a0c2d381211b7e2a5c8d5851a847b0c2411e827897c30cac86f4b5f8e4204246df8a970242146c37c8a7316be2e0e05680ab1b992d7e5418dbf152e048428d86f5153631b437c8a730e4228cc05087e3139e314c5af810f009621f43bb830910520bac13c4b5f821202b40558a6f02a6206e1cb8a7e8b4f46a42ccc5e7235e3644543451b8e422f842d385730aea1f543e88dbf152e048454987db138e37748d489c9190e2a0c60489cf125e330c5af8a87104a208417781b3191a023c0468091170634c4722851b0eea12fc54d84710dfa166453980d11035391651980a113e62d9443e884d112e084483e86bd070a11c44fd80d10b312f866df8a9715261f6c4e38ddd2352272454187211986209441082ef0ed206cc6468a330142023c04689f3012245cc2d5887d093a12845c186f31a62094c2d18a7310a20e0c10b80b5065a0d425c1cddd23521c842d4c825082204242d44b5f821212047228a77104a10442d4cc3314fd0cce42a833282432a0c6df8a970e4204245af87df138e330c4e7892f18a6272460480910b522a4c6ee91a902422a1c41087690dd62f842594121821228cc05680ab014227cc2b484810b5616142c4849d094203440c6908f029a29bc09084c909e21bc411d825314e6282c13b45a99b7e2a5c390810916be1f7c4e38cc30b5246a4410876917062a1c2b48eb10b552e0e838809113af12cc37545a993ae2a8c5418dbf152e1c840848b5f0fbe272461d8c09146602c405780a113e6179c40188070e5e0b142d48825104206cc3b482ef0f922a6c3ba91af0e922d9454390fb16f516a64eb8aa31b7e2a5c390810916be1f7c4e389c91876179c401872f09c2330c32385a9151e184c54391a708e21b2a4ebc08f011a02444eb8751153636cc32886472352248c30b8a8e93af36fc54b872102122d7c3ef89cf18a627246468c09011e023404886cb0d9a11c41058b831a62391454389d701a20d441948e209c8b02b405585690b1203440708e4497071b3410586cb08e204245af8a83015a02ac0358d55045229cc5c18a87092615a42c4846901a20534537804b04ee08ec3784b83891e244407a89d78b36275c2704b5f815a02ac5af472197062a1c39087db0ad2023c04680911392271c6048c3b198616b44ff8f7f2352248c54785e71bba185c2c28aa319a711c4669880297071c8454180b1015e2e0c2f384e10c2618748d78a8f15462a6c32387db1392208461d876910061cbc3e44b838e4236fc54b91a923623d742d84721950636fc54b87210dea2a6c5c19053150e46bc2cb50539b7e2a5c39086f515361be45398a8314660284047808d13e602442b487db1392273c4e38c09187638dc66185ad13fe16bc8298f7f0cb646a44918a8f0bce185c7158aa308fa12dc4038803058a43ec5bd8f3b16c92e0e23891ad23662a1c71587db0bce271c8d48b82a36746b43908dbf152e1bd454d8a83235e46a42d691b1922e27443ed51af8bce138430990a3151d46b6047808d012215a42b88a87124646b432391a90c262a3a8d6cdbf152e1c848d5c6f51b691c866df8a97011e02340488ddd23521f6c41089c7198616c42d689ff1fd21f442ba8923150e1c8453986fd0eda2a6a390c7db1bba46a441289c9190e1c842cb481b8706206a390ca83152628cc05089f308e21af410787211bd137361bf83871b9946a605880ad0c7e191c3498a8ea34f15a46df8a97016202b405585ab0b5e18fc3238109151e1a4c2f38585181227243ef8b5f86fe054c5af8a6e9b7f36fc3ed89c7150646962548779216136fe3ed89c7176e191c547808d011e02443288923015a18fc05886930c262a1c2b486171546179c32c865b146602844f987db1c5627246048c3b1b7e))) (q (q (ReplayFast.packedGroup 6 0xd6454f8091011e023406c8d3109c22a3c40d8a6f070a37044e48c3b12622a8c4c98ed904be27444c18c81139e2e446468a7f146602844f98d851a6e1d34032887516f6253446183950832239c74883d7152e3d4c6da8b6503a2193433b88250aaa42e425e84bb234e1b7c10882449b6b1e1441182eb23b134de1c28d369b0b0d6454f8091011e023406c8d31070a2a8c53f87431a6f3b8c1eb88e6926329fc1f888e7815e02b41ca8d369037206c5438dc1138e330c048808f011a036469884e1151e191c2b48fe918e620845f788e703660bbc1948db491cf15a443bcf4b1b81206e6e089c71986273c5c88091011e023406c8d3106b22a7c2708a8f0d5e02bc05580691506191c81e893110360dfc1c18a7310ee239c0f886a30472360c1478a970476361243bccc30aea423c83a8d2910ee2a5c0848d8184a60de2473c359153e0244047808d01b234c440d838306fe138454786471b82271c6618a83207a04744e7892f14fe28cc4f98849109a219c02690bb11ce2a8c6398a33015e02b40508411009e360422548e79b82272461d8c7d0122023c04680d91a62138454780a113e6264c865481b89c22a3c048808f011a03646988dc1138e191c6618a83207a24c42bd811d1036239a498c4e1151e191c6618a33014227cc3ea832d065631cc4108bef0b5a214417791a291cf138454786471b82271c66189c9191a0244047808d01b234c453f86af015e02b449888e714e60a6c10b8a7b069a106470149318122023c0468d31146601a44f9820b04720d341a881f103163d22473c359153e02bc0558d83051e2a5c11d8e7281b30d6454f80d919d519ae1ef866a81b3239c55187390d3e388c5438e970bce321c1ac8a9f1b561ae406c89309d2f30ec53f88e71546201c1eb838d14fe02bc0568ffd0895388e53f8e971c453ff62708c79151d3a5e1c68e969c4713844738aa3151e17f47118a7a987f30fc3ed4e2389c22a3c51980a113e637044e489d11876260c86c8647218937061ac8dc09b4b1a7c398820b1b55353e1d18f8291cf29fc1fe88e714fe203c5e848e78d5e239c2708a8f14fe023c0468091103a1fdc41a8e2312452f0635788e70e5e207441a8d4e86b32f04543889f14fe1abc2708a8f00ce01ac1ac8ffd0b36478c41d8da4a3c7048c64980fe9ffb00844e24ec9804203fa5e0c4e1151e2f0455187390bfa200c4ef8dc912a62a0c2408ec90b092f068f18a9714fe20c47fe91e3152e29fc4188c4d0122023c0468bc11a6202bc056839908aa0fc415d8a7aa3c729fc8f18aa31062382c66351e38ef229fc0038a9b10760e6405780ad1a76114a8f0c11b22bd477e2dc90e68c73191c2b485fd0c7216aa8eec4f909e619e28edc39106c1476634e86dca3af13846ca8a8ea3ab1ce434f8d5d0d760f5c8e9c20b06c1472e1ba91c9840608d28e2c74710d9394e2de81209bef1ddc3d14de98b6e38026e7c7fb124536e605880af0e5e1ce43e486f5152534162fc85f716f5304602590b889c3138453f883f15363bc4046808f0122138453f8d050ca2248c32d8659107a2a7c41f87db182237a24d5c4a9135536d651980a116fd30464e78e37139230ec6dc8aa3153628cc05089f30826432443c90b51822063c7614d0594fe138441f8db49127007c0b944e189c2224c5438db9154602c405780ad1b9e1a5c2da863f153e341454d8a7f0fb6272461d8821104a1da420887cb08a234ae3978ea49a0b02c405684e10d2e18fc6d944e191262a1c30984e0912715a46fb8d050b762a7c3ed89c91812474c6fb8d050b762a7c6dc8aa314fe2a0c3ed89c717de330c4e78c531c6e272461d91c50af628cc050808f011a27cc0488d2b0bce181c7298a9b072e47244368893239629ec20c8e971a6221e43bb8c6310461e8c17591d50b5e12a425d8a971d2229cc1c18278a3ab047405680ab00ce0424088814b016604128e9cdf71a0a16ec54f87db138e474666191cf8cb620948e6c1b30b59472e4f980a116f628cc7ac911f104a196c5b251c9a17a432453b8a7b1d2f106474b4e539b722a8c53f8df71a0a16ec54f8a830fb6271c661857b016202bc056883f17aa18fc4128d2908222a5c22884531ca60f5c8e3c37f1dc534ae6fb8d050b762a7c53f8db9154634ac32c865b238e2a6c41f87db016202bc05689c91876200c403872f07ae1f2c6fe8450a38f37dc2dd8a9f238a29fc6dc8aa3146602bc05089f30fb6272461d8803100e0b141eb90fb10da21e488f8a7b08324612695cdb9154637dc68285bb153e471451980a113e634ac54d87db21ae27244e38c3b1986200c4038821104a16b416290fb0eee06cc5b64d2b9bee16ec54f8a7f1b722a8c41f8d2b0fb518e631c895c9a5702bc05689c91876201c69588249a0b29fc6e7883d1a0947166dc8aa30c0a471440189df12a636e45518569237e2a0a8e2cdb91546181453f8df70e9213dc54d883f1b9e16ec54f91c38ad238aa8e0c607100d46fe302847d0b0946e636586d105161c3a721c6f70fdd37de7218dcf0af602c405780ad1bee2a6c8dc86970c7e20843b487cd0b8229bc51980a113e61c0438386fb15062a4c5398a9706be12a48028928a37315ec7218dcf113e17026fec411179d37de7218dcf0af617043ca8e43016202bc056889f0d2e18fc6538a9714fe37dc1d28dfc9bef) (ReplayFast.packedGroup 6 0x2860508a7713e62a6c537883517a129be4f98a9b09c22a3c5518a6f1b2929ee86c8f5894df019c3b487791b722a5a473c6430bda19c2050ca9f0142239c53789f3153529be55180d9152602c4057808f012220d43e587cf14671bd43c949f389c2368c54748e789c22a3c39781851536154453740ab981236ea050c4e1151e2a7c0338a33014227cc3ed89c9139e31f461d8e371db2239c54d85510e921d2c87880ab10da193443c8a7398c637da473ca7b1b0a2a7c539838300ce1cbc06c8a93016202bc3e486f511ce2a5a53dc4e1151e019c39780d9152602c405787031b3129be3ed89cf1c6e2df251aca9b09c22a3c047808d012236cc321919c91cf138454786470fc646944e340ff803e03fa0c2c0d915261cbc3a881848ee71dcc81b480d9cc246bc00f915e830b019c55140ab89c22a3c8788981146602844f98e510cee20845bd81ab236d019e27080ab153e019c72940ab94fe036454980ab09122a6a055ca8309c22a3c0338a870bfa154405589811b3502ae2708a8f0aa202ac4738a7314fe0e940338a870ad217f451980a113e6254c4af8587237e03441b183d7101a27844f18e371306361c3cd8ddf0cf20c2c17185270c9206145b6492d8e022492056cb7b114102ae0558a7f00ce2a1c2708a8f0bfa200c0568067150e277c4af837f09c22a3c496801114f6465c65a492d81b22a4c2448a9b09c22a3c6ac8d82815b0244047808d1a622a7c68e8a7f09c22a3c0338a870bfa38244068a7b07ae34e2055c0ab00ce2a1c2708a8f0bfa349a055c067150e138454785fd19aa24b454f8091011e02346988067150e138454785fd12be34cc6c88a6f01a22a1c2708a8f015a02ac1cf9197029524b60338a8709c22a3c488c5fd1bf504861ee8a3480cf13845478067153e2a0c4968091011e02344738d3102422a5c2548647073a2e8408485b1122225725d0c4e119c62a3a488cc3b1006267c6588a7a91cf03645498705015e02ac5d042238c7e315a033c06714de0244047808d1b9e34c469689c9187624b4402899f07ae29ec4738a7e80cf24b473980d91526019c4968d690446244407780ad015639126b4c067125a02bc0558d6901de24441cd824b051d35a64968d691ce70eb453f4d6982422a5c2708a8f125a036454980af01560a5c3818a830fb62a6c25489c9139e154461d892f097e46046b44e2381f638861d383649b9f0364549892d045e1f6c4e48c3b100a35261eb889f871e0d82033c0d91526123c3ec84e1113e165c2cf8067180f03ec2e1406781b22a4c247889f0b3e03442cb802102422a5c496808f011a019c0488d3101fe051c54184a90fb627244e78c3b191a2e4460387031df22a6a603c121152e24b406c8a93015e02ac3678295041608ec36f87d3100a267c1a883d714f634e453f489f8bce347a090c92d024229ec44f8e20974308bc6a4499f87ba201244fc92d01b22a4c37c80af0156267c49680d915263b8c86383d714ee29fc117823d87420d82090c4e1125a036454986f91b9e227c54f8121047a170a44fc0d91526024444f8c070b3e123c48884b31741301e06c8a9300ce301c2dc8593181a03fa603c0d915261be40338e03180e0ecc07f4e219ab22a7a6e7c02109c22a3c06c8a93012212cc3238cb11a3e3dac54f4dc18b720ecc3f94cb189c22a3c047808d012217b46e7492d925a13845478a9f146602bc05680a113e632c453d8fc50fb6272461d88051006436476983d707be180453f8b7b071a112c208882318f64042658c4e1151e023c04680910ff6248c2f68d1e925b03645498a73125a2a5c37b8cb1093a1bac6c2c76923ad32c66588e21153532c6539892d152e036454986f709c22a3c5418d8514de012c04680910aa2131c72a89af0f361da47b484b30042008c247811b19623d42496c4e1151e2a0c6c28a6f009612a47108a9b0aa224b46e04e2181b22a4c2448a7e9b83138454785511b81380e37b87f29b8326bc7eb4d8581b22a4c2dc8d8515361c048414d858b72036454984e1151e29fc1d887f30dee360e47c8a969a6f081411a4c5d81a20da25e0c0fb0b3d24c66438c8d18b9241e00f82031cc121de24085fd16bd206e35181f30d750d6634f91b281b337044e78c5313923234048808f011a03646988359153e29fc05089f3103629bc1c2890714e6085c43b87d10faa422c8d3834d06a2378416284f708ba0f5c06e806510ea2f0449088e1154612143a1804b220a3c0243bc091011e023406c8d31120e29cc10b84e1151e37044e48c3b190e28cc05089f312622a8c76c899322d6168c4388877065a21448cd8a8292630244047808d01b234c4270890705363882483cdc1139e2e444e48c3b0122023c04680d91a6213845478a7f146602844f989071da624c469b8d83154642046da88789b070e5405780ad1b06209441084110ee2114c41a8a9a9b0713843238a8e9a6f2a5c53f84e1151e0d6454f8dc1120e24c47698091011e023406c8d310652206c53783851392323464386af146602bc05580a100d227cc1ca8d0d1b061bf4105823915062a6c1a8919b03e2447c06a8b669263138454780af0156192c6488821152e1dd468686fd1535241e048808f011a036469884e1151e37044e88983139230ec05089f314f624c45518ed9132634dc043808918f611e430089069a6f)) (q (ReplayFast.packedGroup 6 0x208c94b91a721194a5e3bc8b46a52b3c443f152938fb62d42948ce1b16a14a3e19088450f954a36945927fa4fe2d5a945cdb31b314a261d483609b33297c5a78b4924fa3662943c64716894a16941800724d14a0e3238b3ea503191c5a0527f968a23e45a94fbd969e49f43bc8fbca4fb2d3c2548b1ca4f7386c5a352798d3e1a945a352779c362d4a931d26316a949d65ab8da31689498e5969263168549ce26c8492a4e3191c5a1526f86320b6a936c007167d49ae1ac8b4ca4d3191c59e52678bfa2cf2932c69f234d498e2fe898aa4c317f4583525f8a0a124a04ac043008a0df42088095012e024c69d876909c2331c4f9525d857a42ca92dc8030f36496627890b2a4af3f1434952558e621a7c5e1525396a617cc59a5251895215a425f8bdb1229493e03a8077081d3e7641f8f9c9dbf3b7c8ec524d836a04c250fc241143d3ed641f8fb4a4971414285869a96fb1a945be52498e8636aa923c313248b107c2295243863e1bf414a4b939726167a3e0c07923fa1f0270fc2211c3d49063819180a47f0cc446c523d8df21bb279cc15b1e7148ee08a83b4a4730dc4379513b87ba267c89d83cca46f167c09d8596a46b045c1bd523381c22bb43c68b10a4630e6c029814ca45f012c76d522d872a3602915c253072a1bf454f9048a4530bd43e5522384b2370c379853d24523a3c0e48cb1244639b41148710a45314f40e583030035489e18c82aca44b108406c838d083e32c41bc52238f0e1e2465852218f9a1f141698320a43f314c4978279098e0c1c2a087cca43b22ec438521b9186374a90cc38f1d21485e1c78d80a2f3135c29f850508dd1326262917909910c9614a8293059e0c9290ac0790922165a909ce61020201cc11a4c83870e012c3f18c83025d48461c3804b1795483e1678322a41b14b4259520b8b6e408c2cd520984520d92884c23122121b42903cb0315e22ca45018ac6a40b15a46e8520385e60c8a64bc781192d48061cb8cb4a3ff1bf47f34f758ef23dd2692c5691a4a1f6a3e0c0f706c5175e2f985d68f6b1f043da82daa3fb0fec1fc8078a3f703e403c51f9871e44220dfc69b037e1a428fbc24b0089450614e8f589a0b272461d911f1a0a4504719c7751c65450620a90c9228221e485a4d05a23e272461d90c9104a31ec32b887916ca341485a51f5882230d28f9c6a50f4d47c604e8e6d201547be12c824b0e1d47b63df8694a3d70fbc1f68078a3d3133c5b64f6f8dda3dbc37851e788320dd20edc6511c95019e03381daa157019c855510980ce442289bc067226d445e03391168027019c0094eff80ce3bfa442c0671109313e0338c4e8783019c1e04e8180ce3a0200dc067003500660338018803b019c00e4e7f80ce39fa3b0c0670ec139c60338e70990b019c6424c2980ce30a2310c0670c412ebe0338bae974f019c5d3405180ce01425ccc067173101e60338078a3cb0b148a251d78ad21e9a8dbc21917660b141a651b380ce187c30d8078a34b06647c15143872203ec8a150538d3e414a8d1c2d5047146760338051051d42a6033801d2151460e29c853d1b8d4606033822f1aaa1b3c2869108a2c31a5434c85070ac544660339118a287019c7c183650026441616a90ff83421032860c2d905ae0da2840c0f707460d8a831c7db13a2260c4e48c3b0c8e15a42fe8d951db219cc6ec8479104a06ac1778a7ea06f17f46d34a0f8f52283a54fc06706f21bc454f86eca047019c312862900f1404600f8bbd072603244e6496380ce006c00c801d12c53ff61628b7a806f0ebc41d80369a37346c2d84fd78042046a5b7cdff0bd215ac3b88b6e99ab070466a4fc5832e07aa7d9c6f50dd936160e58d849f3b07a434c4f8d863a11527b5c0670f8e1f1418e855f1ce230a440e4f4b8e5e3d262a087c49e4f15a44d84e9780222b5a749c00715cd39ce18183749ca707240e583769c8b093c6834e1f849a0a4a705c48117cd37de20884529be7096c3764dcf8cb620940d985b29b7312a46ccc77917cd361632e8d309b07096c1cc83749ad312042cc4d599f92200a69ccaf7042e2b02693c0730c79338e57d874315ed335606681729963019c00c888499431a7435c49c193822c942f98b3097a3125c2884ba18c8237425bed04f1be52a8e2b484a9090215448318d289367019c00d801d003226ca54fc1c71731279618080b180ce02c2100c335040106c612f81b08f1b15ac4f2429b866a0a6a3c5c73d1f6518de3c5809d0f1918ce31980750c6d2476054891c953715ac87f4a9787ca408a100c25f0401282e0168a0a947300b451c4a93807e3c9a4f2c32913c90aee19a82ba951f00f47c64a878652450a541c383211529fe0528e1e94ef28847ce4a6f8d3e4582231c75308c509463c48250914302a44504943807e250a51ac395218127ce033801b003200744b649b980ce006c00c801d1371209e066918289c3019c00c801d0036279a0c2cad304a62d4206cc067194102c600d8e92815f3dfc59740a184661b42048c8a512b1023e10584710da502361eb80d106c5019e0338a8280d7007c1148e6080cf019c53f40698c8e12a425f90b11251019e03480a101b22a4c05880af00ce1c0441d87ce80cf02842708a8f011e02340488a9b0eda019c55188311c161fdc413892280cf1ccc033406980d201ac0c28a350ec9) (q (ReplayFast.packedGroup 6 0x354699f8ceb25b235429a0c7db139230ec4038b10a67f2d2c5ac8b5f16a94cf609b850b09354cde18e92e8a6232c9c8e18b4aa5b71f6c6dd8b2c9b0b49e46c2529b965e470c5ac4d859006277c6e486b9253535466438c3b100635424b6d11906cd04de3fd8136881726f44c292dd12d904de3fb931108161b1c6c2849125b604da995c5b5259d4b6e37b8013257b00c4967523995fa2d645aa854315d104de20593111b0a04dc99b841106e61b1c2488013082248e494e8e390fb6272463e882318764ccc81a52398d8e1244009841f091e4b6c20886f92652025c99d92bd0b264cac0ab85e5019e14dc2999238a67700447788afaa66f10441b9933680270e340098360a67310bc16d533788161bd498892db0d8e10449929334978b2c7c5a88ad315761a943bc84a900962f1299ad29d0fb6272463e8c3b10464c3c6638b532667331c57c832907ba416c4cf52f7900e17f47618b2aa2770ca489d45a7965a169c5ac52dd8ad23dd26c2d311083e4b6c20586c7026e4b7438086f70e0a097499692f726663614967533387322ef41b0880d06ca10bc09d8f3ea5ef1bdc382825d07321b1c2f2927306ca4b3c41e8be90b764bda6c2c65d1b0a0aec4b153298f1e138296ec2232622107c96d840b0d8e1044992933126664cb42f28157253a4ca496e5333a6621c0c962883f17aa14142ae801d09254cc637a86f9265a17940ab932ba63a4cac41187db139223ec8198c77265f1db457d532d89fe11ac2495329a6521f6c995cafd16aa2ba4194873322754ca64e4882311f640d463b932795f21dc457d5325a56a0e3427f836524e61792991c7db25a94c868fe8366a63f03d4079840905b601e298ecaff05762baa2d3cb1f16862d442d38b54a63703c40675319a35e0de2988d2db26214c5e84f89f8a62b1ccc57d531396022c2c77c8b0ca6231044213809d06060bfc97d86f3260905360a6836d02a94b1e963931105762bc45778af915f6169c57a531195ce2b9456d8ae10b4e2b72982ccc71615339601f8c0314b9102e3fd840a886b21143e5870888171fdc2058137086a4c14672528d8dfe4a32672c22319c94be669c8ad699cb4b6c6728031257a16dc38890a70bca4bd49168708a57b4b6c9808e290a564af2672c41125ae107c96d841119ca429c2f2930125f202c437486e70a7e14142b34ce5a14e17943888253245a32c4066809708d23392980d3010bc94c3e3bc8ae4a61b2d2c5ac8b1f16a236e639c8db8a60b10441b9840b086a4c14018841f107e4b6c2088471214e179493991030b6e0144986870d063e0e5441192990ed2082c3e5828f0aba02c2986c83f261a1a5c0c8843700321e1c969530d8f5e1574270530b871a2732982c435081604dc208837326094c2641d8be8a60b4b6c98287070df620ec85380bd17d24be42f2530588224c149795307a14e1792982d2db08e21bf485385e524e6166c2e18397139a004457b8afd15ae34e49325303873a1fc2980d2730b354bfe3bc8b0a886b4b6c213822308694b6e04d92da886b102c04e809906060bfc71485e524e6166c21a92f90e124bf637992fb88d212ca97cc5b90fd64bde1bc92f5819a046a977c9cf253f1f6c587443588160264939859b05ea0bfc181809d082211c497784350b6a4b4c282929f092910d620892a90f9610d43f2842f06c6426c37e92f3904a4bc641187792505426e0088af715fe2bf45608ad70e72426a977c40b013249cc2cd82f505fe0c0c04e841108e24bbc2da92f1253f11a494f52f1813a12cc94fc6f3253a4a7c3ed52efa5521f2c3f28844a5db2bdc57e8f1315f54aa62828560846f08dc16d402580320092205c7fb0816070c4f7440b88164aa2975c4a924094ba641a87caa4e7032c9395263965a2d642b49262a5cf033408d927302a94b9693a9281000e4a0a6a8cb4d1aa22d5a971ca5f100927be24b849b004227ba970c50509354b7e0c88692a55701d403b840c826f1fec09b92db00360bec06c92ab0d8e082296ecb2116a635145ab52db8396070c71485e4a55704dc71480990046007c9558494a5b3297c5a6873116ad4b5e412882325021dc494152d595a62bf40d88ae8a5a720fc3e552d18396070c2f252cb95ee2be40038afaa54f4ad407e822500f149ce0c98172826f026c3fd809d084e49cc20892a70d8e124495a92c32596197409b92cf8e021c149674137826e1c0c96252cb813602749618427003e4b2c09b870500624b3e0088af915ea23e457d52cd95ca2b8447c8ae6826f1c3c8f79227072a0de40288137027e166a965c09d0136109c2088703258a157441f8697032210dc964c5370f954b1e0088afea44f1c3c8f783950412489c14752c58022331c57c52c3813a026c00f82590412460c156807302e61794960c5330a6e371a953c09b0ff6008c00f8411092a01d427f8173254d4afe5a68d5316ad31de1948c76a55b2b9477c8adaa4e7008c93992aca57b1a4421d8692909f213c3ed52bb8d4a1b7295cc56916554ade3528b28a56b47f4959c38d06c14ac62b48af0a55f008c24991ef041201dc15652ad8ff6008c249809b003e4aae03a817325531044953c3730bc9499e9338b26a54b2d1c58c92a38952300a21ac43508621f2a94fc9c9190e4a7c950ccc716a54a7e4118a67252d4a766638b50a5374a5c4115299a4f2) (ReplayFast.packedGroup 6 0xab477b8c33178a00448f0d1e109732bfc57a85fd15e10ab641f84b88127026403b82ad01361e4c947865f0bca05c4049820904762c2c6a18b9125dd041e04d8e2913ce02f48d4810693cf07249c14107817a0a1408384910d8e4e3c009870f013602643c78e2925f6279c0b885e50c7e197c4108011265d4e3e14280bd020e1c3c04d849101321e3c3638327013612cc04c8dc713ce0ac40b88119263e033a9c1c1c10bc94abe3b6935a8973197c25c85e4820f0264363938309264abc03a80931dee05c408c80cf1866041a9c1c09b1c5202643638471255e024c0b881190bca0ddc32f837f24c61f8c4e48c0927054e363b4935a897306e434b428d89720a34228538b81f2482a9c4c64715e93fde7fb8b0ca3df166c34d8fc5028203bc09a837b23de01129c3c2d1081d4e1676790b2a7072c0c5888fef160d4e063d182bf0f354dfe25486e0a6fb2fac50049f7872a27da9bdd0b1138d21ee0ca887aa6f30a0c2255377965234a45894c8b833a322a9bacf1b15194dce90e821aa6e3213c0c68e2a850b1fdc14253698192010a9b3c5fd167d4cfe5939369165d4bb60b88092910b1d0c4cf42af910a093c1ba837d07364bd2142c2af017a4d9c99f8284a38f08ac1b042858e124b642388e91050a0dfc31f92ed238e11928fbd1a91a0e03248fb536f800e2c328e3d0491d22486427091c7161d4db64cf8ae0a6d715a45e153699656001c594526d967a49b45a05367855e1c429b2c5371c51279e6e389e688830d941b392ab088210fc34d536387ba0f4291dc37d06ea48ec021535b9b2a2c1a528d27306cd09561bb83750086095465842af8fee4d6c52880bd092a01dc15753618f120c5c96942af8cba197c97e870d0c7e46a46588315049e0dd41cd8a4d003e0abc6798304a5fb4bf4442c019110a02c41be52fd8f12096c97e4a51a6b602f42388a510dfa4d7e31f930d0fb627246438821252e299c7444a518e1a125c52885930b86426c1c88d8506ea080c4e64a518bb6166c84d919901ea29347478a50a6b74cfc9ad535da13610d41129320a6b702f414253598bca1a4c0dc9300a6af2b3c57c820115c90a1685384950bca01d42828cd506fa0ddc142870d1d1e1ba4373825b008a14fc0b88018a6ab179466a91a8a6a7085c5754d018c2634029a8c01f04694d3e5c492eea69b369c584534b90464d1e3b69346a6932d3c65c8b1ca68f1de45a740bd8ff602f29a2c3a506c54d0e32e853ea6831c0424a498b965a2d544c58b58a67b1ccc5865339963e2d445aa8b591c2a4b6e7028ef8a58b071c65852a18b1e340a914cd9515e933b657e8e0915d1162e5898b251bbe2caa166c61900f104de2b48b2e817b02f436381370bce104423882cd0042123c3fb8ced258a1bdc382858b263a38e46dd894f12a62edc4ef93332559262e2b4898a8b17179c208836b07263a6c1b283d701a2162c40392a08b17277c4a992290ad2162a962c7f70d8e179c208847125b64ce494e8d1d225a4b1499dce091c2a2b9a99cc6f908e2179c993d2d5225a0aec8e18adca5b7179c1b58e9b2536372c4ef895318fa4b6a74dc36706c20e440804ced859a04dc3fb80bd091e1b1c28584710e061bd43808cec9b5b04041d1836099db10446d6861900f200842f38e9b19d94bc65968afd16a22ba42b48dbb0d4a0ca48984ced8046104494e8d1d225a4b1440383d709c20c7420f8cec9d37104494e8e9b02020e441b08d1d1b964b168e18b2ea453331c5944e9b86ca0d9c1bf87dd139230ec6e592a09b5b18f4962836b833e06841b342cd817a04dc28585e72452184c2c7861d26720b34363836b0bbb1c1437b801115fe2bd457c8afb15de3a6c70a436b80260532166c61d0c26165436385e708220b34387917b1b5a4bc2166c6f90c261654363850b08224cec00991b306ca17741b3836b06da033c1668209264e26a299cc137245202f436387030dea1c042088613258a142c00986130b2a104494e92c5264f18742f3836707ae4d02978cb5916862c7c5a88b5524723a6e74d8e76a55b4ab4573529996422d4c77c8b56a453340c09b51e1802244b657892b11c5538e657882bb15b936b671c87db1392208c61d90351c124c9a616cc2d1b7536161c8836489c30f7456c4429a3fa0da205ec22301790bfe1819228829b211c64d40bd85fe053409b850b225a4cf42c7861d2366165430985e7082211c424a8023017a10a494c82b10dfe2fa49858439085e08da214c427108e026c3f8878f06d60e74379870a817b0ac438386fb017a138418e883b0fe2324c214823689c3104421381c7177a004457b8aff0e72361217fc1370a1644b499e84710c3a184c0a691b30b2a104485384950046209417f92a90ace026c21384350dfa4bc221ad30b21350bfe1588411104a179c17f84352502191c5a28b3d1c922d0a21ac411063a2f3c21a853f0842138217fc411084e211404d82ff0e121c443c7831b84a61bca17fcbcf0f960b3c168831b06ce426a17dc7391b59053609b850b225a4cf430f858f0c3a46cc2ca86130bce1044238809d01320c0c17f82fb05ea4aa49a1802100461bcc21a814d23c24a6696c8d8524fd478641d8524829b07bc0a6870b108e4c0a0a6c7070f96014c3f3814d23c110d62088709086a4a64292820b26714d0e09b933f8a161252677ccef14c5))))) (q (q (q (ReplayFast.packedGroup 6 0x1792992c7e7073e06fa7c0cd030e0a1bdc38086c726f60e944068ef7264a4d5431f85691f014dee9558d8aa6cf16ec84353559dee4c9431f8db31f790c9e19382daa147024c594428596ae17f45a04093a6ce2d4a034c09300d2187468140698126142c14286c700d21be468185950c264dec14280690dea024c68186130b2a1be428585e70d8e4d54990801115de2bd48518afaa6ab1bd42f38b110fb6272461d92de80d3024c28582850d8e11c403487031a061654309935526f72bf40089321161d4d562f391b30c260acc3ed89c9139e274461d892f130633fc9aa92b5002228145218aef15fe2bd457c88071b2a31cc323878520ba15129aac7db139230ec588932f1b960d9a034c09308e24d545a88b550ee2340c58f8613168615445a18069163d4d5604985e7050a1b1c05e84711a061c3c8d9861326a9347668e8806a6ab21043ed93551392273c18c8c3b125e38bc6e59357872a11329aac7db1392273c61d892f1c5e372c44f932ea66b470c581532fa63e201a717cb5316ae2d147178b20a63f138457652ef822e32c296fd33d1005024e3fb8092a5bb004410492c39b462bd2956caef15f24a4e4e78779251f1a945c88c949fef3fdc410522385762b6204bc0111c362be2049c285012e488c049525d95de2bd457c87db0952191c3bc937aa4b74bfc9ad52238d8e1bd43818491244647dc23886f50e061b1c24892230fb6273c4978b9119fe4cd491dd357121b1de43528c031a86208401f82eb0a4606dc439890d082e3254562820115b504e61ba813906f9488e95a9223161d489e5fe8c94a4471f6c8bec9cf17222c2c6018e6d89522c02220c5b72331024e14280970dea02f4238932d092601d4049840b0c7e49c494185e50fb633544e78b911cd9102e20592930fb62c7c96e8b2c8817272460488210ef22d4c5948fef167d024e14280970926141499686f50e06024c36380bd088245f441f8bd50c7e197420551f795fa47c6569929d04022ba2205c40b062e47be67992d28817006c00c840aa2fb124c03a932d161e3c443ee89cf1722399c2f28cd5161639b63bc86a522fa1b72220c44124e6179432e8e67071a458c18b92d313ca39b49b4837aa2c702c4658837a9ccf18fc86144419b0a170422046e98fb62fc47f145e195f2267c57242af8e661e720a4d3471041025e04982850d8e02f404b86f90292124415783950026399c8fb859b0bc221042e1813d022a04fc923922713ed178623885c51a0e08ec37487db1392273c61d8b9125324ab42b3899f07ba1d042f04e67817a46a404b45e18af619a42db85e08dd32d448b192388bc31f6c4e489cf13a230ec646892f1722320467f9299255a201c40284f90ace17841c285e38e662ae22f0d3172709159e6a18af8855f4d1c2388843161e46a4157935b0cba159c98085e50b6e4bd22b3d347099614ac8f786970b6e07ac3ed817b1392273c4d0892f172233fc94c882110462c2c3528d4318061c9417589430e7e1ccc3a08a2516f50abe71482af24750526996849300ea4d1c41081078c7e4d5204bc093050a1b1c05e81490922025c00982090eda041c0089228820f0a1405e86c701260524248809700264b54104876d263a15ec23885c50cd21f6c4e489cf187638dc4978cff020e208c50289fd04022802104cafb05762b9a083c7331d8638543b6879d0f36063c278925c812f0a1405e86c701260524248870f0412159c08385e12586025c9b481151ccd178671486652652179412d91f1019b033402141079d1e041c19393290562025c1be931f0dd21b9c06785e30bc214fa104c843050a02f43638093029212442bd870f08e217143349223251e1974961809726d2033408a85e526ca14cc29586f30d2e0dbc0f5836502f64c7496a8f11252a27244e789d1041230ec71b8c8101524c5c96f8afb15ae42f43b6873324b54b7e78884e105763b8c3998ae6a51f210c0a4870f1c524bec994856304b647bc37985b70ed24bd491dcc410bc9488e14280bd0d8e024c0a484910e1e11c47478107064e4ca4158865d012e0ddc1be931f06fe1ba4373859b019e16dc2f1853f0a8208243f18b0e936b2f6c4da4209939e38dc49782090eda1e6c3998b1084132c745688fe3157105263878471041205248c2838d18664c941b286650a72488c9b451859c724c7499380110bfa2bd20a4c4930a0a01d4996870f029233542f2863f0cba4bec994825b089333cc379414980ee041c0a48c3326520c8c927865d230a0ddc2e084490d250826249847110864aac1048ce5a4c61f6c4e492af18122d5c5958fef16810826249850500ea4cb4387814919aa179432e92fb2652096c37982fd04124da41b3923a8293041c994865d0d221a5c1bb81490b81041e12d837c81270a1436380bd020e1bd43818093013638a424886f50e06279c36380bd08e20df41bb823b06fe33940098ef7251e4aa60088af51baa2be2947c2ad0a822f143f089cf125e2e446a18b1b159e3f8c55b4ce581321bd4381809b1c52279c05e837d04ba007c1bb837f04761e4c0d2847125be4aa494782b3161e1f8c4e78c7d125e2e4467f8ce526b6350c64b8a2116a62c6c59f928321954b7e37a87030cbe064496f87bf25de1a5296fc65f25be4bbe2db8bc50fc6273c5c88d431615024e04d8e2908e2124c28289e70126) (ReplayFast.packedGroup 6 0x11ac3fb80ad0042064423881bf0e121c4496c884119ca49c494087db13924abc6438c3b051a3a9495f41bf815a11ac3fb87fb0bca00840c884710d8e123c246884124c64e7c9578843230a1be414683d7037d210e8fe87b506ce0d840b483a3020102b623585e50ff60084056871122fa1c4493989ef0b3616dc7c091a8815b11ac3fb87fb0bca00840c8848f091a2944056809b0ac61a5c34988431dee1702056c6c702e61ed40bd87f70df24c74238932726464cc471c89c9139e271c2b48605181230ec71b892f1986443463093a7041233fc40f87331d861e743cd8c63057a02b2528c7f70bca0644387917d1b521c3c5288843161e1a542e087db0736273c585837517223fc2528c70f072a4de46834147a57a025c05e814708d61fdc01187fb0bca00842388a511a061bf489d89e7213630cc21a513b82e601cc11a87b52135340e3fb84711a053bbe1c783629a0747dc9864a5188d61fdc01187fb0bca0084363848f0dea1c0c156840b0f6b36a452842ad88e200448f08afc828f025c95e802108d606448f687f71a06179401187fb017a11c4777809902d20ac48f786fd055a1ed424d85c100ee4aac11a814716122c3c3ed89c9190e4d4a3dac471091601e43da83d7271e1f6c4e48c871612299c58847b58f6a082c6c98b5916964d3c8294d93a4ca2c22156d1ed0bca055c23882ad1b26150428292e123fa16dc91d8afd16b22d2c5698ae90e72080489d523b8fb627244e78c87125e4d4c5668b191fc62ad28f6d1ed0d2547be386917d93ce46a2777c5e50ff606446d4927302e627bc6c9807324163e0477786fd046a0d9c1da83769ddf46a43864d03817a4af4010802308d6025c3fd86c70dea1c0c2f2819108163bba3dac2db0f6a340a777cda924e6364c1b38b0f22fa4a526c9c83f08a2340e3e18696881702644f38ec4812f1fdc3fd92bd017a025c20584710c7e1c243888ce5a5b241249d8440b8c7e11c4363848f091a340c0a486f919ca18fc2054d038c7e11ac010865d0cbe00740a486f9274e096c1be8d0306e9102e95a93a6812f47bc95e87fb012e02f42058471086b2c24588869f0e724d3c35c440b88e2008c91d849b00ea01dc20586fd046a426c7778023004210d41c68c331d36034408483d725fa1f6c5ac8b2d16861ce46c952fd9392271c6438c3b198647540578b44881718fc205523b8042122c91d86fd213647f46a78a4d186548ee238935ea3ef4e4494251ef8cbe197431f80bd23de4bf486151efa57a1fec04b80bd0cba197c00e8469275a391438640978c7e02f423886c7091e123437a870323de430c95a8096a3df18fc861937b0cbe007431f831723ee1a048f751f78cbe18fc9d591fd23ee1f6c4e7892f172233fc91d8824a7633f443ed89c9190e298c58453af813a19929d6c65d003a1e2486e53ab907e1974228831700394ea618f839508954e9e6d98208a74b1a7c3b685a0a7472b7410b8ac6a7430bcc16d539f96564c948e1539d8ad234a29cdc21715a514be297853d0f954e665a488f916794e5e31f86f702914e166619384a72b0c843e553938ef22b3a9c8c7db1392273c6438b9114ce4a929c7cb5904c22d2a9bdc63f26f54e1669487d10dbd4e0e40f86e0a6f719742054dbf9b7e21c29a9d26514c61ce49a0d35315a94cae3b68b56a65320fc5ea5325850a2caa988c9a10e4d4af63fd8068a5270fac6a7528b8e722c220a3c367028e0d82942cb5916a62c8494987daa4af17f4724426184c2299a777cb4d24ce4c42681c3911f01169e6da8b6c8853197c2f241bf8b4e49fc20587db229e4a02034c7f7027201a405e8429037e340c37d86ff092a01d403b850b1dde493c92b87e50b721fac86d844d089e0c8c04c81eca4af166c86d839906ee0dd412c9368a1b700445764eefa14e125428580770dfe436c2c987eb1ddd436e2cd80f523323e0462a4d03837e01a42148139017a340c38390db2551295604e8a54a1b74d0403b870721b620ec1d287f10b263bbe7778364a1b701dc95590db0b261fac1b150db99361f9c1b08eefa3922922681c1bf027211c4680d27f1b324a149454637800e2bda0dfc069085204e405e8d010b6a06fc37d90a7092a01d428293590cba197c99480310bb9177e15d8ae28bbb4c94295c25b06e906fe03484290b6a440c09c8d010a564d0441c80750a0a1a6c3f88141006206fa295c069085216d409c84710e1614ac41e83af0fe114ae5848b111616001c6cc44298272125a12ad1c925560d8209cc7f700d21c043638d03092204e4950859504aa184c38085e70bb9095612a83a508510956309814c8273340c0348eef04aa04e2193c5e50d2214ac71442558dee4af209cceef1a0601a409c86f7265504e603487010e0a340c77786c70922102405e859b02721c0437b8637259e12d412a413981f203bc1cf813900f2011486d8207064d09562cd84910e0243342ef91350bca4d0c32f8fc50d361f9c1bb80c904a9177e71485df013614ac92b4eef9a0601a436380bd1ddd44d62b1809b0a5e4c02777cc5507260d9407d80f51dde3e064f3811a9ddf44d47144d0380d21b1c05e8eef1a064cb403a80770a0a3e04927938326f540fe81f83dd10d54e0e38286f70e020e641ba9203089a20f4967537b8dee4e0c3f5937aa7071bdc967932526f70ddc66a93559cce)) (q (ReplayFast.packedGroup 6 0x167c03c835b22be33549b484db26a946ae97f91aaa3731de457c51aba3722b0c5858a4714fa28245818b010d4a1f6c4e489cf1722287c8428c031046430c25189431e6646ac42651b98ff62bb26c1d28f139d346e3fb87fb253e1c0c8f18d1b0e5e360c56c899f1621346e3818fa10da246e41408d1b06e94a7e3fb87fb1c0a2c4294dc0f50b3d4a363238b06a4c7181c302886ca4732c7c5a88b5525b648e2926cc3b13423f7c761523b822a010a8fbc6a70db547be8da8523135e265c6014b8d991a30ec4cf8bb90e5e2e328f6c4a71805478e5778af91a8a2bea421c0fd108544ee42c894d2275478606a8a8ea3270424692518587ba0ca41e5517d835649328b0c383070e2a9a708c2411c2144ee26284c709de155a82fc65b10552f1658f8b510ef232e44cd8917132a30242548a65145219a402985c5178a04740f4912d165a15a44dd85af065e04240a5833101a204442c4889508ea21325e2cb1f16a21de465c899b17b626544d084a90d4a2b4c54e8a6515762f1402584c709de155c4a3849910f2116c82f512d8c2611027efc3df07c20eec7ef8f58a1534a8c562509b96160f841ef8a2114ba2a542088415103e3d647c48b3f107e426a76dca2114ba2a543ca86af104620846ca8b0b0822104c20a92830cb220fc42c8921129a426c40388050bce13e43a08a772326181c76d8b290096110455b509b87ae0f7c1f08361089e29dc11881e709ca01e274cc4111d313f4649b804e9f431b0c05e414d95aa2bac1c1814d0fb938167028a7515ca1f6c0a6c9cf17220532702c7db1392273c63e8c3b17224ab47028fa114e205327d0c201198d3e3e5c88aef25462be2702cacf04024cca6d6c3d71b3d354631f8fd09a4f26843924d1b88224d2a681cb21180f2c4c2fe8b16931712a4590490d8ab61f2a421d1b30b3d1fae2f38d1c8f830e8c3e045db803242a22b1c56917610b3630a82cc851b106c14644358c26165a204c3e31f1d0dae2cb8c070b3d0b6e43c88db061d0ab63c286da83d71de471f41bf80ee349a0a6c90d198d051e292807882732fbc53b409798062d42034c0970a1602f403486f70df61bfc2ed84950b1e165430e861300461fec09c92dd02830e944e641398ff6053496e40698fee02f404b850b0bce11c43fd80690282126c2ca91b30c2604e437e935d08690506010850b0bce11c436386f50df2123c993898b06d64cd48fe8dad264104e66a887d30fa2051c940925524d102f642180970a16126c3fb82ad0e0a025c28588430ac61fec09c802300421b1c0a080bd037e18f40f5883d07322fa41ba8687006609720dfc61906d606fa0f5c5e700f218f40f58a4904764d1c5888b0b25be381495d41eb881207ac1be83750fce1fac1cf811b013606ec8b041eb83d60972156c7f70ff61b1c42180970a16179c23882ad26724a6c89693350fb64ad44e48c3b26750ab642187fb02721b1c04b80bd0e0611c42f38d030046142c156861900f20b6c1eb91fd1a36277c63e87db25e10b6e18e883f08a20b6c34482b105fa1492156c50b055a0dac31e4e9b9f4201e26c1c9df18fa4a7a68dc8072535340e99a8b0e9a032c942a88b1299cb1a2422849ef8aba4d0a421c0970c26187423889ef108634024f7c9ef012e184c2c7930924b5294634e8c9493df025c30e85e708e2210c98692850fb627244e78c3b1722200c4f3c7392549210e24792bc8bb71bdc24d45638e02126a232ccb90952346a205caef15ea2bc47038af883d70be49d0419195d22d6457e83dd271d051e96c84651a3e3f420a0c5db012f02f495e8021004611ac04b87f7028217943fd814703d6064420589ef13ce158c37f87b582924b94934456398aa4b72205c46b00421b1c0df87b513ce31520c8c191205614142b192e1013a1bdc382825d06fa0dd41cf8f8083d7051c23587fb00420644238848f091607ac528840a8d2705cc9398da900e62dca205c40b13ce0ddc62a839921b5102e2f2817324e636a498087e50fd621ec84d41eb8b6a44d4349414788d6008c3fd85e50e021c1c37d8147081627ba0a3c6fb0e0e11ac01187fb004206440a3840b0df61c1c38085e502e649cc6d4807316e64aa20a3c5b523d905063fd8147257a025c05e81eb013a02640a086648bbb4b646728b56837f1bdc38292c6828305040f5863f272e4b8424d88430e1601d46c185dd0fd614aa0a0c1eb0132027433281eb013a122c2b1848f013218fc01085b50b3605043f3883d10861c2c2da85dd01f206fa0a0c5b502821a6a0f5c63f1a0607ac421913b00460084238927525b2126c96e807500ee08d474d83d7100a277c6e48db314c62d2289dc0230e0a1bdc12e8a49259d07ae681863f08d60084238848f03d64a344238f41149a315486d41eb94a20e640f583770fca3e048cc92dca1370d8c86d4d038cba197c00e4ce596422cbc5a693a51689294637f8d0090871bfc0a4428d862e11420f5c3991e8206fa0a3c097017a4af4011846b028e07ac37d8e6683d71bec383883b17d21fac1bb837513ce4ebc12e4147a57a02f404b86fb107218fc01081470cfe2fa486141418042166c3f8819723c605040f5414790721c0431f814725c21a6c3f585bb037f29341bb4147907216d42cd869b0f86051c37d90c2828f322c8f140ad96322c9c9758b46812f4af405e8097028e) (ReplayFast.packedGroup 6 0x3a242408be70db61cec39e89950c1b30243068dba92d32c045848b03064f12046dc4141812e1c0419392790e0e050479e896915f22d1c5948b1b16a6157424087390ad20e645338bc31096263c19480d1183e2b941b18dbb085a179c81543278c2616d4835859b210e165c86683269e7b025c38387012342050693c8f3d15f22d1c5948b1b16a6120439c856907322f0c425832901a20ddc1ba8ae51a1e050279ed27907323cf457f8b2f16423a2465c8569095226546988861021231545754f3d873249e479e8ac516262bbc58c856926320ca41bb837515b64d9c8d791c907f2416298cc739073223644dd8987132a414c6f78d4304162b6c11d936726313cf61cc927909521de464a89951336321c48b93b70ad23cf42d753b787322c9c829820b27464d9c40653b59e7a34c67bc823b06e91836306858892d349e420f8421244a258c4d9801b0032007469889bd130a25a4194856909021ce45e153b3859e0b54228460d831a18329d8c32916f94d4e0719352a75f08c436853ad8a6e137a9d5c22f22f54e9e16a819500f147c627a91f0a74b2b8c34e8ae4a0d31a9c354884d152641a42d54d03a64a340c77c90a294d71a9453553a194f245129cfcb0910061d0c58650038032006c8018968a72f34c41ee8962a7232a549c7cd4915014dee2cf89cd06ca08948d95379968e4e74593535f95f22bbc9588d28a69b4d349338b03206e2c1a9aec1e70d2d4d562708804908701cc421535381b628e29a7c84d11414cee56b838515514ce607c9102a66b43048d9460d80ca25e43065333832e06641b153319656001c59753278176039a991c835103a11540f28c84a47f3eb491f8848a61b104441553018652236297fc3ed23d60b3477052fd8eb20ffc40e4fb9990e32347dc8940a5e3007c08052e59c362c6a948cb9125494a161a0884e812f1fdc04b41078822041c587527b95ea0ca457046798c8e2c5a1f3c0a9014a19e2083cc29072a457204bc0972522041c04b928524f649e470d8a9514ba288458d87390fb636ac4e489c7190e30ec6618d7d25ca369c6ae903d031e0f9c4368211067a21242ba88d8a5d7273c5c88c02a5cb1d3c6d592ad858220127e8c1b31d15352605480a30952131a53dcd7d0fa246fa2f0c3410b1108f63358a7a83230fac11e4097820e4ab42e285e114ca2a745a88b4b163e2d6434e87390ef2352457487fb15fa06444cf847f08ee277c4f08997134a025c39288230a463f4426a4d678f162d844c94d4996a21de45ac8b1f161e0e845e289951971346e2c6858501c6359a2f0c107255a097c2e292790bc22a4452c8b47252e346c58c45e1820e49e4956825f0b8a17845348aa116a62c847448d1b8fb627244e789a11722350c6018cc705d6148c4a184a3036e21f449b877b1a9607ec12245e1820e4ab42f087da87e70fcc8e345e1a4f2272461d87fb1a921ce42f089c9190e1ce47db8c3b1aba26843bc8d1b198e1c9c1dd8a789a93272461d8c8720a635741058d48a5c32d1c94b8b1925bb360c3ed486990d2252402684c898bb082c62e52db907e091a95ec3ad03d21152957c783095a1b6a956c1070e194aa60088af6a5471b5c2d5529d928e1552868c60721a1405680a882305c20bac139523984821e148ec51f189f21ae28e0c6150a2145a661d8c870e9a45a465051ab807e00f436f4fdf89ee200a6f3c3e5238137763008ddc817b11c46f380bc9a6f0b2c69b4e058c0e43ec403490589061d3435c43e790ae241441088250efe3d641f34d518a3e116a68dc9c9139e321c61d8b9120a6299c6d38d5d180636d466382c109ea063c5174bc5990e30ec8ea4b8587e220724d4c21720a5159e0848c32829b1de44ef8997170a4aea083c7f7020e05343fd8fa10e1e48e46a8822f0da20e3c44f917b251e47e476d83fb2156140c2f28cd524e610848d4414d8ff6041c57e8fa10e0647c4587838d1db6053478191b32536167c03c8e8101f608a48af909b135105363fb81070ff62bf438191f1161e0e345a88b59153a29945148b2d029a2d0c2fe87790d4a2084411864b082238144ca8c3b13423f7c403414d820e1fec57e87030f2a47c4587838d16a24a7420a90471789041e3fb8fa11a3605342b391ab074208bc76d86d106ca0d843b290ab033a140c3fd934b0292104408351ab829a159c3fd8d1b072a478c3ed87f71392273c61d8b91269610447028b5315ca150c5a74567829a1c3a0becd43169d05363818d1b0fee3e840a6838d1db61f6c2b38e8902fa3c0c8d980791d02167c94d822901f6457c9b4909b89b63e020bec7fb1f42346c381814d0f2a0e3476d87db0ace46e44e88983139e314c4e48c3b23562a5452e8a21159e2c6c59487810efe05f459f883f059a4a7c95188252136201c40286070c0a1d047ac52a3967e18fc5ea529f907e0e342af87c30aba47f4912844ca3571f6c3bc856682fb17f46b690d91da6201c397808b07be1b44470817d04160c3c7805109a44a0dda76dc0772211159e3fb838d139e2e4441184111c0a2d4c41187fb139e2e4420883750476159c49789c9187638145678edb163538167f88374829b1fdc3fd8e05154205345a94d1b8fee1fec7d08d1b23561c3c11786d1251f47e4955889ea357346c7d08703251e1b443aa8761108646aa947c23104521fec8d591b31086))) (q (q (ReplayFast.packedGroup 6 0x4c41c87ee91ab413c7a544e186521384555915716010a1646a8285225749b45a24285850a23545a98b29168e428c5a78b1b10ef21dc3e889b0850b23541428d03a50e340c410428591aa0a124b4d331164d23564b48b3f11aa05ca4b4c8d512d22c2a88ad0a706c60d9495593a6a19b0b5403c496991aa2c444b488d5873223527a5c5690d3a22dc5c4848114a2494435c87691e95235600988d4a14f032c0c98100a0831f545c7cb8f06c525a65808969161140fe34e8481131136e66dc8af692a312a42a889509f431cc457140138fee004a5afc01115f1262689885848c8b120460544fd91f22bd2009c645012e004c27e8fa11b322cfc0a08649a68e3652322c14100262d4c27e8b4f15f2025c5a387430c922cfc3228ae5133e278458d8e370aa24d1c3cd46498c2616d46cc90a700d2143489a93588c8b004c5a98141169e2d1c3a180970c920ea458d93470aa22f1488a44fd80262ca427e8ae50282004c57c80970c8a4edc5a3464580262d4c57c8141169e2a5452e8a210e86267c4ef8dc912a62c6c2408ffb0d7208642b48f27237e162430380db208113f60a0801316a62d3c04b93470c8a262458590d71eda1c145679367156e012c5948569074a3e843998edb00d60b348af912b219a042497a80c90bca0d8c1eb91fd1d863a7427284fd13be0c2c184902b1cba257c0e78a230256037c53b4989812e004c57c8141169e2d4c9a3873316522a5452e8a21168e49e432483a916362f1424089ad04c22d7c80d879b031e0f7c2a38f59104519165a98733167e428c4c485511635004e04b86451f42004c81f8d99259d40fe04b86450e0a004c0a0931d0282004c04b86450e0a4b1c9cc883d073238f49a3903f277238e42b4922905762bbc3529298a7732b5c56d87331c5d40fe81f8ae6a7331c149cc8aed276f1c1415d5399a4462b5a9adc44f08aa107c191522986522bbc3b884a9245140fe57d8b2b15a22c7481f8ab8a63326d42635299a09e3252914c7d3104610449da4cc18c8e102a322c0970c8a05049148b57169a2c8434e84a91982265447c8c87168a02f46cc5229828218dc38580970c8a004c1ce875f25b201a46cc92cd029a267a84dc4811639382e96c93471c162d247178b189c17001c9988b1d24fa382a698ca2d15422d5c5a68b210c1a340e3b88b5690871dc45a440139a06025c1c98d311f421c144218edb236601e494d85970fca16e4009840d06c208a48af909b0085004e1c98edb2366165c2dc929b108601e489582290da2140c009512b8726457c866811a9a63025c68181411a61433604c8421214309745244d318ebe01a46cc8d3124fd366630985b50b2d34c68509398804b006c01247998f321b6a681c097028234c45978b21253215a4254899b122e16bc0848d029a63025c0a093471b3234c45068a4b15022bbc35288231fe3411c208924d149226547f84d319b324d1c3998393095238bc9588d309c5f1a9477c899518762684761912b0e4d36669a38393257249f4698c6a51a761dca4d5d3471a62340c0848a67268e26ac9144d03a34231524d5d3471a0638544ef895f132e26aa681c6a5268e340c6ca8465132a286452b8a8d0cb249346634d31a5724a047de4aa3a6d22732322c64515462cbc5a6814116ae2a8451686690b8a1dc4590860d8ad212045288599132a1d1c3a2860c9547050493c86371546287452c8b4915224a5c952899521ae49344114aa38282001c9988b1d090236623b9cc55021234c2324c1410e1519160a090cd169a2cbc5a285690d3a2d5c5508a69145a2c8424084a90aa22a8c71789510c8a19244958929190e2edc5da86b914a20b0c3b94d6184163582866c141050918de31b8afa850b0a1458c8b49164e2cf493392691c0d0a169988007050a2c749408b80a1430e4c8664dbf9b462cf2462c4a900960e048028987118a23944948def04ee3c7c6a384c709e636fa81fc329207d38f62dd8f3e9bb7245c48a45a58702376a096c3292262350200bc69d14222a145278ac715ba4e8c557832907ba0e0471e8c15002e42843a688e511da42cc80288d9190203740c485a502590efe240836306c2034410583bea0b3080c0224969960617f44b44db995e22bbc57a84b912d1050604b814110762c2c0a08097107220ec0b9c77926b5050604b870124f21c1c2e281411b7205cc57c8acf168e2cfc58d8b532506004439c8b0b074a2a5452e8a211e822adc5e2804b125625744bf8d7b21763e246398411009e08f41bb893713c2042426a89a50b5a1cac2ba82a1109905ce6dc8141012e1c04383817315fe28b45348aa116422d3456a8b451d124a1c2548f412162119455e88e512520424025882b098a42ec208804f08fe31547f28aea82e705043bc935b0ef2025c38087070282416498c922880273d04009861b0bca3e040b981c318a94c6600883a5219b2f144ca8d43198e08ec2088a48a0b349a470d4db98282025c3808db9168e2cfc5948b1b16a640de39c84811e7b40dc5b08a629b73050404b870124f236e45978b211d124a1c2d44db9812e1c040a083278f6e0c9c5f3c77914cf19e44104327a4f20c9c94b92690b5125a63238b808f6f37545924141812e050430985b50d22165c3db80688283050458580970e0205042e2866924f22c0c4b48a2d15422c845a685690952) (ReplayFast.packedGroup 6 0x47da4dec1d30ce526ae5728ae31d262baa049c7d90ff6024a019c3a5107a444491283750cfe00cc8b14773850a18fc3b989ab206a20824d5c48902091dce142863f274a2b745728adb0ef216a2205c7011e9509869b78b08820b399c142409381262cb45a88b430ad2025c93881050d3a2d2c3fb8b59064e25749518820820b024c2058ae904c249c45a187f7165a15a45a88b590bfa0e345c38104864f17f46048c3b19a63fba130cb0f0127102c142863f0ee609843e887d30fee0c9c4d58b3f1652024c5a989bd181230ec3588fef1ada2d1c238872f0d961c0470a8b4e937b25747bf8d71104926ae3b9840b0d4a0982193c7f7050a18fc5728ad715ba2b844de8aeb15ce17f47038ada84c30c9c57287f716a63fc43fb8b5316520e942b48489168e2c6c1df848107ae0982193cc8b0fee26ac3fb82850c7e1edc244832716423a242d44c8b850a18fc56b89bd194e2b9a4dec0110e0e26f23b9cb0b0ee6102c6458ad90fee26ae4d5927e99171a741428a551cf22b64584870107262924717918104b91dce585840b0ee62c0a5c3cc091876372c4a0488b911603923b9c28514aa39e456c83930ad22c04254877292d331cc5a2476ba4c2200a205d35f002e2cb45a88afd0d4a2d4431f856910c204164ae9072802f4d7c205876b002e1a9457c40178cba197c31f89690fee005c59489f316a60f740828b4f05763b0c4ef895f1fd2042451a4105891249e200bc7f70fa60cd434e8017020a2e1c41e8c4b0575041619a81050912014419a8b4d16322ad41ee939d12ba32344358e6b15992e1e34e8ca7169125a63528b0a8ed74d7c205865d0cbe18fc3b58b0b12d21fdc5a94969907a2ca42b48af9065223644728915183e0cd41ee8969020a2adc58d80e11a8221ac1a78481159e0dfc7538b4692d32be41ee832911b2276454a8a2114ba2d3c4cf8821100e379c85e882509f21dd47ac49638e0e413a3b5d35f0816197432f876b15da258c9588aef09520e6420f93b48ed71fdc9af840b0cbe197431f8335170e005c19485691ba212a49724105907a382c0f483b10b761c1c029815502a604546588105062e107c64540178ed62cbc41e801712d2312c71c40178b8a005c2448b26802f0c5c41e801703d20ec492240178d5e20f43348051002e39ae3838db9875e3afc01b4b87960615a41948915122e4e74580440ba6be102c3fb86a516522cfc57c87d10c7e024c5a9907f1c12277c58d895312be3fbc25b85aa937b20ec1d7831f1dd619940e58eba899b1f3473587c688174d7c31f840b14ba2cfc5948a2115f215a4194886111c624544bf89df183e4ce43fb80931e362d4a205d35f099a2e1c31f89bd0fee102a4decdb90fee18fc4de4db9970e18fc7504b878fee3f242448db8937b0ca45c389bc9f930cd44db49bd931648124dbc83b22de00423b5c019003a26da2d0c76b0b41261600c801d003626124dbc01b137913364db84cc88172bec25c840a936f1ffc19a89b7160615a47e48b06970f0ca42b48fc9170e37429b1c573095637429afc28516a21a943fb828526be2d62047c0e11a82023c1a9535f850a2cb457e83290ad223644ec8b5114ca2a7451483dd100a379c66390470e821cfc7ac5359934a22da99cc0e30bfe161a99bc0e30b0d41a63e8906890df1e0443750b5a19242d24a8c56912a14316334829aa1030fec84045d78ad6175a621c3f518853c6e78d90c48a8b3c6c2a2491d9f6e247275fc83f1d7d3a567db8e94a5ff28149d052e7907e4bfa16dc0a705b548c60e092e683630cd40d85003803a400a50fc6a5143d053e918814e9ed720fc7b5412186520482998c5b726714bf63ac9336a5eb0ca49b15247872a491a5f0c38317c1391641a92fc9aa3107c72244e989d23542967c38d19ed4b3629c84b288b713a422d51598b2a4562855c2d921553f2619485fd1f92382236bc8210dae475a965cda316494b1e32390c2a4db0ec42df45a18e621682142c7f7050940c681887cea4530d3c98088e49d5b12045774cc18542352a142c0131d5a0a1466090a3907a30da660ccc124fe0a146608ff1a68e48a46ca8af5167e1a945468a5714323fc496b4dcb9b96410284ec22f113d35e62ba8d789c5f08a488b4cc180263ab4492828494cf142c36542859d5a0a140098489069620f493f8ead00260a141a5883d09124b347568013050a0d2c41e848914ce2bd425c8cc115f5299e53390a3167e2d3c941909d1635299e9a392290e6638bc53352299b2a2d0289ac5bb209d3ab692d8285002644d491483931e96420c3f991150d0a17949968edb1d5a1b2a928c4ab0dc548a6009915790723d2a841c5bb210544d65858aed16062c0456c856906521a943bc9298a09f0ecc3fa4d3184160da24dbcaf509724cbc32389df12be4d7a46ac863136d13861148ba4850b13845978b5315fe0a1433480130b8a34c45a68b5310722c8446a83291e962baa46ac5690d3a2352270c013050a13847a3c83d0695382e41e85bb1e8d138627092cb161613847054f4b87261fba270cf4b07323d2c8278393073a0e7c2708af725622b5c5608aa900c22bba898cb4715ca2b3c55b856900c22c6a270cb091e960e4c1cf904f06fe138456c504f87322c0a030c38100c1005e58984a9002d3afe18f8295052e080c8d1823908aa0b5c75f4f4b850a)) (q (ReplayFast.packedGroup 6 0x3ecc23484b104b616fc02986cb28b207643b046e5a6ca20e40b887a90dc926662b48998a92b4d940b886fb1c0e118c24780790d96291407e87e92797167c8558362a6cb1bec7a5531b8ca220aa735cb110be62c0a0b8c6fb02e23d2a0cac5bf1c0505c637d93db032a05c408c931a82e3065441686fb27b6381c3b080790d9613fc73581710ff9065637d8dcb1c0e249487f81950ec21b2c97d8e83013a0c8287fd4530f0e4f2a0cac6fb27b60e4c0788075105a1bec703892506c644640ca90ff09664b349e485e50ff94c6e0b2931a9aab024409946e58df61b2c9b287890f0e3554703848d003a014c03c8ccb07264ccc37281172929076608b81d9292b03dc0a546e58dca16fa0b8c11902e2315406792d101e2142c03c54939006201c276818123c952468e38078a38b1d148e253fd8b6a4ff2a47c23100f152364169469206220743f782cf050e10f4190548b80463dc2a44c6cb0fca2072a43c20b06a9129e25184a716cd26f62f789bca90b270459d8b450bd22cbaa41c32b0d5a2502a40c6ff0fdd51fe2f48641169e2e0458e51d58dfe51ba6b9c6ff280121766b98c0910ba27ac61d839f190e4754a3d8b56a8fb04ec5248d0f139935ce4ae85710c8235cc412547b90622c32a3cc7f915f521762dc8b1d10ba2caa6b0cd610b11249e9e484de895f216449385691fd216ac40c800d095d2e666598b5d08422e62a3bc69d1b5551d60038b36a8e315a4a388586a8e72cdc4c68b40a31b46344e35471938217a459d546f9d22094c54f546d870a0cb406a83509b4f321c82982110f1630ec34f8da71aba47c419e83e5128221c47d190b28a6314c429e869896eb02e40c58b74a8d70e9478151a581fa0eac2dc91a502a951a675d809d05ee3cac3e24ebb9dd23aeaa33caf3133e2b7aa32cafd02422ba2a22d4451659518e16982d908a1518611886cc804b0074012545f8df23552a2ec73f0e8221c2a2dcac3070e2aaa8aac74922a9516600e9404a8af1bfc6d854558eaa1f22a29c6f50dd5514638886eaa89f2bec57b8aff09723922931c16303ea0f4285ad0c924c642d268fd2d91a3d513634f8f64a8972124428886d11560a741ec816307a10b2e16582aaa89308bc1d38360a47b094c91e541d822e50728bfc03f007645fa39bc73706161e72692c03f00763492a23c481109d511658f848116952dae5928b6b1679510e580911d16115106577911d15ed22e65d3822d00f1086e45c821aa87f1a7c6e853cb8dee4f2aa1dc03b1031145e2fe85691392271c4e88c7d1812330c4c18e511b22404c7f4910d0ce219cc28b943aa87b113422991eb23fa0b640cc840ea877069c08f8a7ea87317f4997543795da4c0456c53f38d3e4c027cdcb1d1f364fcaa1acb1d1a5e2d22680cd01165550ce5958b131df22ca2a18cb3f164a4e7458b507fa0fe2c92a17c31d0f8d50b653a911b14e150ae5a68cad16a550a611486d0973b2e745cf54278e4a2e74971542596ae2b9c1ee8afaa84713d42778670a8431a7c5a64cbd964232f45a6541f9af22502872c87921c94d8e3539362a83b0e441bb512f8b6e44ba773c3191dcd506e029814a844f089c366541981f60da2a0bc7db172a32829c3c44f270e114aa0acb4d15d62a0c56a4e29a79238a43658e672771504e3618068a4d749ac5ab5411934250445cf8b08a8232d5c5378b4ca6db4db457a540f96d20072a06cb4b0e722d62158c46d0dd508de1588236a817094c1925335904e0df25adc5b9233203ec1d593350b720eac5ad80690fe550262dc9050a80f1d7c034540589664f2aa01cba51ea208cc03b8492a803094c1ce93ff953e3a429fec82f0fd94fee9e4846d2795484e90989cca7f31fbc33e87f2a7ef1cbc36592d8a4db49b43f7425784ae006a9fac5390a7a1baa9f9d2b90b554fc617c82fd0dd94fbe3038b6ca7db2b9c59592b927d72d2455c8ad100c22c729f4c48127cf085c56253e59b921afc1a088e2a7c71a0c3f653e18eda2c729efc4b108dd4f769e580d917321bb29e9c4b327a54f6e02280470de12da62588b68a7b320c462653d7962e4f566d18b1ca7a71bc437583010f1d4f469658b2aa79f1db459553cd873a3a429e5c6f113ca1baa9e4c5370a661baa29dc6ed0a761bc29e3d1eb089d4f163bc8b1aa26b20e43839134a7871a9439353c189b614429dfceb70ec136e641c87071b7244d402853bd8ad24a623b9cb2f169a2c845758ad5157a15a40304285907245ba082c2d7047100ce0118f50802f024c3ec87fb002e0a14082865d0cbe00cc3b94197832e11529ddc051052d4ee69d386cb0a0601e29dacab71572001c55a426184c22c2a9d3c6cf05ae1b2a9d0c3b31de54e6607083529fe30c5c20f8ff0a6df1de4594535f943a29645488b6ca547143c3b24ea9875e20ec7544315862a093c14a527f96a640b45a652618f9e1f1417b8320a3ef1f540305163900e201439c9266a0ff2cf45a0911d162d41ce5de80d918a93a9e1ce8ea69f433e84573504f873a3bca7f8c453089a06640f646758cea201a7e4c69d077d3afe41d834a9d773cac3e747b78f6e2ca2750cb3d252e3652749d347105139ae212811918a933262b48cc8822703b408980ce9ccf01d403987649c0f01cc1188ba69b971c141d491809ae3446489b8363046203dc03c4cd38da201a43664c8b8956) (q (ReplayFast.packedGroup 6 0xea451591af05023a4c3f24a2b8dfe1c142da80170cd21c1c3ff8c5508224d1c4158651268e28545448b23166e28ac58a4e938dfe005c33487070e0a1ffc52484111d2619449a38a1515122c8c59b8a2b966a183459947e58fca2c5c2dd8b0107520ff4967836105120a042268a2b177902364c0897f12a630eca4a808d22ed532e58e8b211632001c58d49d5966e275459954c9929e161a058cb4f163602c45a354c788223a42a62cf0b0291530e3b48ca4a9830e74a4054bf964a190c59154bda73a2b6a079c0f30129439632690e4a97725947f454b992be254c4cc943128e24dda473cb25164634044734bd397a62192850c39322be02640e390a0a96f4ccc0f654b58f0a104c411513f8bda44fc757535d907e4d727c9c6a71f25478e8f18afca42b408c90a54b38d9a1b2c118849100f152c62848762a95f0b5c11a54ad8df24602a55c643162d52a62179218a8fb3edc50e4d8f96ae2cdc59591750be6363a407c41d003104d640783a128fa0ff4129921724324b3c44f8135153e0a2422a54a780f218d418c92bca9071bb429d878ea8fb485c90c92cf14570324515529b8dfe5292281c3a127b61434281850f2536520c1fe8361044251f2a52c831186d528e3b68b54a9272ccca48c359166d520e9ed850d0a1e4a6c60683a129060934110875f05231bf418f8290a9074f6c286850328fb025423784b127c7489490c48af915e075a9edc3a11e0647f4a485397a3d61074228538d8b7632723c4c7890f0e00629a6c5c10d29417e027905f16c94b4641b8c29089d0c8e1648322a59b03f403c4c6d939224fc63645459f961512909c7511195439e07d85b7221d41662b58d589e6f084400589fb069a062c79b4459909a3ccc22c8588a0070e74382946e9f97208417788249f0317cc20881af089e174c1eb891913c645da634c3ad18d139e62b892989aff19442d441eb8ca207aa3d7c82f0f5e4f8a69ec3a5183533662868596996312045564c17964627ce4928b2a93670e4c1b140b19bbe336472040478e863aba00ec7311631006e3988b26803326cc4f9801b003a00640238cb1016235fc7e549f78c0a26e639f880287d30d441a6818b058a0fa24d9ccb1016234f46634985a84616124a5c04b2275248e37c86f0804b00944dc45db88f229fc33940258036007400c8047004a248c4a585db13921fdc4d98b5d1876261437e831f1f0126166589003100a485c50193968bb7305c3ed85da9247006c00e801913ee3192012c985182e176c4f98025124601068d88662804b27cc60b801d0036006402080b1012e4164012831f1cf141663b8882313ef10444fb4f81803a006c00c8041016239e61ca829490ff0ca42b8815f021a0354273887f11d930be3838c2e982f007400d801913720e6460b47198ae61c626b1cd630fe1397e72a895f217640f45b34da9875201126b1c7f30e0e211a5cec5050a161a5a5cac5b720e1295606f858693af0e945248c3304b252824eacb2316622ceca4288768d631f845ca905287e70e841f945d7987630242b5917710061614162818b09ee21b442b8065112224842eb86b101ca0cfc4ea87198d562502358c00d01721ac424345d7981215ac2c2893f08ea275407280b9016e250438c85d693ab30248229483109124963288ca68d27504c6cc446d98be397a0e1c5b5220504961c980448227190c59d40458df624940b8915721ce01145838c7308223154748947c815702ac4ae4045808a439c8ab85be808b095437d9157124a2c1c37d8335124a05c48ab80451ac6477c0898f0b14fa291c5048b1115562c245618b01160a012c0e18f890ae219cc4de846d119239544af8d7b13fe0424086812506f2282c667446d92d6277c2e885d31e36524a0e1c98112be20942088c55021227fc5824113a1ce477c37d915702e2044c23687870f12070c011801d13aa27342c88b9c838727540e193da88db275423686ed0dd6416496684b306c2026c1b287fb1b5216442f2446d80461bac23484b108da19944ea937b0b221fec34985e488db27545ce859126f5044e37d811304af0ac49e489d682271bec8ab8925271901168ab81710df624942f383930226477c12a89d504ae29545ce938d0dda1bac12c846d00892e767c092d118a929561c986fb1ac6455c4928b05160e17b45884257872605c4089825513aa1bec8ef811b20e60de43c38259008a12c437542558df65002089c3931ac61bec8ab8171124a0954a008112838709647b74113a90a1fec1c98ccb04ae04ec1bc8c550226096c0e1842684af0e4c1b2948b1399044ea4287fb0726179c1bc8c5504b609642088e79084e179408984cb008a11b4375876912d2499c5ce934c84ab455c1c98d63290a1fec37d8171124a51bc52a86fb22ae179c1c98d63290a1fec492911528de05c42f293c904ae0de412c92130042249c03b825484af0e4c0b886fb2942095c12c81c7149152864e680c9242529561c98a551cf2292462a825915460084526549f905a20743ac8c850eae03f42cf8b7300461252a4ecb2516d61612a4dc5691649455e37d9156a9331944809549796661ce459d5495a2ea1624a2ccb2109022d32372cb3316461b9458a53658abe49823d4c101033e2072372c69f1a7d05c60b886fb072638ba0b8c6fb02e24d9441c949519960e4ca0086e51ed2) (ReplayFast.packedGroup 6 0x2cfa898cf0b24f215ec9e2930f23724aa428d88610bd22574a184e1d86ea0de42158e1d226119862bd82651dda20b42df8be8896b20b490f8265073240ac9228eed17d215ec3fb881d089e115421087c30f6200649bc819f0c6a14042df8eed04ca0e644168be90fee487c37d8707027619848af853f004612d29bcc265073220b42278411243e40ac40e85e71dda1fe446287f70df609fc9678f0b10564aa693c93c5261e46e494b848106522622815c81529a13bb61328399243e20b48158c85102a1ee4776502b905a09945f4839925222f7c3fb921f0df61c1c40e8c290abe4de4922902b149a1084a708666949b0ddc1ba92a914994de6221842d03c64b4c1bb837502360c04954c01f04b94a463438f80a2b718ac6145131827a53ba737ce6f0031099658087f704ca2c12783cc7316610996898857b04ca456c2bd88c5243e1bec383827f0726203493c83bf080647248088f0693d716ec4f55131a43e1bec416811d0af6456c46287f71c7a3c2c94885e9148e29f48985291967e1a7425481eaa2b709fc3fb921f0df622fc9bc929112c1099646287f7243e1bec383827f105a099428dcb3315922cd456f848100c2085c5588bf31c7a261c785851a84cb1fe41325131890216144a789131f2e330c8b989ff20ea06b4a724265a43e1bec462870704fe20b432891311c7a4aa41328b0aa26344c458482659a5225845c8892f12ba321c25484810d3a456c65d84c5176a099493048c58fee23144cc54ed966a15ac5944e6180ee01cc31a8e4489274b3c0cb84931cc1231613f882d29da2fa446292cf07fa527a462c7f729da00c44168f0b1e821fe490f86fb0e0e09fc2b885730aea2ccc58a8ac9142a2b7c5588a5315122bcc59a8217118953be9868452a9db1fdc2b88b04a9d7043c547549f8b22527aa74cac51a522b3a90fc82d22de20b43f78393105a1fbc1cc921ea4bf1e2c16d521f905a1fb492f85b90b6a1fbc1bf87f90fee3c2c90f80110ae22bca90fc01115822aa4577804b218620843b4921ea4bf20b43f7839f24bd51a62f48988a4bf20b48b7882d0fde0e64580827f16122b0ca3487f71332497a90fc6ed0dd608ec24e85ab243e2582a34c82d1e954a8604d80990f2549865608329157d497e5558ad900c22c0a909c8e51829033e067809482331a7c57140438232010a75dd41b0b7d0a1e3288b3484ff1c0441687ed1d7609fc38087510d9a0b3c365882d24261fbc143823328d2008c21e92a110393aee13f87010ea21b3416786cb105a16d4738881d24261fbc143843d04664984011925e84ff1d44380882d0f9e1f1c13f809906060c0436587ed1d7616d42dd925f0042046c1be427f8ea220b43808ee90f8e1f3c90987ed0f263aec2da868304fd51a675d94690d9924ee56d911d15b9235e28f82a311ae24ec045865709d136766ce89aea9cf07a441f84549fe302647f84f8d86ee31ac0dd94b6979f2f3c7c68bcf15963c4455f8385154a539c5649201021246c44c654e7979e00443fd8ac0a9c71f2422287c4a08b1ce45664fb1891e1b424e5c7db13962f927c6c01115812f3e55f8f1106fe0e145e7883f15a20aec56087fb1c622b22164c44b1f1a01cc16483d50ff63bdc900811502e93e369018374979f2a940f48abf179e3e34229844f05a2480c1ba8f8d88320aec5604bcf954a07a49228fb1179e16dc811831d08aa114c8558421003215742978698979f2a940f48fb11f022f3c5634f819f1a39c25e7caa503d23ec45e7844f08aa104418e82cd18ca2b225e7caa503d24914a7180190aba3ec48558f81082210ac5e792d29f030f5c56a8aa503d22afc5388a3b08a60b441668ac90ad641143288f8118c9538e77b8aa49f6307a49228abf29c63ec400c8421022e113c22982d100a6052c0ce9201081d411632885710be645dc4ef89d912a6257c5f790451fd253967e588189f632b540f489fd14e2157434d86970b6e18fc32e8fb1158e2b242f98ce912d6277c2e985d1100e200c6328fcb09da06bc54b54e383d2491477b80190aba1a6c34b85b70c7e14f47d88223089e4b441f8875715823dac1948e1b1eca2b3c34f86f515993e361ff8f8ca9c32074215852ea48b0c5c92254df91b2261c4a794dd976a0d1e1a38588a91b07a441a83a307fa1154840831d190a39c43d741fd8d5225040fe86de996332c45574f0794923c1c5de5097871a3c0ca5986c706d535ae3138d6a924724644d347af87fa1ea641b881c89c3008c270449386ba1ea20cbc3fd190a1ee40cb836284ff425c41687010fde1d4436586cd0ff2207473d948d09261ebc234827f1245425e4169096a8d351a4a6dc2cf0641484e9098751125a20b43808e0728c2536675d94690641535e3ca8d011c4d500e07b9402a8c320cc7389261103a157c77f540387220d8a078c0f101291d763ae94608f5f1bec3a886cd0d9620b48ab803304b2500c119846905aa0b3ca29881d0f5e1f3aa6ad0a706c5534e1d585bb1c054786321814883a30e04098812f03a24782a68c7b908a9533e4188c4aa99b523c1b053ff92322402654c4b3241a32a2936c5390392006291ac2530dfa4ffa1cdc39b246946be0118f6e9beb37d486a4e93826204cc05a80e8806714ec3788f6f25f600ca5efc82f1c7928ae37b926d17bd109e04d809d084d1f962da85bb0cd2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x39be32383970c922d543ed89c71986337408488210b6239bc3b4849d28a1337665a8cdd041139be3248b550fb6271c6618647072e19a441085b128e61da424e86eb21ba20946e394130822045465a8c330411045608b81151cdd3f0e281945e97432c7493e864916aa2d3c334811d1532298440cd281236219a469485b10aea324496b8fcb03662062324c68b0c922cac00b8b370ad62e842dd8b410c823ef25d0c68b0c92005c59b8b2b25522e847e1904f28fe2d227e1d2a9073e1a2c3248017166e2e843218b2b0bd22c745a780530952198c664895f01a226047e18154a5531a2c3248017166e2c745a792a912ba198a954cc090d16192400b8b3716562d5c2f9856b023a2a645308a25255145460299150a553175c2c351998952426e2b881eb8d4a07aa7f7c5710ca23ef26c2c0fb1b0919263248b0c9f370ec479fc5b90fe52fa62dc88311e7d19260188b410d16192242ec15d16d91a2e5f48f9b16821a2c42e93d3108e0ec4954468b9f362d04345894f19862cac7bf92b9250230244bf8953023a298458e917327a62d5c9928e5118e63f2c33981b314fd3e6e5f4883d16191a2e5f4937915ce0eac7cd85bb22e2014c84d8e010d1646627cdd37917d22d0442e8b2b27822d249e98b57108e3e6c7f753d3a8f62fa29e0cbe926f22d0442e8b2b163a12046dd947b26494eb6202836290bb2b9c1d585b916b6380c59b885d16914de65f48b0d076220c441e909b255316e47018b491e52014c5ab833504122b443f993ad255226046e489a8a553380c5a49281168219cc95481cf26f14eb65a08b570bce17b459b94070b2d4de60a981090ff651ca954c95d190e26a284dcbe9161a20c45ab883d16822cac7f78f9b21362d227cdcbe9106220f49928b2b25022d045ab86f7064e25744bf8f9a97d32a64512839f1e82390c5958b49163a12045f48b5725522b9c9a88e3d16814d4632385fd1fde30244a9897f13be20947e58f89100e417454b52a997d22d5c1cf8e4316922c747a08b2b090229845128c9b0b762d0499292811fde21746048953166e25fc4ef8e510ff63c6c57d4be9873e390c5a48ba117d2217487c4be997d24a263fc8208a4731fdc34f9469166d48ce2dc87f0a43f0fec22551e983964f72688c5e9090234423dac7b50e15475600b8693235e20e438551af819216d401387b4a26340443bc87b51d522c2a3dad01101921fdc3af913100d21fdc6cc87b4a2630e743fb913120221ed2898c0c90b6a1fca808c0c90fee1bfc7948e1d0b6a01448088da91b620ea481588468acb46cc07e859300f22da42b293c0a057342c21c9218a0230324800cf291dd9387e37f8e1e820b041411c807720613ca62dc83b322e1032600b80c907664752064c0c9002e3bb637f80511c3f0e74129860b1a1646bc167823896e720f462642b18b7e3872064c01701920ac42df90e885630ea400b90e90dfe36c46d487fb0fee19f4342883d00a2387c04a82b1222a1792158c4db056103261d4801721d21bfc6d88da90ff61fdc01080c90cfa1a1441e91150bca4f249e940c9802e3bb400f8f2916e6032490b4f298fee005c6d486ff1b6252a44234eed8752005c37f822b25120b449dd4c5988aa11340de8c589cdf503c04a4e1d873a45c23c7c2530ddd0ac63c782b1124d1e3e29b878f275a02649fd4407833a0b541ae840697d30ecca404ba1815a2f7c5a04b798eee4e0249dcacb00c22cf2462caf115522bbc560806115ed198655e8b2f0cc22c82416c26116211b765558ad907022b0a330caeb15aa01845a644b596062aac56c92331609124e59e8731168109fe573893b15c5065e5888b0328722c1a09dc4d123d102b63ca882d04fe487c38386fb0fee231425a8be902761fe405681230b6a49e47858197168e297458d8acf156e2be4572821700960e04194851b10c24c04a1f8917118e261c2528a2304f609dc3c582df05b5065e3fb882d096a2fa405685b51e16487c37d87f904fe49e4091813b118a1c1c0cb8a4b141a2c645628a81155a2b6c57793c5260238fc1c0882b130e23942568f1f1a8e37bc39d8f58832f1bec93c8265032e1982132d30f1c95065e28d89171a5102b63fc813b105a02b446287f7243e1bec13f8b2716262c8c5948add0d3a2bc419481971c7a2c942548ba0832f02b43fc8af1027609fc593921f0e0e4e8c56e86fb16522b1c5898a85142223143ca8aaf0702012c194869d10c223644638995130e239413d92390d7a3c7c6a3830f08fe2de209dc4b5073220b45f487f7243e1c1c13f92cf04ca0ff40cb881d1b164a4473091c9177a404409d84928cc346e472544b58fee2c1490f86fb096a2c2a28dc329122912d613f921f0df6231458084a924f207aa132c82d04fe0e941fe8cf7293e324a080d001154902b6132857b0fee487c383827f105a2fa41cc8eed1cc202b425a83fd259e0d84999814326a2040225aceed0ff220b446287f7243e1bec383827f226202b47768265105a2fa41cc857b0fee3c2c2df813d092f4c341bb40ad9dda487c37d827f24f21fe4132882d17d20e642bd88c50fee1c1c922902b096a30a41fe88170cc239bc785855b1c3a08ec12e8023092e1444265913125521b7428d8ae315ee0ca405646dd96362bbc56d86dd10c2265228dc51b0bd2390479485d0a5532c5c598927b1cf2) (ReplayFast.packedGroup 6 0x6441d8f4522964c2282ac37f25b21cbc56a8abd07020e1c5758b11281a011441d8c9b20aa4894210914baa0a546c6c5914b256a2034215855b0b22164c9648510aa3708d48e4811b1779541641d804500ee0fe418e92b51aea0894a5b915f0062528282acabd15aa2c4496c8387281a20ec1c08aeb06fe54141fc9054aa0b2b5455e8387281a0e045758c550212292411d92d9162220ec7a58b2106fe01145a994211ef3546ca828ff107d6293425481411ef215c4a4b551b806229248e4880caa0b546c82295052a3b1ce455a551b95aa2af4a82c387281a29248e48d8a88cf20fc8fe844f089a079c18e807885f32c842e28ad525b220fc3ea8b4d0e7a1ceca108a2d154229a4397895d12c2245c49f89d10fc20dfc1c1838715d62af40f4924505f22d4c0e08ef715fe00643c4832f0662144c2ae92d308ce0ddc1ba82592476115c79c884d0bb2013ca824467865e2c843ea8b4d0e7a28b45508a69082210ac4158f830e2a2cbca2c8a9b0942119a17cc7d51ee907061f58c43071a106465a837503820f5417c82070596220a0e0d51b038253c2a8dc0cd038200828e2c86d238a08643605519953e0dd2a8bc1ab03ad545637c8096a9f730ec6f354eb8fb630f46f34bf58f062fd2707c1e9107e31a227ec1b31049030657794eb15f653ec5788e0f018213f457a86471bbe26044a9895f1b76404c240849d15ee365c7b444fd89fa20f457644fd89fa53ec5788aef256253ac57d8e0f018226c457b86f706962bb2a89c32712fe366a515c83b145532762da8c9ca34b16d470e4c398b6a30e27d7c6fb1d7d07be1c98f290b723d0407d8d851f5e014c0a882d5234a380408b8079088e07bc41792aaaa230e4c12c8375177a543e0e3811a9c1f383c57894fba9f600c457654fba5862beca75c0c10df63afc57650cb840608ca707c57b1c1e19a42f495110971383e70780c115ea15ec5778aed107a0e949588e4315ee432c57f83fd28831a7c1df50cb95ea2bb441e80c11c1e0e9472191570af64ac457d8ce315ee2bbca20869f17120efc4f08ea481231624048812e9c1f2bd42bd80c115ae383c37b86ff25622314a078aec9c1f2bd47a38aec89fb2bfc0568afb0fee38c457940e9943e03a2060caed018213f42448afa89fb2be427e80171c1d13f60608aed09122bec01884fc9c1f24945794bbf821216ca5ddc701177519063208e0f12f503a62548571125625742d78bbf021e44ea060caf70c6e02b457f8af929f615ec34e8a0514f2290c576803110763aa4091839915ea2b045548aef0c8e012c2548d95192240143c28987113624a46be8f731af6030472890cb18e621c443c84110352223c0d2810f21720ddc09583811fae046c05980e88183257c4cb85ab0b6232ec06094ea9ac70e746b1463795f218dc57f950f2a231fdc579550faa1e2be2a7dcaf9002e2bc45798af715de194434e8b810b5217cc3b894fb15fd543e4928afa9f7308447dc85a2aa1b07a41cb8452aa17263c60f8dbaaa131d1c10a8ffaaa0f15ac71555058e2a20aaa81ccc50ea230a47ed822d903a08b473850958e624252a80c60701be375a7efc7df139230ec3028fdf1859169e8b485a6a9ff19340d58672a35b19348d654fd8df22e6482445d79812175c8ba4fb98fa21f547dc54fb815a2bea8d9c6cd296608c407e859b0c6246cc3fe54f983c61a5a887d10f0c4e03e48388c4f044f485411380eea9ef010c0b280cea9eb0e54a3754f38b6e166c83880eea8e329ac2e38802896f12dc2c24d559aaa161a926cb450aa22d5a5bac76d249909961328ae48f6b15eca3845a180562dd20bac7d9040105be34f85a0820f02b408340f58f6a025a04ac0f5012905ae0b5809482cb059404a410382de0252075c0eb012903be077809481db03b404a40cb81960252059c0b3012900860108174803f007c0814179803e05e2a78c01f02e9046e00f811aa9df2b549088b20a9d32abc55891771579539655e8ad519062c82a68ce6b160952a67638d88a93f17c42c34c17982e2ca2a3fcb3b0c822d12a3dc5b5209d51e66538b1aa8e72cc44928b3ea8d32cdca28c8f9166950e656f82bb15e5504e3248ab8a81f16ec888540781a245d2892c1e722494f76582856b16054f4e068810902a14f065ab8b53124a2cea9bcc65129d1494e9298b289cdf1154737844ea38f1044227476b8ed62c0a27ec4fd15f1437e50890df18c143e67ac8e859d0a21e20b6c16d0129425e71780f106c5396e2b48bee993f2d543e993c115ce0ff41b0820b193e396c41b87af0e5e4de48e34e5ba7822b9c67b80d11682425c59593d31392302472d85e921f14f4e3ed8b54a12f2d543ed909721f1471e6d58b48a12f272449f8b4116aa4f0457383fd193e33dc07e836104161f543e98643186a37fc8e385d90e2a36ac5a48c4f212d471e1e29478993f4f0457383fd06c2082c5aa87d50fa6179c64f8b4127a639fc30e8d4f238e08c459b8ab915a22d241c387df1b56190c6364c9f99ee034441b8c9ea7a72cac9e08ae719ee179c0688b5521be396a9e0c32928f14de61fe875b189e08bc0f392d108aa107c9074c9f87fa0d842f386271ce22cac167822b08aa2b440f48ab9070e327a954c7d1100615f435c4e6f85ea483a28bcfcb0a2d206658e864916aa19a408e8a9914c239bc5a7927d1031)) (q (ReplayFast.packedGroup 6 0x297e2dc839f1e824c248ef883924b528be3fd80c08ca715c4329810f0b59175e2f985d6942f180c69a415181da48ec0a849e787223e0a485c0691b3110ee94582f91c3610ea17cc7ff05f2503402f890b002e1944a4b490b8ffe0be4a0686470062285a462cfd11049221e3a08e1b198e28bc601485b8bf23b5a21dc05f23190be602f89e6859b408c89742638ae21e9a08ac1e3107e1ecc2af939680c315ac240888680bf297c39787ff04c601849458a07015e3cb4a0687e10876017c4e381a50cb6330c41291cf036615c42d89497093a045486e801880bf0b343ff8a5f04c601849458a07015e411439f87e1087627244e789c713a232346298cc31902017c964942d22460be442d842b07ca3de469a863f1d9e2dfc412485b8fb2129432c8c7b20fa080420b889712150be63f089d11902273c497873f00960be421584a51862131a17cc3e501ba34d40c48cfc80bf297c13180612516281c82287ff015e1f844e88c81139e24bc62989c708760b3439f8795071a216c215805f05f25474025914b04163c045e5803d05b50be6945838d0e5e297c1318061140e1ffc05787e1138e330c4e48c09087620fc77b81e9121a491494f801905f218fc32e8825292e14ce208856713fd0be60f48a5f107e3e7434b85b70bce0be487d8d34859b1ffc3978a5f04c601849458a07015e411416e8f2d281a23143f0843b139e27446298c811f96405431f86510416525c7bc92c9071a452ca8e8ef70032243408a855d0a6601a4166514b80960d841b283d701a234d47d7c18902653de652f883f07ca53ac69a82f90bce06240c6912f19fa5472796d28b1f5e297a462c089010601f439f8a5f0ffe1f8421d88c5139e20fc9648c531f9618fc3289497202a00b4161821710da325c41184111eb20b841758af704f2012ca8e8f2d03d24b9a462c7df139e314c1c68089010601f439f87410e721e0450e88231eb20b841758af704e60fac8e9485b99861ffc2529233094a396c61884c705f2012c896951c8f1f1bf43c7406180c21da47bc406194be216c09292c90f121da41318839193a0be42b494c100a6018408b85bb073e07840a9485b8ffe297c3c4876904c6503439c91c080c30be4822951d00c2216c46287fb229548ce7669496a44b040c1ea521b80a2490a8e0c741152229640d286d514be1e543ff87db139e314c4118821082222fc32c87fb16122bdc77b90490826547482280af01160b6c025921aa32b1f1c7748792a31b1ce45a34d55809635528a5c8bf1041415638a85d09ef3365450b4f49802e04943fd80c9197b0044060490d907e1e248ca890c92d30e6465a485ba08a1ffc05785690e7e1d045488a1d14b20f74194886b10b62394474860716f62fbc027905a921b1e2400c83170f8d10ee4868a170fbe274463e898326ea39447c4896908f210ea50bc739167925a648687df09f227444c193751042180c3bf843b8fbe271c7e5882513a2260c66189cf18a6297c3ca842b1da606ac0d986770b623a2c25d8739143a2c245a38af70e8251745bd8a030ef6237450b904488571d0439c935e822b20fc2ae93430cba149426c8114859b20fc8e08525022b01e4166935c815f4b64397837f00ce41544b48cbd281a3d2477b8789015e30cc29583750212006412c923b09621bac3ed89c7198627fca4b8069022902be39792d920aa25a47a48067015e32f4a068ef70f12489421d842b08220dfc6328825292e18fc7bc81e9121b1ce4934442ba3fa10ac4864f799f0635d47bc831d0aba0b345ea443ba0aa02bc65e940d12d2104496c806706fe20fc217843b1f063de617c856900a616f40aa80d118e62dac4274f49815e32f4a0689e78fb6273c5c889e6997b25a482a806706fe4b6441d80451c7a3d0404989ef83821ff24b4c0af208a41541bf92d925920e0ca06883b1e8a02bc033905525b241149648383281a20ec1bf923305f2098c93c8017292e26642f9901d168e07ae25481ea85f31ce459342638e722c62057d05500ce0dfc96c9421169a2b540578aeb26820e0ca06883b164248cc5979459176a263c5c48c1f165e04dc2c4833b116d02be5a6905500ce0dfc96c872f1ef25034131883f168a31e45a292870fb6271c6618dd510422d4c3b48377021227fc05785b1167603ec24e86eb00d24dea137c41f08420062131c06720aa4b641bf8b4d1ef2098c77b878928421cbc137852b18660dd400c810904b248ec25882f9165e03ec4e642f9a81a15a417c8b45231a1f6a17cd40d284241541bf92d90aba119c26b89ef0a7e525c31f89ff12ba0be44a0426f96423bdc3c4837f169a104491289690aba4b4c2158f83165e04dc1df426396a64b641bf806720aa2d347bc870d16422b54a10872f0952098c5978d8501f6082c1378bf308e24dec84d949684df2c842548987131e2edc5ed8cbd192a09a43b48f49098d098e5a98b2109522d34a2c826f197a098c1348c8924fd09be4ca899b190e2f6c5f9826f09893de641d804516423d045a980171ef141569458b109ef32cbc4f5947f290a2e02033d05525164154a8e904507024b241c3940d06fe4b64397914b00ce1ce47bc406780ee0fe403395049ef34154822951d070e503496c838110760d2c58c837f1e8a2d1c964872f229631540848a49047649e47bc52c98e722b8a8a5c41f0842) (ReplayFast.packedGroup 6 0x1bbe3b68ff50d3e0e4c9e793470ed2008c5b892b927c2273433ec0d11a7d15962a2839301a61ffc3b68649268e1da47b49117046212742b2867d08d24fdc3658e67228e26cc1eb840d100a1fec4ef85a112be3b3233ec76d01a615143ff83930aca4ae46658f4b108e1a1433e93470ed23da424e8e2f1c524f3c25989ef18aa4da453786ee93df104421387fb1a291bbe08480cd0b5e17944ae85a1187645da2b2c5451996034c3b68649214616fa069c7ff0eda19249a385450ed23fcc61c92810dde0e944f7895f2a2251ac0698f69222e52cc118849d0d924a8c2d8859f02120254258910881a71db432486ef268e15147f98c39074a27bca888051186e40ac5688dc90fe61ffc3af92d91fea4c2c81d809501a60fe42b287fc93df1db43ff8545268e3fcc61c9281104a10441a286ef074a4f844c08f8913be19240288c370efe1e0454c8a2514c230cc8159511104e14ac4f78ff5154608f47eb81a516fd27bea3593470a8a0e943b48f691c52445ca59926d04624a8c2f289ee8ddf1db4a0985451fe630e41a28a99144a298481986ef1302277c43791ad1da617b457d87fb166d1bbe3b68545268e3fcc61c928120660e643b48dc912be1bbc24e85b11d9a042459b8cb5041248f489846ef8eda4d1c2a287690dde3da41298ff513522b4268acc650b41242e1cf8f3e8a8b15143b694128a8b1db49a393e1018e1bdc3fb85a1121615147f986ff15a200c40258ff50d3e1dfc3c08a611062048c1cc81592066085c1c087f90182218498088c712ba261c13d865324bd337683089fe9217031c3fb85710b431db459b4545a79e1684063854520661f4c9a386f71fea242c9f04bab990e30246b086bc92170e4c1df83fd1fe516869e793470dee3fd437f80c70fee1db434f8a251532504c59b8ad1163a25045d5804b090224ac39e873b2472262426485f5220115169e793470dee1bfc3b6864927d505667c687e9084252da063c76d0a8a031c3fd8afa81a726a48298ae704163bd2063c76d28262c749a386ff15a2012c2a28a99144a29843bf87810dee3fd4995869f25b21d7c1db82090b42242c1a29281161a0e9468a90531afa083c10a8df513be31cc7698cdd1eb2397c084857501a60cc40ac80c69beb08f44124d15931e2e244c189e118e63e2411e45a18eda2a64530869f279e4ae4240884b14c62f0c4c78b89065e307c5ed89e1237e35ec402866b0b41333e2408f270ad218143038d1513be3724667950910d9345685a90c921f12db62f68df5100515169958ff3268e1bdc96c86ff1fea1a7c3b687810efe504c58e8ad1166e15145b68b8913c2200c2f9803116552db64d48a6315ce120484385b51655151654c8a2514c23fd496c83450bda3abc32185451a2a278c6e48215130635f48d689bd16d941162da9086a0771a7c35d89a90416362c8194d15a5b22d5c68a90529fe316d448587f29fa312045314e878dee1b2a2a2c98113be151267cc0d114dd15164038803058a46b43218ddf14c228942a24ba184de14ac00c4a6f87ae26ca42fc76d14dd206640c885f16822e84657c25318f2341a42fc819163a19245aa8a9914c20e5c33485b70892042467c80490fb6273c49788211f96209481d841103660dec89d825324f9112658e8b551d162d3c224849d1d0d112612984489033217c59b864916aa0e5c568805310322d043ed81e90b6e44b44e3815302aa08245738cc30212034420c82c9070616b41eb87d52159217e3248b55072e15c4657805310322d043ed81e90b6e217c4e34caf8c922d5458e857112362d3c6379048923746c469447e987fa39bc1b043c186ca08c41e08362880b10143aece7f08063f42202c75d189e03f4202906e8ebb1fa406880fb15561d742cb86d1041608bc1ad835d158652245878b010fcf320c65792108ebb1fa407d8aab01fa03443fc8aed148e282453e84710922123c77f8079160202543fb881d04621d741b081f1160a0dfc3f38b0f0fc60e3c4e78ac3125e012c7f18c83098a30c42508c65021a246a3f4ca471412166c2cf84710922123c77f8b0106c620741b3837f0fd2082c11782290d8e2c3c56180b30fc2279c4e78aab18a624bc0258fe324223c04262823b05be12743788b0b21864c14038823f269d3f4673f823106ce39fc1188631189e165436840a180ee1d6c050476f802228ba327d16d16ad14a62a3876f094a134432785289f3b17e44384f7986064b127a0c9490aad3cb60f180189daf4bec3674c218d3a1204610851a9d0b2ca45898b23256e2b741948e7897cf2ac40708b22947b0824060931d0bbe1d0c15d8a01147e29d40088be70cd64d544028a3d00620f8456e8605216a435c7ac911f1d09333e6e489530d72162406b906c97cf030410485df05762afc4ef8dc912be447c9118a75147e280488880310b762b745538adb0ad23c9c302950922e6288c9f74b718dfe32ca52fc0311d7e3aa437d8ea114be2b2c5afcdd5159d297e75f86fb10760e6452f80311fe23aa43ca839916e22adc59f8b1b2506012c5af8bc512ba20942088a4918aa293412e820302123bd44c6801316692d7e1cc8ae516be085c4d48381083226441ba8863199d2dc693c843b17ce1de425485991b2a32e423f8477156626544cd804b1342245c3cc87250cc6145426a8b710aad03a6025899501d1))) (q (q (ReplayFast.packedGroup 6 0x41e659b91771655403e5f18940984b05fc61d83dd133e201c2fc8c2528b92fae61d899f0af61d041ee8d5d100e179c27c866902fe32341948beb17720d3c7678b9321660344a2e84711f2a166c45d85b7184a002401c8a37201e0872612c4f902fe23ec1ee8329184a3c644a04c258d5a1d046124b6794ca28a45b350778e06461a812c9bb16a121760cb8a2914ca05fc47d918518ee0a7c0ad885c9f4f1c0c18f8395052d309647d8f950e36309278cc5cb1f4607d497a4c259e720f425f1c2c3243a2f8a4eec4912061089e9fa91e8832f089c61289dd032e089c2da8c3b161a267c3a18b09209e0aea704c705244527760cb82271c12277460b8b0893bb089c0cb8e09107216d46468285158640944ee4e09844e30960188196982f16d45dd4227832e32341ee8c171c122c1c41d8f19167a089c60a8c2522de2b2a612c3811849089e1058217044e2b2a78ccc171c1212245834e09982e30ec4cf872f172a1c04704820b0d99382660b8b9518760f7440385e7133e1cbc0cb8c8d065230541a980d1066a167c2cd84910b72382436e9003258d3826380883b20620c7c14d4d1989122c1260bcc170c162d3c9408e1a982f30ec1ee92e3076e0cd437b860b28020822305c3dd2299065e61d83dd032e182c60b8d1920ee38247618b409c13122459e4d1998761abc30583dd22c5305e3058197182e30ec1ee8b251a321abc8b14d1998760f744cf872f002e323459386f70d9a082c60a837f1c8620ec97b460b832e305c00b883d0c1634647b18b269a33182c0cb8c17002e323461d83350d5e221459586fb1c1636e45578ec107022b1a305c197182e005c61d860b110a32341cc883d06520f743f786fb0dfe504c4358ad08c17065c41e8c17002e32341cc8e43066a182c37d86ff0bbd182e41e8e4307ba0ca47058ab5273221ac028820b0c162b320cbcc1718761ffc19a83b7032e2c0c00b8c8d18760f741948d191d862c3268cc8391e8a4e341bf8d191555305e61d87ff182e53447044c1798763c641cc8c169d830f74194834f17720cd44ee8fa72745305e61d8c171d8220f41ee8e4320f222147a28c3b07ba2cac2f98d76a0f330ec8bb8b269d8320f46468c3b1d820ec47058e430df62ccc4428b369d832c8c1ee832915622f9c435834f15920dfca404c17991a30ec1ee83291d82305c5918b33160a3c6441e940f156221ac7538ac89e331ffca428e08982f3b0478c8b03164e122460b4f1998760f748bb4ec198760f743ff8ec124a635da760c3290d3a26644a048c1907223022a1c21d17c61d0c530941e82ff05fc53e4227806e1c1c1d7831f0b724eea0bfc17f150a089c54e8c3b1d82150c54c4ec1907600c48b7829a99af15c478c4cd38e8640ea113c227172b30ec21d899e971b33846a44227844e2a3414d807f00fa01ec02c80a500aa02a402b8a7d150253f43238a770cee335c6a4468b81a20d4c1058cd2844f30ec1ee868b100e179c4cf872f02fe2a1454487d9171a0e0c1c28a7114da54542db8b952662089c881479989521de43cc468b98761a2c4cf49f197e24e42345c72f1d8217b4546868b171a27c453e4b8d971a3efe23887dd1463273c4978cfe93e32a6403f807d00f6016402a8057070629c4a7e86a7924a29da345c68b07060e145388a7d14da1c0c18f883f2a1a3ba4137468b9502028c03f807d00f6016402a8057191a2ee45c6820b08e23f6c53b87dd0952273c49784c482ff30ec704857b191a17f42f98a8d151205fc54e80170d4e03440708a6d0b761a2c5488bbb27420aea345cc8d18760cd43458a7113ba0dfc8a88a7c8d171bfc89a8e0b0d161d0c9aa46a78af6005c03f807d00f6016402a805707ba0ca41a7835306fe27c453685bb1c064d7c10b86a693e315ec00b83810d4f35cc538417f8ad205fc538832907ba17cc61d899f0e5e1f645448c8d1812250435380db06a6082c3598a912a2a3efc36946a78652250461d899f00f6015447d86a71156058c38d92f48d4f0ca44a08a71146227c453e86a710a21aa42d190788d4f1a843539079952253f454a4be38d662f8a0bfcc3b133e1f6447d8c8d07ba0ca41c18201069e46142bf817ea01f0e041ee84e71a8e41e46b7803f139e24bc792445d88ba403a87cc5f91a6941ee1eb8d348b1f014477343c18b2a163c1e0506f8dea025a830c6fd012d40ee3ed8bf797ee1e923b2c6cb274e1d925e0c75d17813e3640e907b01fa313a291c51d0a46174279fc6a31de70cbc46c4e5f8a564bbc1bb4187830e062c09948878e7e221a6c7c2d5033a01e2545c00716750a1e45f82870ca251d459d4113a2562a2c6c786430226001c59a4df58822275a6c7cb370c862d0267cc0fb078132268bb8cf922e92fce6448bf29ac3078c9cb4d15907a00425d6c83d1895284e1d48ef293df043c0868b6683db20c41d283fd089a11540de8bad03d9211e5b88d0b05ee502a055c0ab20251bbe0708d3e8acb15143b680d316ae1b647f940d381a64f3c3b694130aca40cc07087ff268e1da43778209284a48f496c91311b1d1bbe7f9839901a64f3c3b694130aca40cc07087fb196a168408491750c73284c4a745658a8a4d1c3b486eb0eda19249a3951101a64ae42b287ff25b21bbc7fa869f0a8a0e4c7a593cf093a18e45a0883d27c201442598481013a502c4e680d11095) (ReplayFast.packedGroup 6 0x30ec1ee8009100e323419a90c51e220a6c0ba8970816f021461d83dd0012201c4cf872f191a0ca412f800b0c063b3c2fc8385160a2aac5818b070b6e10a42598b08801730ec004899f07ba201c27c80b7058600b40bf88fb0652215c45680c5082a291c61184490016498a062c0b711f646140fa8448810b065c0048b0e8093184c8974009832e00245328085016e23ec61d83dd133e201c02480c5230a07d4224825f0e3602dc0168c3b133e0f7440384f9058605fc4368329066a30944a080111f5a403a062c0b7005a30ec4cf83dd100e13e4161817f010a0024024885711ea22440cb811d191a0ca41008be307160d3c4a0857f264d01260cb860b16aa23ec64683dd0ffe0ca419a83b702f6180c0c18ecf16860f341bf883f03d210449c34009810a02dc105860b032e23ec6468c3b07ba0ca419a899f100e1cbc16184f9030a002430185f903063b3c0ba83cd25ea0dfc5e7841103ea0c7c4538b3120c20a5c0248b1708521f6c59e821d139e1b4c45e892f08e2251426440099876267c1ee880709f202dc161802d02fe23ec194885710e222b445d80c50536097c0048c230892002c0fa83cb07a210540b14449816e30ec4cf82c307ba201c27c817f005a21c445d844880130024224cd5d0439031605b802d1876267c1ee880709f20b0c0bf8857115a21b40c2808511f60ca419a8669107e07a40ba8be3089225045e78c690822461463b81f5018a172c859816301023eb20c2cc3b133e0f7440384f9010a02dc016860b02fe0ca453081b1184606142a1857b1bce2f8c95c89408a87182c5a08b371876267c1ee872f191a0ca459585b708522d24259c68b220510a661d8d5c830b182c0d88a611846065c1db8335041230ec4cf83dd100e13e405b82c3005a05fc1948ed910e221b445d81850422150a0c2cb370e5e082c5a495150d99021605b802d0c16065c0bf88fb191a30ec1ee8329010a2d545308ab90362267c4038c23070a11cc76884e7058613e442b8871216622b445d8d5d03090216042829b016e082c5ca80511f4d061610e8ed324c5021605b819702fe0f74194885d010a246c0c28abb1876082c10b8b4b191a21ac5968381069e034458f804b09ce3b445f584e51c1a202c2f385f709e22ce42cf848f0966137c36687610f322d446e1816d085250123ccc6a50f312fae532802d0e32084a0c2c1971236021442e8ad3107e0e540c2491b810a21743348c8d18760f744038175123625c67678448923720fc19a837f030a2f3a224c32902fe02dc0168c3b07ba201c4cf84f917c625041618669191a0d3c2bf90b318462fac5274175816e30ec4cf82c307ba201c27c802d02fe23ec646832902ea0e0c63b834f1d9e25c42bf8448810b19a461d83dd0652246c4cf808502ea0e0c3ee8c7d20b502160cb8085146e2a9461190611561308e05b8c3b133e0b0c1ee880709f200b40bf8f191f39021605b8c3b133e0b0c1ee880709f200b40bf8c8d06520e142398ed1184642cc43880851e31246e05b802d032e05fc61d8c8707ba0ca45328abb1dd62ce448d8ad30e061bf45a58b1f16a20864108869d128235f47d188710bf235da48dc197016e3bac646832907ba30ec59c817f07023b44273891b0bee1cfc4054eeba0de41849cd8b4a92372994016821704262d2c37a8f9316a1217648d8669204a065c5328513016e00b40bf8c3b07ba267c40384f905863bac59c85f91eb22172812c513016e00b40cb8c3b133e3bac812857b184628dc6128ab0984702dc61d899f05860f7440384f9005a065c0bf8c8d06520e1476887dd2166273c6118b91082a08047ac841317c646ac51d86fd14ed409605b8c3b133e0b0c1ee880709f200b40bf8c8d0ffe0ca4a74838508e63b443ee8a4f16463d646114eeba0de10ea48dc55d107e02dc105819718760f744cf88070e5e179c3e2853d08762f542ae883f12363ba4369831d0922408c9ae807892371d543b0902326b922ae0f480bb29cd11262e590b2830b0c7c137845303c6006402883148177157477487cd1dd642ac50740b7991a0ca41ee8353005630540bf88fb1876267c40384f9031a02ec4558857115a22440c2838512821c6c1e583d1035e02dc48d8162830b0ca40cb80bb07ba323481286d5089230541bf8b0f20f22aec1c08ad3030a486a83cc11d18760f74403899f09f232341948353005606340bf88ab16f623cc05d8c15071625c661d899f032e23ec194894104021c6c8c248ab98761d044cf48a7907e5432073c043003102ee5ca8c8d06520f741a98c3b100e06342f3899f09f211240688c15032e05fc47d857f017641e415c8f5f07a206bc2e581631156229c447897101ce182408e83850cd2170c8495079817615fc0c685e709f21cbc068802b06fe215c44880e7023a0e141c08b2d161e2b4c18f87030b360144a7e8315232a20fc2e1491ba2ee039a224cc3b133e10ec30583dd191a30540cb8b55070a2ae4586832906a630ec403818d0bce0344015912d165615fc1ee8c3b032e182c83c83b7066a08244cf872f2a2a1b2c5aa8b1d265a44c4224891b02122d3c51a8253290544c661d83dd100e179c4cf84f90c1629840bf88fb065218fc32c85e502ae0f348a092f4a25b166c2db9101a5022062807c66921653c6661d83dd100e17e44cf84f902fe23ec1948f19201d)) (q (ReplayFast.packedGroup 6 0x29d453e85430f422a6476387a290bb1d6c3d747a18a86050453887a115421f6c17cc83f063e272461d882310421044233844d07ae201417c88538e0633122a1c14114e2150c54c87691502028c05487db139e24bc263849d0f1e4e423d0c83f063e0f9c1fe822b1aea1e7e73881e7190a1eba2a1cce10a8517362e6871b95321f6c4e78e37125e42942a1c769028229c405180a90ee22a5412985428b9b0dfc3458a7514fa1f640a08a7100fe01f403d805900aa015c18f883f1c1e539c208841904de0f5c53c88ab06521c0c37e90610fb64d7c53b8a8913921a7447d8861079a1734412468b828229c40bf868b152246040a08a710df21512345ca8515021f6c2408a3082ff03ec711822b241505060a08a9d02fe15164f887da87cf0ff4959414182822a8405683e6828305041f3ca9900f601f402b807f00aa01640bf8a77150209d41d5c8f9151909d603d807d00ae01fc02a805914ee12a405180a90ee2429465289af1512395400b8d9908e2130a0a0c17f272201ec03e805700fe015402c8a7d028229d449589330012218c53c8399091210641ba935f047621720a0ca7d10761ffc03d807d00ae01fc02a805902fe29dc1a5848926be2a0434e83ab0832352413a84a9125208ec6618bbd1d9a042454485b10c7e0502046c56b01190eae03d807d00ae01fc02a805902fe29dc244935f0d3a2a04524823b04eb35242548cdb125109c641d8f4482ff015c03f805900fa015403d80a701520eac105817f26be1a7c1388a990e621aec64389ad0a8909c61388a9d0756082c38d8275154209c454e83ab04161a2c1c38a7d14da4b3c3fb948d01a203ec5448a8d150a0bee3ed85e90ad6348a13ac05700b201ec03e807f00aa05fc9af8271153a0eac10582fa84e3015c02c807b00fa01fc02a817f26be0eac1058271014e02a480c88c71192321c4d79053154202b454c85650e621e7a138c05700fe016403e805500f605fc9af869f0756082c05380a904e21bec54c85650e6236743cf427186fe015c02c807b00fa01fc02a817f26be0eac10587ef10a62a3413888c7119a321c4c1937520a62a843fb8643151109c61d5820b014e028c13a823b00ae016403d807d00fe01540bf935f0756082c05180a90de21bb424e8769200e029c054892b1caa321c4d790530f462a840568a9882ff0eac10580a7014602a454087a1153a1bdc0bf8a990aca0f9c13a823b0de2127498c90a482ff1e8454e80ad02e22a8453a88d504e205fc53e42718f422a7446a83ab0416233c13848d586fe390c41d8a7c84e305c437b825f014e028c138823b0065233e466898312e11e861d5820b014e028c3d08a990eda42944d788c9203209d4778837f14811e861d5820b0d161bd41d5837f07060e1c53a8a7d14da08c41148ef70f821e2468487530dd6538c365836308d203b2217cc6b08574ecc11943e791aa42921d5c3ab14ea0f9c54e842b15421e842178a908f430e0c10b89a919564062217c3e7153a0eac53a838308562a842178a990dea1b3c1f38a9d075629d41c18fbe885f029c054873311e910ae1d58a7507ce2a741c180a7015210bc54c842b0fba273c71b892f19fe11c446786d08a8b1db43cf442f8706015c03f805900fa015403d905726be085c345442b80fe01f403d805900aa015c9af911b1956355a1f3c3e7154202b454c83ab14ea10bc4d78dc91caa355c54886f7172a1b3a1f3c3ab14ea0f9c54685450df610aa2a2ca7507ce2a3453e8ebf0857368c54c43e788560f9c53e80a7015205fc54c85650f4226bc6e489531aae2a4437b86cf1c1630e42388a6d1a822a121f3ca7d06fe0e0453683e7281e2a321f3c3e7150a3e6c8ef85451b290f9e2fe909907cd05fe37d80a3014a382c64e8a6d150a0384099889d181205fc8ba891a885701fc03e807b00b201543978fab08550eae4a28a9d07560d941d28a7c8757251454e83ab085e049454c442f8f2a159485243ab875629b40688945153a015c03f805900fa015403d80a3014a26bc4d68e5d187604cc095837f02120d8453e8c3307ae0ff42178aa11c8635749af43ab928a2a7405380a9075603ec0228a81150a2a642b287a3135e372488e8a910dee445a4a2c05700b201ec03e807f00aa25149af8bf715422f8c3ed8beb13a20f5c640836101a2028c052837f02660e44536494597ee2a845f180d101460294610911706fe1f7c4a289d1153232045d3813301ee29b2610c0a701521bd454c873320752fde6108be301a2028c05287db13a232040998a6d17ee476a610c37f06c22fde1fe8a7c97c72f8c550912914f92f8e5fb8a6d070e1f7c4e48c3b06ce0f5c7718ec30e5e2f8c21d4bf794fa0e8c1b24beb9e0a1f6a5f1cfdb15312f6605380a919a52e562388cfe92e32a343239374928b029c054868b0fba082c4e786cd1c6e233a48dca790ff62a2247acbf70fb9217610b80a7014609d238dca7507061a2e3ee8bd92031150e80686f28967028c05487e117e2131a224c823104206dc32c844916ca32945444449994a294a214cc6306190876744942a830b20145d992a907c20f7c79f937283071a74924417580123f620b1c3a329cd041618c8078818b20bc3f740b781c23082042c3af10760c7c3838c2f1cd20a5c101810480171d843aa938a801330ec004825f016e379c0054009810a) (q (ReplayFast.packedGroup 6 0x73c095403d948e09d40528a5d007a09dc14883ab14c220d423186f518521306818881d063a39fa1d5c2770282295a148c27714ae00f4397875114c21db45258d89136a3cc213bc03d148e09d441b87f70c4e294c148881d0ea209da148c03d04ea029452e8a470fee294c614846304ef38c4530403d948e029452e803d147609dc530876d1a76412213bca4704ea029c52b8627106e09dc40e8c29007a28ec052886314b909de52380a714ae09d431387f9148609dc51f8329007a28ec3fb8a5314b2029452e839519ae27241d584c10a1a0a4416b92350ec513062cb8274852300f451d8a47014e295c41b8395014a297412982910a1a30a43b18319257a46721d5c275010629942db87e1070a28da13bc03d147609d40538a570c4e291c0528a5d0a061eba01eca47014e295c13a862714b21a7c0418a65007a00e42608a37070e0eac51f87af07fa1cbc2d984cd04ed16ce52388c7190e1aec266c20b25650eae0418a65070e296401e80390755130652c808314ca029c52b82750ff2290c34f85b7098228fc1c18329042e448c7cc88c6898309d40538a570c4e16dc523883703d21a6c3d780fb291a0e8c86094b0814f020c53291b1014d0eae10b8bca85ef0c7c37e9502850b381c3e04275949e020c6928a648387215c87941418106050453240839496020c01d803f0386295c32390668387070c51b827520d6291a0e1c0830f2a09d40528a5d007200ec01f82850ca2191c5298a571b32070c2da847101a2131449988a5025e0dfc7f88e030fee1d7a142c275050a295c0188a46850b00fc01d85b112c224bc7988083806e09d40528a5d14c2327452b80ad14d2020c040803b13d200fc32385b118e625744af8c3b13023e241428a59024a28fc54b8d5c850b00dc61d80ad14d2029452e8083010227a40b88a3f032e030454b88070ff617b45294275807200fc527828504ea2962142c285146e029452e86f7148e0ec41388e0b14c2295c2a880a514ba1bdc527914914d217f4a894285814a297408e82f706fe0a147018e430b7e20f45234285850a296217bca4f0ad200e401f8a470756296424084c505ee24a21d5c11d149e029452e86f7075628fc1d290a303290eae2b4803900760384097889b05ef330c8864285949e00e401f8275890213144948cc322fd0936070809e82831f6c5f88f30817b08bc44f8703045e0fec5d340a9845e3612052c0a514a615c401e803b007e194405e85b2814b02945328a4b007a00ec01f87db139e271c5c88cc30dbe1f445d840a5814a1b5401e8039007e005c0548d9908e2050453087710dc2266c5ed8f248283230400b40a9807a00fc05480bd92c22e4437140a994ae029e323803b219d029636a803d007600fc0528a650152296434e8cbb132a266c643891722fe293c0538a53017a366452b86470b61029e01f803d0152296465d899b122e00ec05340a9814a299401e803f0e0229840548a571e6224a45db8cc30dbe1f4488640a9814a29943808a61007a00ec01f87710dc2266c48b917f149e1a4c52980a78ae2391a052c6d50fb2025c529857123624432051c25324320e3c54f407f966e02b459c407d899a14b43e6407b852a0a5c12691a280b31b3c2348ba480af00dc766895d181230ec8bb886522aa43ec7fe40558c0a3c3201bca8104ea2a240538a9d05ee005c1428d9908e2070c06885b5006e01ec03e805700fe015402c8a77028229c405180a5015212a4260892b1266321c452813306fe413c3f9935f0d3a02f2142c2f7151a191c9ba89811caa4e4213ac8d5154201ec03e805700fe015402c82f714ee02941428a8d0bda09d2142c0a7153a050453886a7050a2a6201bc2f7014e2a740a08a7114da00dc00b8a8907562a3489a88ce8757029c54e82f714da00dc00b8a89150a235455085f300f601f402b807f00aa016453b80a504eb19045404037814e2a742dc814114e20ecc46a8aa100f601f402b807f00aa016417b8a77006e1fd44b18705119900de0538a9d0b720504538807b00fa015c03f805500b20bdc53b8275006e20f41d58a9884eb0bdc0538a9d028229c42dc88d51ac620e454082751531235688580a7153a02b4467ca990d4f01ec03e805700fe015402c82f70d4d23369af800715310c96208921885ef050453880a7153a1bfc1ce8e1d04a6520446685bb107a20e40288db705ee0c92466c0a7153a05045388a8d18e610449e642f785ee2dc2464c9c91876393c40248ab8ea230a46b5422d863e1d446628c29045a1b32431c55f23fd1e863128fb48e3716dc88745458eba167c2488eff06cd150e3988e2689671d5c61440a794fa150c053814114e22a045c68a9516ba12742594543814e1f842a18a8d0a8a29d40a08a711392273c4e3892f19861c6c20c8a7900122a849c78a95245a04244ff910a8e372744640805700b201ec03e807f00aa4d7c0a08a71072a1c6c5508bd90f4220fc54c471b814e1c6c0a08a71072a028c0528e0f22ba29b461481310abe1d5c08491a91fcd1e8602b805900f601f403f805526be029c0a08a7117b22a6418f844d07ae1a2e21d8ee28a8b0504538838f0a8a1a2c3d0454594da029c0a08a71014602942a292170212323c09840a7814e1e865468543814a02a432385428b9b08bc1f345439bc619da053c37f014e02a42e68a6d070a) (ReplayFast.packedGroup 6 0xea467b8b3b02de2cc441780c50fca1fc20b7c63b15be33dc59d816f25362c120b7ccf716761f6403f844916662cd40b78b1499ef2c5468c8cf7166d34662248f27166518ee070844916661f6458a863b12aa2e2468c8b3b223a01fa68cc95313be22a467bcea9160922a62248b3311522cda224c449160a20f4598883b1b462cda179c22f14260bcc02881451c4105c638087fd0d1a05c47ed89c304660b541678cf7084a489267bc7011d0643fa179c22f0e0a0ea4149829705e637ac6c5499d8ff250e2224c44916091fbe4248b708893112468c8b3688931fbc3ec803108911fbe3ca87ef28d22cc23f7c7d91c8d11262248e471669112658a8b3918961fbc4ce892d166e1dc41d2806b16461b5450a8999095242848af8fd702124da42d7836319ee25741f591fd1676302461d80c109ca3814864911f086a11223f7c3b10fe21fbc2dd87011e16329c59b499d95be2c5459c8c4b15922ac45f38381009612a468c8399166e1dc4a1c91e7196a08ec084899d0dc1391e7b18b389c47067c9d6468f90ae1dec122468d9ee21b3207fc68d0d1e39ba050c0750922028407f859e9c1b06347d74de3927e25723d4cc290f5136de614926e89831d4441a84630dea30a445584c09b4f0a7c14e813a98b7316c9104d9d9fae02526bccfc5037a06ec1bb41ed8c7e17947854159815a0e4c1f3883103da0a240ac4d7780ca24826b1c5b51072326a6a4c09521423f5a692c4990781348e0d785d29a3702542cd4d05813a0264a024cff86ba167a674c59f092247f2670cc85103a39fc18e8c5899b70ff409a881d0c5e4f6a66bc93710b12f662488bd899a70dbc0674ccf80e651541678ba6995707c404a4c978a3a14542634c8f911e131263bc70318d30e3c8c04c49a91e4ad2617c0fd275e01e2203c4070da130967188ae6984712442884c21853e0a844f74b6785ae008c11a4a6b8a1a1b2495a4005800a099e3b891ef104100166d9800519d2268a002cb67180206dc42b877b0d4e24f442c877114d64f0c00289df13c2265c63e8e371a861f743ce81fb04ce0912002c8051006063c15b84eb0b8e10d400284d496cf1a943b88ef118c60b9c5b382ae97ef318c3ce4bf18aca528a5f5c769247a4d1a5f1c09d072a09bc6244bd98ea61b4a5d2c77914412e561108190971b0b045bfc18f10dd2dee21d880296eb3c8c5ac4b718e821cfc1e04b6f97da04ea5b3d311135920a6438882896cb17642ea89430bde1312024c98100912a864288856953b2cd46948b14953715c456f4a999d6a2ca254bcf27168d2a5642483c095272d240568b4c952312045da86b905862962306ca150c1a2cca547c7f507812a363318ada92cb25944ff4a89a3d611320c2cad1159224945674037806e0612542c03716cd2a0601b8f208baf00dc92c4039807200dc2eb49ef807200dc4f74887806e221a53fc037238929f601b8039199d03a601c803701d104ee01b8039027529e601c803716fd169e01b80390b4d29d601b935091af00e401b88d688b300e422c41d1806e0742538c0371e6d29b601b803920bd29a601c803721c9084e01b80390425129e01c8037094d12be01c8037095d299601c80371ffd298601b80391b4d0fa601b83e8929700e401b894a94bb00dc01c944a94b300dc9b94a57806e42d2529c03728b9293e01b943a949700e46bc4a47806e3aca306c0370c19290e01c923e847b00dc01c823c948300dc01c9352947f00dc8a24a3b806e00e483442db80720b6a51cc037007244ea51bc03700722dd2518c0370072346a505c039006e3ce24f8c03920d927a601c8037192d26d601b80391a0925c601b91e492c700e48314945806e00e45b74161807200dc0b0494380723e8a499c037152d246e01b8039200923d601c80371415235601c80371471228601c88a0919f00dc4a148cd807200dc54d48c7806e2a4a460c039006e3c2243ec0391e6521e601c8fac90eb00dc7f2487380724022027c039006e013a438c03700723d62437c0372165152e01c80370a9521b601c8a7e8a9300e42a4486380723c6a42ac03910a9213601c884c90a300e442848498072212242cc039006e2d9242bc039006e21f23fac037007221e2353c039006e2162320c039006e21ca045c039006e022a2edc03710ad16ce01b887480cb00dc03244c5806e21c221ac03716f50f0601b886c875700dc5474333806e00e44374323959e2b340038ad085e31c04169c76129650a4601c833280bf017c6fd4275a0a609d213bcc87187609d402f880284eb2d34597942128b21af20e1c3792a1e0dd20a0d023259a37e2098cbbd149238f4a8740a5a28e4da2041c0ed06c502061788322809300e47e58e510bb500fe01b8c6121f6479201ec56b0bd2375a01dc45505a64d6a01cca4b0106299401e8a6904ea029452e8039007600fc024814114ae1f6c4e489cf138e274461d8c8d125e330c64084c5098e16bc238854d0faa15c4529861304ee16dc51b8081147e167c0688c83025e28ec1bf8c0d178a2962040c037007a29a40418a650072020401d89e9217a0e1476881c3026109de0a08a57086a09d2053c23107821b42024ca61148e292c0538a57107e020c5328275007200ec01f87db139e271c4e8892f1986320426384c50b5e16c42a084710ae218fc52986130b3e012434b80d1146e))))) (q (q (q (ReplayFast.packedGroup 6 0x309c9ce8961172220ac370841104760e6471e8a4906f62af4575804b01c20e0408494ba935f1bdc1a58489107a49d24a8c95113222d142448da316ad267e2448d0293231a4c61c4951802e1bdc7a38017145649d2469c65710551726101825c8a1f1724227446b88d61b2a223c75314cd024e03c91fd033e0d8a009c7ff0c7e4a34009895111a63c2c04987fb0dee38a44c8902f074a30dc71787f31b9616fc4cf8e870eca399c28785e519aa111c66a8b692211267e04986f7074a1fcc2df8c370ff6267c0df850b0f81267e2df8e2f0bca445c11887c100ea123466a84478196020c2238eba9323004c78580931ae63c2c3fd80c112a20aea469c8d312a3004c9468f0b01261fec09280c11e9220ec0a6cc4b0021004e946814d002616464968a5e80270534946863f1e16234c3fd83a500261fcc5ad946b296625442c88593277217944139273013644224a8c3a5268a0d9485586c90b3d004e37b87fb00251dbe4d789df055e406c70a8ec3057a2dfa0a6cf0b205e4a343b783af1d524a0439987fb0182267c6b9814d2505234e9348f0b145e4a0400392831e16404434f85650e864a340088991074a234c5e28307135a46d48a98ef1009e104449b8a4918aa096455189510ad234024c8d281000e4a0c78590110d3e15943a1928d0022447c1d288d3178a3bc418389ad082206dc8da9153149231543538259127a273455180d112a2340469f867892a3115c94091b5251a0e9478585c516b63f5c33c81bb2036112c26a83d7284d234e940928d074a15943ce8bc513592346469885891531ccc4d189df28e1225e06d80e3152901f618f86fd00fa1baa43bc3a3283120360d98a788fe312445c946e5a06a3292318c631190912667898b4086bf0c3c2d988e08613225c42b424d960a0e8c0b789c9138e330c604807f16722c140f48b23248a2c542408dbb1332179c42780d12836042408b85ad003218fc2ae8bd482df01fc3ed8b3880ff2c143728b3706be1834598844916662344591807f15be0e948ab8999166a3f2458a407f8dca23445918b370c1a2cc40b78ac908922ccc03f8b350df6126470588eb162a2ac45c48381049901fe18480c10fb21b9403f8b3b07ba0ca40b78ac908922ccc4688b230c1a2cc458a904d0702503c55846e58f2a183459887f1101a1b948228b04901b11243988b328fe30c240b794388dcb1e54184860d166205bca1c86e515624d9c58246e5861205bc3ca94390182447c4cc844916662c8c58a8309018205bc5648a1521ae29f459d86e501a24b3c582435f861203043068b3102de2b242248b33142a2c1441e87f1167620344f5904515622c8c58a835f166e1d0c86b911f14f90d7e2248b330c1a2cc4582880d208a2c8c58a8481133220f44f58ab1074a05bc5649157166a1a741af8bab125520363068b31160a05bc564844916662b7c10b880d166e21dc4758b8911522ac41c088d11646093458a48d18c1a00c459848a988922ccc8358e0b16461bec58a902d166921de3f88b3b06120304194816f159211245998217160a0f5c3068b3117720d4c1bf838101a24544558480d861203040b7879505751fc658283d7061203043068b3102de2b242248b330fb201fc1fe8adf042e355c4c888ef182a0dfc1c08c1b0b762ac231dc3931072455c6b189eb10191456969855d0abe358400c43098ff218345988449292e0c2456f8b05074a0fac8228363133203443724309960a112459987f9167605bc564860d16620c2459b89a9132223bc4c38bb709322cd46a1823b0732479a24cc16f159211245998217193a1bec58a8b231c162ac41c091f71bc10c262248b330ff22cec1db816f159228543b68d571ace261c5c48c87173627844d68ba310be385476182af22a613ac1f283090a2a0f0446884990546003c26a460d960a0ea45918da3166e11243ec807f14be2cea1d9c77510b10ea633487d91e162c541d48db300fd0ea62248b33090215ec3348a15167652145c08a7513aa2cd40928ade82df35cc3ec816f00fe1ffc1d48b2308922cd4306866907662c52306cb310fb205bca28807e87671dc4306416f875205bca4283b3166a2dcc58243b3875205bca428b3b08922ccc0038b3710721c1c6d88db916090ea62248b3307522ac4a048f291b822cd43838b3707662cc44178a8a87670ea45588dc10e0e2cdc794945087530ecc59a83a922de18ea1d9c3a9023a1124a2b8eec8753047443b8adf075201441d98da90dfe48648158d0b05ea502a1d9c7f128d20eca43bc11d08920cd443b8eed166921de3f8863b966e23e41d9c44916662cc42da8877107220bc59b8b3b000e387459a416f82de2c8c31d83b3166221de2da9302876722a437f8b3510ee0eca454c63b22cd21de8b7863b8fe22cdc31d8b3b105e2cc447c8d73166918ee0b78b230c762cd443b91a5166121de45489e313062cdc3348b151e16377a31dcb370892001c59943b391f22cda0b7c449166605bc598863b162a0ecc56f94571cd22cd44a88b36876711245998b15090205bc59883b31676285453a463b8c762cdc3f8c83b160918ee1d98b3b02de2cc42248b3310ee2c521d9c16f1662112459987d900fe2c542408dbb1e16319a0b7c16f156216ec1d9882f20a10ece0b78ab1226a2cdc2dd83b308922ccc59d800722e22cd20b7c63b15be) (ReplayFast.packedGroup 6 0x174c0d7852114f110165158a3c8763004c0698820869737d441142b195b60384556420f994e2d1a042c9c307a901c6070803880af2c1c02b83b100e202140cac83b1fd902160098f8a80e3004c58b8b3d010a01c47c540858af6005c59f89c1080901c6583883b00ae0ec47a240578af6526c0388b4100ae2cf43a18b170af60214570907f0d3e2e2469f89e101a229bc40240578af6015c03f8017160e021457083a50329015e0388057168101c6583808515c20e942bd8ab3162e28643ca892d008a3aa459e8b6b002e2cfc565807f13821a74025856b293a302c689894f12aa082c107874d125e3bd426480710182290c4a340858af62acc5838b17066a0d2c22f807f002e1fec060927b07ba12241588b3d010a2b2c3e885a488bf2c1c1a5856b091202121a5cb410af6015c1a5807f0ff6030415882ba810b01445598b17010a24ea202c0131701015e2f9856b162e015c4d88b3c80af17cc2b58a190026249486b8b3f194a31947e587691ed21274a4c805712ba216449f8d22869715ec00b947283d70f84438410182022b120d8c109092d04b63fc80c6818b24945a34029818e1fe406380c50fee00a401889988053031c06080c5025a06c43fb8bdf105e02b41cc834b006210145d686f700fe15943288e851f7a3ddc1948029141a3db45568ac516fa26ec9b1882b095a25744ca84131fd242144f74029893e00a40f58ab680531f6419483810052117a24fc1eb159d117e328882b0ca21044209841506ee04244ff8d4d12ba0f641ed83bb077a04ec24f44058062031c41781b10fee01fc056856517be2b8c55a8a931632287445f8b27065203840f58b47189a2b3402583812976043420283511e3e3d6c48d86ab042617c439a84cf227a13ea202c8e511da23bc6619301183e14a441585ab0d5a116402741b18fee01fc5ef882f015a411484390a3074a26642028b1903d61f941f381b1168d10161d29087105e02b45d687e90d0e079c62787ae825b04b48519087074a1abc5ef882f015a0f9c3f2870b03631fa4a888687295e1eba096c0310fee03040968add0652266434f80ad165620bc6688941158e26546269432825b1fdc03f8bdf015a15ac0968aa7157232c41949254825b1fdc03f86af015a15940968b1d15b60074194869f141a15ac45b89a50cad04b63fb807f0ad61abc0568565105e12042028c4d24f204b40d844058fee01fc056856517be1abc9f681b106521cc477e41b18ad61abc50081191f4209fc77e8d3f130e0cc406f845e818b1fdc58080c1105e01fc06281b1161210149ee8f4b03d63ea232bc7250e4e134426984cf053e0a8414e866111b2253c32b84350bea295232bc04f0cad198619883c3109a195e415865710b113ee2f8847d0a9a133c27d445f973623643928727065e134c267845e836302b42b2807f17be2aac5048b0d16021abc398869f03624f7458194431a7e261c06b80df1736217c5d184d3099e0a8422fc29d152906c641785b51935031603f8bdf155602b45868b0101822b64194856503620314398869f0dde2c0c31385b50b2e15c42388bc2818b02b42b280c115b20ca403f8aab14122c2433093dd1606038443983d907b621fc062837f0ca2246c35586ad1252330c489882b08be2334209813a9253253c4728f7a923719441949301240a20ac4a784a5293e21c243fce091611198641793fd0c4e16d440e86c30b2d06c60608ad917be2aac58080ad07ae39ec3308b0910e62c0c9fe870503622b0a439cb0901822b641948a09105e15ac43988e5198650dc35286ab0d5a2c2c721837f10fe19448b9889b909a013c415487390d63a9c561466195b22f7c55580ad161a2c0435787310d3e1984377c56b0ddd19865ef8b031c3216d42cd819d1d922712263c23b2a31120e24185f11b750e7e84789f084eb3f2c42c40c79136031c59784c700fe15ac4a8839f04ea19821cfc87315fe131c0e08b1084eb2c840638b2f073e25445a6889b15aa014ca1084c700fe15aca2c8aeb2682407413a9485130e263c2dd8cc3183e27fc9e98588913735cc4a89421098e01fc59080c7165e2d4c7448d7e90e7131c1db87fc8bbb2cbca428e40898f031c4a88b4d0ff603042ee8aeb065203249a08137098d177606380171ae6031c00b812516ae0e4c4a88b2f28b22c845a681370bba54444e680d10b1225545c4911c8bbb17749b38b108bbb031c00b812512a21772263cb4d2842449c13a41d190e62162063c951169a2d6c5a9869d15161e540638abd145a07445a288391ac645bc575934116422b54025898b17e611c423b847f1b3201fc613857112363744725892906560cb43c184c7109a3d020e8c951169a2d6c5a98a8b018e2af451686471642262c6488b111d520e6456a804b1236226c4948d7b18e610441bb81090b6225845c88cbb047607445248aea96d330c43fa929c96b72a2c37d8ebf16212a2e545803116212a2e9438a7d8fb2299e5f888208e0f121435e45538aa616e6032894c818f031c7948b531b821c1c68180c71e5250246e0870723aa4f02063cb11121616e44a8930914ce29f451e87fb00fe031c6524a7da52607ba533c031145f4a1c93b4a2b8ff6275603f89af8aca32924cfc5651045254658889af16a6267c4a88031165d25464d78f470e023df45908b53175a2b5441e898b12a2)) (q (ReplayFast.packedGroup 6 0x1b7636e85f70be6284421a46dd942a2c8c30284348d0f209c1ea434b869617cc3038a1516e10d2e508834b16451a161c38fe08d0707a41c883eb0832113c41f82c88c17272430589b515bd1986124877b098918ee70785c08c730c34045c08b11c1169662780f90b39141e26785f10ba111264e8898329fd07e61c6855f0aba09bc2334097a68e20d404b81f903d218e20fcc09703f216942f39347015a423441a87691e2a112418f83ad0f9611542a081cf1c2e1f6a224d347015a025c0fc87690b4a112431d85070746024c6a78e608c774d1c056908d012e07e43b485a50892179c317936f0fb62724604850707460d8c06885870ef253b2283c0110ff246e20fcc5a5268e1da41fe8c2907e24c3c283862b23724ba478a831f2189025e3bc93471c8a02b48468835012e4e4c0fc8c2900f220743978751252e49e4541908115c907e69a388350eae20741fe83f1261e46e48628f1503d207e47da4097a68e02b484688350ed20c7c1d6932307fa30a41f8930f1d7a46e404b870306522cd493c8f668c730e5c7c04631a5fa39c21a7cc090fa24adc2c2858708ba11f4356889683f34d1c3b481f91ce21a0c97e41f9a68e1834056908d106a2e943b4863109ca1d5c2af881d1ed61ebc97483d707e2025c987831f237226649c9832907061f844e48c8d10c230541a78fbb03f24adc35588968c634d1c056908d106a30a43d4872f0ea24a5c93c948d261e188454193928c430c7c95e460d83d2189c2db87a11c8a47ec2cd45bb88961eec22745a5a68e02b4846872f0ea218c494b877916524f142408cee889320d404b942f0c41102e41f8703063e4efc8c344058c0226e2179c9930781065e5858287066a2c0400984a905e60304008819712ba16c44128109073a337a179c287160e0bcc3fd860c87633f2c53c42f3850e2c1c32190c2850f2c2c14382f30b6a1ffc416904f057603043fd8b0d08924c4c4cb88a902910a1e58582f307621de414343b1982e10ea143c83922de2c045618c17161237bc4c38bb714a1009e01391af050e05221a5c5f916e10bce02b8b0282032ca43318b1281a7528488440c990a224e202bc10100ae15ec06483a5107a034c72180170c7201fa069c40513aa032420280d30af6040402b883d002e31349b3834a81931014586856902020e4c179857b0762104452483770212102c03f8017019209645848b01139a1d0c34f867c881727fc205895c876310141d842f3820215ec202805705e6534c2d2864885e704041c982f30ffe15ec20280570b761bdc70193f90d0a198431d807e8cc31bdc1c987fb222a38a42f2463b82020e4c31cc40b0ca2257441285dfa31227fa2ddc405161a15ec2d2c0170cc201fa205c101181230ec64442f3820215ec20282f300ae27ac20586f7002e01fc1c9806b2142457c7eb810926d226cc1eb91770a53277c4af89fe88173d2c08044058202015c41c840b080a015c080883913d639a48ab857b0c760e4c2e48bbd0262528225ac07726c9101604c809d00ae040441c89eb1cd215ec1c9907302365282158c19f0d3506160f0811702a5040602b87ff030a1014158883922de12d403f856b0a52040458c8ab5159a012c07083810f1a52540608959114a04bc08489691611040629484b500fe17cc2b582b100ae20e48b78405030a16944ef8dc912a604042dd8d33155916ee10b90168b4b01fc2f98b7a8a5312d403f85f30ad606145718adb090216144a989df16f512d61588057107245bc20281850af6005c3fd86fb1e8a03047a3837f08764d544ef8dc911d212d45718fd115b512d62bd8ec116110ac60c287ff096a0ac43fd8a3c85630614202807f0a522c741588b190e862f4a294c07f0be615ac25a8405030a16949f589b1156a177c45f85288b4b17cc2b58ae313622b9a25ac40500a206142bd87ff0192387c03f93b51356038421d8bd2880b06143ff857b00ae16ec71e88390c9210140648e1d00fe532c2f98925152d101602b8e3d107206143ff84048763034c4114185876201fc2d286f70e021b9402b85a50dee1c1438083b100fe4edc0608185282612d42dd91110cc112d64928ab6830b01fc2f9856b023a03840c28381096a0e6465a81090c72161a2d2c0571e8e420c1d8807f0b4a3a9c41c8b0d200619864928b0a8b4b0ec436e8ad9096b01fc2f9856b096a2aac32885299a66117c4a744b58af61ffc1db84b4876315ec02b80170ff61bdc06083b119464c7c84180331e5e11c45618ad90652396455543b18af6400c00b43a992263e5a148cd77090d0236505829080af0ec402b857b0bfa0ea475f84891d521bec00b807f0ad6190c046801108be27645bd408d80ae15ec1d883a91d7e1bec00b807f0c863aa441d848907321ffc2fe808d0ce6073c92285290b92315c524452980ae15ec1d88ebf0df6005c03f864307321ffc6c5836507ae03448bb94b913bd13ee61d8b7a893f4c3c41043a98762015c2bd849f0752005c3fd81250182004480180c8893f015c2fe856b0c86127c1db84fb1226209441085d10ba60f1438f88d889f7015c2fe894f13b2201c99783d709f5127e02b86430ad617f422f894f13b2201c1eb849f15b213ee1c98b8e893f015c2fe89d91006201c162897d129e190c2b58a091df63b6458091bf0ce606ac540445f922620944108fcb0ba2) (ReplayFast.packedGroup 6 0x396c8e781f7017240543a088728377161c068918a8307396c8e781f682670e3401b807f16723c0c0c1813315621ed46a78c4907ae1982099c18316622b2458a8133041606ec8fe918b01a20d2a0ddc07f167200dc0c18b3115922c54025813304162f2c33687df139e314c78082df023a2854272835f0376198669a85e709220daa0ddc307066a0f5c15e81bb147e10d42898ed310b10d7e272807705be082c03f8b39006e1f7c4e48c87142a2ccc11a81f106be3b8c5d982bd0cc10d7e15f874306bd19b63ef89d11902061c50b4133809601fc59c80370fbe274464089cf125e272461d838d142a0d844418365256a0f5c57980d109ca201440381330e5e19bc3368fe308e2209441090e1047a1b4459941bb871a09bc22594b7037644220c1c38d1592060c7c1918b06c22ac4068820b162a0d2e03f8b39071a1f9a186c5db1165060e1c68ac907ae47f41a58ab10306034427286690af600dc03f8b39162a35bc02589d1190204cc097810f1a6a062430488a303ad060e55884e50cd215ec1c6803700fe2ce450a836504162c546b7804b1392273c4e88c3b18a6320478088051a6a0afc706886e806f01fc59c837f10aa060c01b8b23160a0c34564838715620d2e0f485b700a63802186c855030600dc5918b050cd20dfc03f8b39142a1f6c4e48c3b27b613941868803100a0f5c5bf82c106c20f7c1178af3166651dc5018b34861b0c343998b36861b21540c1803716462c141bf807f167209345588387132e2b22142d3db0c4a07e4126883f1f6a1a440f18285085a0b8c125811b06f50b8e6288d1a850b4f6c18f844d04de3364297424d83d216dc3d08e0123fa4b6c029403790aa0dfc03f8b39160a00dc599824d070e2b241178361017a0f5c59b914f0fb50936558857b13322c54582818310aa00dc59982e315e628540b789c9138e302461d8cc31cb646fc70291cf03ee2cdc0fc824d0fea0f041ef880706962012126c07f296a3f2c59a863f0dea4ca4223828483ef447c3fa8a56806f2c141718af30306215403f8b3903ee0e1c1268b3703f22b2418f8183107e0b8c5798855066a0dfc03f8b39142a1f6c4e489c7190e302461d82f90f9a1f2c58a86fd0e5e29ec01b8b3485f31da417c424d866a01fc59c8a150e8639243ed86050c0e27244e38c87187643249548f3f14b222a20fbcb050af6060c42a807f16722ac418687db1392321c61d824d166e1d0c40281f71151093641f824c861b0b8c579857b10aa0cd403f8b3904be0e244cc8b1511e612048e193710fb61b744e4874f07be276a171c18310aa0dfc03f8b3905c60c345998b1523021c0c37c8b37113f351459a430d90aa060c17183b7066a0dfc03f8b39142a2c141f5841914062cd41868b37107e33c2186c69d0fb62724643890518761d0c7248c75100a181c1608a3e85c701fc59c8ac9070e2ac43418b0483070c345998855030601fc59c8ac9070e1ed4591837f0ffe521459887db1392321c60482e30b030f5c2c047b580fe2ce45998b0515622cc450a92931a9e2bcc8fe84e51e161f6c4e489d118fa30ec4c18e510cd63b4c7e5854a861b01fc59c818315922c141c38ab11662215418683d723fa1604591816f01f612444e48c3b144d16062fe8d1c861b215403f8b3903062b241c38ab116620dfc3ff836313ce034459187b517ba05ba0c1c855061a2ccc117807f1672060c3ff9485187e227a186c07f03062c8c59c87db139230ec6048c870ffe521442a837f100e0f5c171ce650b0a16340688d310b01060e58a885504be01fc5988b39142a26c459b87db1392273c61d8e3703062c1457993db21b2432427285b311c20b8c5998c690df239dc59a42e38aa21d0c8a98d8705c60c324d8c37f10aa01fc59c899798ee2ccc3ed8961978a27224a8ce9f275121de34e92af0b4d060e42a837f00fe2ce45828ea3110610647488b330416060c59a485580fe2ce456f8383159221dc56f807f160a2ce442a8b3100fe2ce458a87db139200247858c73188e3a2c7e5880c90ef01fc59c838515620e0c5648b0506fe21dc0048af308323a447078b35166e2c54254893b8fb6273c5c890d70ee2329c4118c950dc2196c35482eb0d1d24a635d891b8686201245fc63f104220942088e0f166e1dc48248b34917b2bcc0048877939205ba42acb3514062bcc359c00919d50d2618f94e68317062c51f41f784160f5c1a488771645039642a88b2817301fc59c8ee3058628542ed8891086a25243ef89cf125e272460486690ad222f445f86b30b123d940fb80b914b2039400a8b14917b0b0c2d988bd043e07dc35691d6917f01fc59c8a151dc60b0c35b85b3117a087c0fb86ad1ec922de03f87df16710d2603f8b390fb6272458a874300fe2ce46438c3b255230241058a15237e201424090431a5e0f5c160937101a20d2435186a115be296447a836901ae2c141d18ab091533fec58a487f938e330c4e78e370a4e46d473e8e2681cb16249b880e490e71f7c4e38bef1fbe2a3a417c7bb07a91f963c48fb28f774fc4155437186e22a7a3c6c3a123011cd64e88983089211e453c470598fa112402445458a8a164c3684247863e11341239187037a1e22377c69d19760ab434746e59302277c72886711006201c43184f312e10a462488bc0801b1a94814945316a1000600680010521))) (q (q (ReplayFast.packedGroup 6 0x2bcc0b380851fb516068e789e910b2208441182e70625146603f8b39044a2cec0e08105166e20fc17a84eb0ec2079c22887b90f7a1cbc2058037017237ec2f386970c7e386c59a875500661bac9fa90cb1dad13ae1128b3b0cd22ccc0dd8b14898f03341be42f5844a2cec0828b3701722b7c17a855f23d622f217ac3d705ea1cbc1128b3b006e01fc7718b3885eb0f5c0828b37044a2cec01b883f00fe2ce405c8adf0cd228543e287cb063e110c56487dd1a6a05d44e489cf138e179c5798c3b191a2e44661869723d6201431f84e505ea2ccc10b89931ea6357c68b91a70b0621ba17ac07f1672209450a86f5162a2cd454e8e8b207a324425487d10aea06cc1d586de844b041459b883f03820f642638b330ea23dac83b86f5162a089461488170abe1f2c21e8443062e1a6c59a863f149a16dc4cc8f74844b1d4441f82f50449131e0e08105166e0f6441f84c709d60bd434087bd08a113ae2638105166e20fc0e0807f167202e456f8631103a1cbc64281e70d3e113c228837f063e422c56444c7820a2cdc41f807f167202e456f83d707e230a4579855f0eae1f2c18f8ccd15910f6641f83d9185218ac2af87570d2e110c3e543d9907e088c17a8c850f7a3ada17ac55f107e3dac3d487c319c9088e41f8631103a4d74642410588722cec3fc810508722cec41b822301722b7c03f8b3907060e145648ab106e60bd2082caf30f2a02e456f82bb072a02e456f8af3065210e459d8795038201fc59c8a15020a139431585a1098e2ccc218854310420f641ed851910e23bc2263c1c100fe2ce491e8d07166a08ec3ee84b397fa350a218c07f16722ccc34f87311e2642b46d7847114822e4c591441b80fe2ce401b8a151042208c2188bf7083510e603f8b39006e1e5405c8adf142a1ccc1e485a11392273c61d89a11c6e42f47618e151de236cc1f2831305ce106c218c4f10f35106e21a88a11c4d0c4e39387290d5613ac28f8d2509a9088e3ca854104462cec1e489cf1c6e0c4a1e4c037116d0c4e2d08e7484471e5405c899d04462ac40e08395020a35441894105906e30a4968844d03ce0412189c07f167202e456f8385106e15043ca81c10ab200640f184530fc616841838bf8844720dc3ca81c100fe2ce405c8adf072e07a4a86844f25a20fc42ac8af3162a0aec18980190736094c44f41c180fe2ce405c8adf03820dfc42a8383070a2cec5648ab1106e09bc0f48223166e0dcc17a85410ab230a43d484550e5e0c1c81d4373906e189c3168e710c560ffca5342f583d222fc34b4223906e0c7c2ae92d3096618820e0c0b915be01fc59c82f51676088c0e08b370aba0be457982c3801230aa0e0c2f50381088e17a8223166e070645b8b3b0172285430581c0844701fc59c82f51676088c05c92d30e5e0b0a17ac22308220bd46c68b3725a618c4642837326b90bd620882f504dd0d7e315850910390be620d880e85eb15742c042238446150417a807f167202e456f82f9063e15743e187bd159200647b5841d167605d457942f9860e01fc59c8b370fba273c71b85a10f450b0e3ee89c918761064a334223844610442c042258c62395a111c223063e2b2421b8431087201fc59c80b915be1a6434b929116763d544e480090383106457941bb8d3e01fc59c80370fba27246438b331afa30ec50a843b16f635741af90528173070459b883f044a00dc03f8b3903f21f744e48c3b01720c7c17c87cd07921bf433691a1166902e603f8b39044a00dc3ee89c71986273c4978c53038219a4564813301722c8c55881bb166a26645118e5b162a012c254894b0f0a384441141bb844a01fc59c80370fba273c49789c91812321c0e08669098e2ccc58a8133164602e45588ac900fe2ce450a8481037629ec2c49371002a035c4a3894913e210d469782c3234d131e11280b915622b2403f8b39071a070459b86f5222e082c58a84c7242119b618f83a108990be61d082f887930f5c8fe88050abe1cbc969435f9a5e2e320e0c35f03822bca1afc795044a0d7c59a83c90b03168441143c980fe2ce401b8a150822105490c81330fba2c8c4e48c3b21ae07da1afc22500fe2ce401b8669142a1f746008771139231f44108c3b036e0704579865903ee1dbc58a422596760f9c59d835f166620dc1fe807f1672082c2c0881d079239c4167822b044a0d6459b948d071a07e4a5092fd0f9e0de4373915e8b030d7c1058b3300fe2ce4a4882d706be52342c08661a95e47241c681c2824f049c3ee458187fa4b6c115879e86bf20dc1fe83e7046208bc738834b0f5e079c3a8838d1cdd0d2e03c8e7110b907ce03f8b39006e1f7c63e87ff142a2cc4a4286e4837700dc03f8b3903e61044025807f167200dc3ef89d11902273c62989c911f630ec0dd917d104907ce1c68375186608ec08492111906082c068857f20f60da20ddc04b00fe2ce42b7856d0faa00dc50a8411083231ec4118af303ee0bb47af885705b6214478081f30d0902e6099899900fe2ce401b813316461f7c4e48c09017206ec05c807f167200dc0998b230fbe271c66189c918760e343ff8a150bce52140f4868315e6396c8e781f7166e20fc0fc93290446113a05cc07f167200dc0998b230fbe27246048b15237e2b244e38cc3139e314c61d8335142a0f5c1f58581100a2bcc4038b310c0e) (ReplayFast.packedGroup 6 0x15c77284eb15ba15247c344eb876e1fec01287f9018e266402b8ee50a3213ac2aa85599c622caa2aac7fb004a1fe4063847300ae2b1c1db88391c7a2c4c557804b0702155466e8ca518ca1e043bf81a914f115563fd8025021225a473544eb80ae13aa2a4c8391c7a2c4c8ab8393083a2ca49b7810908c9146606380571dca2664012948509d73e1c02b845f160627642448b7a88e713ac28c87fb08e514663fd802518de4f32275c0c700ae13364ad8b0288e71ffc0148f0b015a052221cc0c115f910c626984cf152910761bc890722bd0ffe21a8b828173231c19680b8848b09140fd800f1a950bd68ee8eb884eb0e4477f9403299900960128b0482671f4435a884e810f3cfc23d8a4280ff508c2424037865a2142012c025006e3c2c7e54037804a2cc403f83ff16762ce401b82f5166a1f7c4e48c3b02662b7c76c8a15080a1024032894d0b662384262877b04ea10d40048af313a2260c4e38cc3139e314c187841d010e19340d588250cee06cc501855515923b746e9441d8836192c42c4275804a3c2c1ff8b3b00fe009459c80370fbe2cc44e8898304ea06ac5f28b1484eb01fc01283ff16762ce401b87df1f9604cc56f89c9187642f45988ed913a2260c50a82750a9210d4300867084eb009459890f104e9106e4e48c3b06662082205c41120910ffe2058f8505ea2cd409980250ff248ac1ff440b804a3c2a1ffc01115e50bd617a8b3b0ff22bcc0998b1500fe2ce40128b310fb6273c5c889c913421a940088bf50ef2350c6018cc7296a3b4c12f804f0d1e07ec25189371a950bd60998adf05ea22f21e4c2eb14f10bd603f8b39004a2c545988c47076e0bd47858d951d160bbc40641f39f961cd20b7c0b5109904ce03f8b3902662ccc3ed89c9190e30ec0b78b3b1aba414c1eb84cc82df01fc59c8133166600943ed89d113061a7c59883fd07ce082ca498dab106a1cbc40e8f0b0bce31cc3398411039e31aa099c025066a2cc4323816f167636540f985a118ee04ca0b7c0251662191c0b789c71986368c6ea8821166e2cd43b486f509821bac4cc8e3a86e71d041608ee2867b1d041ef8ee28607179c5bd42f7871a0dd217ac0251e0d0b863ef89c9191a30ec4c98217078251b44f89248839708bc60686f90d9a14348fc4127824e273a0e0d119092233fc368412797221dc486b84a9192a1b84354868e822b1fd48c88a38820b16dc1c88cf8810b13cc27b86e8804b2c140428cf5004902e62ba894081170e5c72f4025820a2cdc0128439167500960458105166e01fc59c80b915be20dc01281e915620e1408a881d0f520f5c1f88af3065211cc59187f10861045603f8b3901722b7c01281e915620e142f3862716462f9c4cc8dd6804b041405c899d106e02143b480251ce20ffc18c8d3b08a100960128837020a2cdc03f8b39010a1da434b85410fbe273c71b83950f46208c1838df6804b20dc0458105010a02e456f807f16720e0c1c28ac91562491c1b987a90d2e1564012826f0f22094c1cd408b80fe2ce43ed872f022a2cec0828b37010a1da405c8adf1392273c0938c871c6e079c6278b331aae36cc778878b0f3a46d40db82e1011610a2093c72f022a2cec41b8105166e02143b489cf1c6e049c34b85410f35049e41b8105166e39c46c69462822b041459b80850ed202e456f803700fe2ce46fd87dd1392273c61d8e37217a20141f2841a820b021403f8b3901722b7c3348a15107e041439787ab024e2cec01b81150bce070434b935d03c61d843c487dd166649e47718dab166a27248b48d67282e2dfc19e857d1ec9070631f8cf30109049e3d587ad107e1d5c6428c290c5a079c22886970606072c29e8018822b00dc082872f00fe37ec59c4105962a02e456f807f16720414599811516760bd459a869d05ee070456482170792189c0938b22879302e456f810516660704564821700fe045459d82f7167220fc40e83d707e23f4c57941c1820a2ccc17a8b350d3a01fc59c80850ed202e456f81c11c1e2ac49138d2c8383041408a8b3b05ee2ccc41f808501722b7c137853d0382207421681ba85ef20fc05c8adf00fe2ce41c1838515922ac470781e906e609bca7081ba85eb021405c8adf00fe2ce43c482f507060e145648ab10842383a17ac105022a2cec03f8b39166620fc05c8adf038220743d483d707e2157c57991ff1faa2b220e0c07f167228542f386271ce22c8c15984810fc227246438c091f72359451841bb907e3b843d44115966619a40dd4105907e01fc59c80b915be045459d81c1166a04146968ab103d21f841bf83831f022b243d48225863e214a0e0c0b915be1fe45798329107e021403f8b3905ee415c26087891592082c1c187e1139232341a88ef717cd045641f80850ed201fc59c80b915be19a450a803703822cd437a890d034a078c41087dd0c7e27244e88c3b001232042048af3083a045434b87cf0bce0c7c18e8dfb100e2b24811873f07ae0f945918435089e22c40eb9121072e2ac20e0c03700fe2ce43ee8105810a1da46c14085844a2cec1e48519010a2cd40e08105166e0bd4275840b1592089459d80b915be27244e780090cdf2e44305ca1f0d4a4abc6638e1b036e29e2042c1c1020a2cdc17a84eb08162b241128b3b107e02e456f807f16721bd448687c50f8e157c18e807902ea)) (q (ReplayFast.packedGroup 6 0xc40a683fd1a7a20c403483a501e905360638057028700a459285651b2904c603486490262031c02b8029259504c60928031074a20c469e83fd299e03d60a187e880d300a4092803100d2015c06385bf1a7901a609f8029024a00c41d28335004e03045088b25155e01a4056883b125a39a402280c715322c9c56380171652270401294bf19221b946e48d7d1ee603d44f18983104a26f443840f5804e030411e882480d300a4018812500d2031c0ac94a480d300a409f8d0116562abc5928a110062009c0608069004a239c5b6898112fe1d0c3a587491caa30ec59390d9098a372c48f922f158d01a600b8029024a00c41d280130b7e20948748e031be900a60348031024a4d9c41e83a50052011472189d70822267a014c0f5006201a40148057024a4d9c85183a5002e2ca420e802529421c044f940f5806204949b3883d074a241c09840698052015c3ff81250062428c37f8bad1d524cfa018c027029a00a4034805701ea049441e8031189a38e20a6c031024a009c060839901ea01a406380571656004c6d940f5824a00c437d8f4700d202b4063805715ba00c40928271024a009c0f780c080d301a4018900101e9048e28784528227316440e40f5804e065c65e4069824a01a40188027018235cc68a406980623d8c0924031824a009c0608031002e03d47548069182e0042034c0f5024a20ec03481130fd901a6092803101ea005c75480270182044c03486130021044e0928031002e03d47548027018216d400840698062005c09280f51076048c3fb859b0b2e01a470987671d9103d60188113002e04944c880f51871044e01887f7022502de6438c8d12621e2c2738d4704222a52018c0b7006202b48f08024816f04940188669004e030406389b70062009405b88f9027e009c0608ae70012065205bc025006217b409f802701822b945a7800912fe4352018c025027e02dc0188ae5153619443528264816f009409f9199167d00c605b8125029a00c4594414d804a009c060802900122574331813e816f009409f80270182015c2b580c7005202b405b8b4115c22cfc25493b0816f00940928057018e20c401480270182190c05b814d041d02de321813f0bd2015c06380ad0ad6009c0608e41181225fc6ef8b4f282602dc573420f80ae083c549413f827e2c4c02b80c7005202b43fb8b1d004a52aca3c802701820e4c09f8b1300ae00a4063812507334f640084393824a04fc5898057018e02b40148831074a529464983fd07262c6c37f87e90b7e050e0a18362872704fc5898057018e00a40568b1d0fee0094a558ca684c3192c53441ef875e0a6a0cbc031024904fe092813f00622c5a09fc1250732191c334813f17d21b640ac92e5004e030456d8329024a1fdc0128571015a2c7441893d91c862b146688b18827f04fc092839904e24f5209fc0c7024a04fc52f94ca827f04942448b1d11f22c6a092c39303de049400b81971e163fda092c12504c20f3c70e90031c3e04fc1ce4261872607bc2df8e1d04c10e761ce8d80893f12a42b88dd087270f3c24f81970725127e7948051073a065c37f884684ab282c22f4197804e030409281ef002209540568125018e065c56c43cf83de09860928260803b007458e410f8ae205c4471810f13460f3a092c49f018e07bc09280132185127e056812507270e4c3238ff688e703dc9d6445f96ca17ac2ea43cf8e4e369c3924125824a15946ca839383de2c1a178c0131f9a031a165c7f700490a1e0ae83ce84c3009c65e41ef8052015c58181ef1ac607bc0148c9d050e2b620f7c0290ffe16d40f78261142643a4416426183de098480082ca84c351ec0f7cb0d03de098401241ef83de16d401380c10d260aec6658ad884c307bc2da86af004e030491189251f52332a0f7c029004e03041788b0d16022b0c130922303de2aac025845f07263194a888411139a3154068810912c9117e0148b090e862c0450480570cd200946cc84710aca298c6e4876e85e32c342da837f0fe61c2c0298027018200a45048b090e86488c0f79511139a02546bc899f0822315408492311fae0724178802513fe435c4ae8c3b273e201486485f703d50bc630993071b310b2e01487ff050e26aa089c113018d081610282ca85472344151419592ba25ea058cb3f0bd202c20b8c5711bb616b2096c4ff0b3d009e3fd80270259044e0098148804f0bc41cc8027032a2752013c2f108e6297c0b880270ffe044c53e42f185e2117a1facc3b1d5d0bc60138171298a009c0b882f102e62cfa178c0250c8605c41788c77093d0bc62398701121605c427583931c5e457c6a4836307ea0bc2275c171004a190c24fc197093d05c601387ff004a11cc27586f7280214644ea812500660964797848f02e21cbc3aa876101e605ac5838cd3019e17b40848371105e0f5c29488088a330e6413889ae89d7117c1cc827113a9117e01280270876076c4ec83b7251a2c1c2f6857108bd076e7578b06804f009423987d9004e32745f88ca4804f009c23985b517762752013c47300620a1c013802515c6358c0628b48804f11cc2da87ff004a1abc28c80270d5e11cc012851924f200c414384eb1ac62b949878adb1536076a275c4730062146414386af0b6a1ffc2754519993a26ba275c9ab0e16332a239c3b70ff611cc3fc8519018e) (q (ReplayFast.packedGroup 6 0xcd441a881d1cfe0c742f382cb073a1a7c11b813b11fe269439684d1105108de1dd882a827710e409d84d1172e269c48c85d5077a20aa09dc265098a0f0421c86af10e20f4c0af815d0fea0b7411b81f1128610c45cb89230ba1041e41a872f103a39fc18e862f0bce1fe421c82cb073a1cf439d869f04e2099409d810705e2085c143834d11d623944d28bc912260954268871d06a50a1e1bf82fe820f041c415413b8efe1c5c3da93ff06a501f60a187f908720b2c1ce88350e7a1cec138826507ae205c1fe813f065204ec3b4877f0e2e0d4c4808919050e01f4178435387a20f2c0ad8870850f085c3bf83290e7a1cec34f87b50bde0f04438828706a623f209dc32902861cf439d869f04ca20ac209841524560bc410b8353027623f44b5845e86a7372447486bd18fe0d4a09dc32902b60f1c2ed813b11221cb44d188e9182a0d4c1c0913885171abc24487910286015c3fc843905960e7439e869f04e2099439780f500260a2c1eb83fd027e0ca44158411082610542b0851b11c624644d18bed02761cb41e385d88ac31cf439d869f04ca15dc2bc81950ac226545fa91d904760eac68382f08ac324fc4d085610b9e172c12a4561927e23ec22fc3d10e3a0a8422f428b802620d440e8e7f0c5e0a2c04d92a10ac21492145c835103a39fc18e839d0d5e0a2c77486d902260e5405f46d9872e0bfe986844c851720d440e8e7f0c5e1abc00c831d106a40c42b080bf0f960bfc8ae82fd05161b623f6cdd501e91f9607a801314a206523eccdff04e11ee63fc843884ab1cb42e882a10aee09523dac77f0f021c542ea815d02b62a3a143c717050e27a23d5c93f0f56134c2e847ab927e25047cb832f14151e7e34f85710fb627244e38f65127e330c79f833117da40f421882548f23083c39880c28037006c595470d8e1a2af23c2c733041d1e0e1ca831f1aa23cb422945bd866a0e142f28009157913ce0a185710ca209c42f480ab131212745eb800c885303643f243a5865248a2156c2592a3106d63ce84f30f45045658084fd15b20e1421483a50b7a2c2c73687950cd21f6c4e789c7125e2e4466181b50fa24abc15681150ccf196c46241b59a522ec48b981b51f4a0452214c5bd16162c042548ad9074a16f45858b0112762c32188c4290621000e1958002848f1bf412345178c8e145a164c41905910dc62b5949486db0db41b840058e6600120ecc39103b117162e286668edf17143fe46358b8a18d20bcc5c502f11d9e2e294f08043171401046338b8a18ca271c5c509c505de2e28176804b4bb4012416d82da009226ec4dd0049186e30d80248c3f187c012416982d2009230ec61d0049136e26d80248cbf197c012465d8cba009230cc6190049185e30b80248c2b185401246138c26009226cc4d900491d563fd80248e6b0ca452e4003800629c2394c7ff1a3d091e1d082468d1b008c34642c9872e0b22388d4d7028508f66ee823c8bbb17142ee41eb87be07aa142c3a10509016e02d8c208e1f01d4892470da9de065a385d4e5032d1c2641a94e08e031ce479e46ffa89e10e237dd26b032d1bdea0a81968dcf1c0c45c45078ad6141a36ec38719f51b6603b8db68d5300ac44b469380b627ba109c02d04251a0641b8f808ce700bc5324671805a2962324c7db032d022e137808a849b0e8c126463b871a4422311c6f9173117ae86f82648bcb4cec21c45c3979e0bc22dec37f1e2216f4a6388228b7f1e2450345bd8ed2281c7f944fd960e13f47ee454b8fb637944e589c913a2180c3008c3b130642f47e581ab0a9513f678885bf09fa2c2c50385bd0f1113f69468b010fb6271c66189cf172243ac3c1928d0b7e2c043ed89c71986273c5c8838509523a2c69487d10aea0ab427e8a4e8b83179401245bf95b616fc570837f205e17045728f1106fe531c41245c19d16042452d45bfa05e3c4411d825316162b6c25487db139e271c5c893848b7b3c441bf85bd246a2c2a2dec385251a069458083098fb612a44e38cc3216241f43c18785061116d61ba838d072a0042009c01321191686009863a801b004c0064591802649c22b2c01316e915560098a848a93004c81445198026327a287c013269913fe00991e289d7004ca3244cf80265112244c01328190dae009836a879f004c99443b5802633b21d7c01325a90e9600990ee8403004c100439d8026188a1ccc0130b790e4e00983b485e3004c569427180262d0a132c0131451083e0098b5483df004c42041db802621120cbc01316b106560098b1e82b3004c2e1414d802617020a1c013165904fe0098ae88263004c55d412580261c3a07ac01316a1031e00987088187004c5a540c180261c4205fc0130e1902c67e58a4e815b3c5c2b880bf20ea245448c85d2811b10ec0ed4069a4f21f7498889c880af004c58740458b0a161c06f8a64802f030c26984cf0119004e00b801314f900c61fe80298eba3e32009c1250062004c82282f0804f31cc5654017824a004c01880ad0b22031a009c12500620e9401380c1005201a40568045018e005c02b8013004a52144cc8a11164a4ddc4ae895f187624fc4c08bed10c501a6014812500620e9409f8131029a1fdca5283fd004a26640a18f0b00d21bfc07a83bf0d3a02c207ac12500620534a5280690dfe00a43fb8f0b028604c41074069824a) (ReplayFast.packedGroup 6 0x7c36686d10b26117a006c55d26ba18fc8c1853d0a7203d400682079c9606520e2c0cb027e04c418f82f107020c5c18e8419107e01e42af81950096131c04883d50ece0714a7c4091826208141038e810da20df40a18471021203842b58090898f08cc1558fdb0da20f5412e848d098d032e20c883f071a0fac6218883089e11341b182310452078c18b82ab07aa1d5401080ca8c67157432e869687971aac1e545ef8262050c6aa81948b9f1e1403e883f08760994397876900261bd448687c70f8a069418e855f13d201e40bd8b708b97104470745619a6604fa296c1690b81127e3b480130dea3daa1e5c6ad0d51057647e83cd079605740ad8717053e0f0441586550fe9117e41f831d0f86408c74081e70d350ea62c8849f0329029e381831f13ba1b2a03ec0a70752050c2b0807d041e164413885690a5a25f422f407d80fa029c1d481430666030c39786f50d9611c42b085910ad236ec296894e8ac309c42fe85e90596065a296c71311b102b6056820e8a3b104c28dc6a70aaa24f466043a980fa030c138872f00ae0ea40cb87850a361fb437a84790a3a0c7c7418b5c8a3b3f6c21c851d0452004228ec6f508f2118c21c8011012a47f48c5451b8752065c3c2805700fa030c3978333048b118c37a847923d63f6c37a84191a0a1a3410283d5020605ac3c4940500f2514c2968cce84871a946a192af04860912151c2e7054511e624786ca88bf377c0ca43a980fa030c02b83a901ea1304211cbf10fb20b2a1d4c2cb1d5609c217fc6430ea909d60258194835b0a4413a40b186521ee2056c5911b65029e02b807d0186029c17f80ad087206b40cb814304e217f4194813f072e0cc408e87d50fa62e1c4ae897f1da611e43ea8591016216b20d6c439065204fc1cb832f0662050c08e827104ca0ff496783e701a208a40418457109a22542c882cb0faa17a46c8894f1986244c7f485d3035a0442056c7550ff209c417f81430bd2029c2c8811d0faa1f4c1328197007225744bf80ad1fd23f2c23c91cf149d0bfe05387d500fa030c138826505fe117c2119293027e0cac19685910ff2065c3a085ed0751117e17f807d0186029c3aa842388720ca41cb813f1f0603ec67442ff814e0bfc30e861b0eaa10e48a18329027d0bfe053807d0186108c21c8329072e04fc7c1875d23fa065c17f87848847179c05387d504ca4a4c09f832b065a16443fc81970e820ea61d4819516e210c442485d11bc640f21a9c6430dc90cce07a85911c350bfe23180f50c3606fe8cc8194814f0bfc0cb874102621f5413882650666179c053813f06520cac19684390eaa190c1d484310ba224fc4bf91ad08f20ec441240a786660bfc0cb878500fa030c138872f071a232c17881bf014e3c0ca5980930dea186c75580f4837f179c0cb81310faa1f4c13882650c66050c0df8755012610e42238b8706620cbc0ca86f512fe265407a8013235a1b6c50f84a686670bfc0cb878502621f5403e80c304e20994199813f06a60f5c1f583f923fa0fec21c8331065e06541e381430bfa201c4ef89530b0e161406f84750fdd0f1e2488cff1d010cce0cb874102621f54138826506520cac19684390eaa17b432183a90862174449f891912fe278c41091ad06650ea60cb87d510b62764410891320a90d4e17f81970f0a01f4061838d23160d8411483c706a6108c9b483a918861dba211c38d196a1dba1a9c72f11960e34132875508720cc4197845f18920d4c9b480950c7610742ad87870dea1f121e3c07d01860e341b0822923160bfc0cb878504ca1cbc1e3876f08720cc4197842308bf05ec0788b7108ae2122211c38d06c2462c19a827104ca312421181430bfa41044a985910dc9108e11480952966136c3df8298878f462c1c68cb518864da41d4cc4906a712341b5914685ff01f4061872f0ff210e4194813f07fa0e7416e881d106a299a16ec3e7046208bc11492cf071a0ff4408875d1c46024c08991470a164da4365841d06f21bd4901428b8752253a03ec6af091201f43dc42878efe311212dc859126e1a7c5cb8d4b08c2300a11bc2510846096c1c98374827727a44114107906a2e1203ec5910e5e1cec39e86af09121e4403e81070d3e04ec09f8569122a245c7f48109104a1044619805682771cf439d869f04e2099409d82370efe1e042b488e30a3623f460f891726723fa421a887110b206b41e94255930e2ed40ca423782761cf439d869f04e209942b4943f11c6146c41589a3183e2e5c99c851d10e104ee39e869f04e2099438b813b0595067e1c08130827715ac2f488e3105625ac209841516de1742083c6af0af60ca409f81070026015c41a83fd23160e341f3881d073a0b2c0cf863500ee20ac20882f722ba4722083c6af0d3e015c194813f0faa15ec1388265106a0ff48c5838d07ce2074123839d0596179c0cf87ab0c6a257403b91c9232e0de203ec6af0f221224397814300ae20d43fc8439051601f440e8e7f063a041c194813a820f1abc3c880570286122441a872f051601f440e8e7f063a041c09dc13f1a9e0e3408941078d5e1e442448057106a1cbc145807d103a179c0a187f908720b2c1ce873d0e76099408383db078204ec3bf87170f6a27a4438896f02ba240c1e9413b906a207473f831d0c5e04ec37e9030827709943fc843907b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26403e883f0bce045c30b8e710c5618b42b5831d040e073c0f486890262088c0bb844d06fe0e541c682f1027e03842f7417783c61e2407a86a503d204c42bd8419083e10cc21c8177027e4b3c1f3822b18924bc42e494a106f105de2b580e102ed081e03e81171ce20c7430b856b0bce068441f84511aea115420c826f027e0e5c21c8207026203d407086a502ef4c04a644157907e1f3c774868902ed045e2f381a100fa20fc3978489032e045c10386f5121a09bc0f18451089e0c741bf8397071a0a9c098813f01c219446998a871992253c21c849d1226370c7cb8157105d045e0cb8489034201f4397811703290736178838101c20654025819700120f7444e81cc822f03d435285e7054a045c15487690f6232544ca8c09059a106421c91990012185430c8c49027d0b3641f88a7089a04c41c68560855320fc2929199054f185430c8078854b20fc2af855d0d1209bc228831d054a01e208bc0f50d4a20fc3e787c5062e1da43c98117054b466430c427580a23b9c03c425d80a20c548ca41cda24204bc0d382f1065221ac47589a5172203d43528195039a15ac2b7856d23da287c009851a839b03841c083a4834315ec04c807d034215741e7872f00fa068404d81cd040e03d4009825c822f20fc774831d022e01e212ec569032a32546bf89950c2a47ac8fe843910c204fa103c07d0aba20fc39787870c621f1437a8488839b152435280cd01e906862bd809900fa1cbc04785490d4a03d40e681a10dea3f6c22390cc839b1bd441f890d03c63bdc287408f839a15a404741cd80fa050c0e683fd23fa0fec1fc84890c4a0f1a0e6c143040e10e4397807d027e073431390230912059c16a8fda839b04fc0a1820708721cbc03e8099039a1ea424481670dea38947ed868d25f60b545ae8232839b09bc41f855f249e1a5c1ec81cd03c61e22103c09900fa20fc8f583ed0c4a0b3400641cd84de20fc1ec8c291c321e4c2af81bb038a10fc1ba4167802603d40cb8009040e0652047c57b013201f4397808f027e0ff40fc91fd0912065c2e783cf107e185428586511c4a03a466287c5062e1e4a047c3d7013201f4397808f087247ac1f88489032e032c2e782f102ce04c400680e10702179c30a850b1a6619444ac80e911de521c36941678abe20fc04581e901ea1a5c08bc1951afe1852047c33507ae09bc04c807d107e1cbc1db83292602253c47281670912023c09881e9072e5434922831d0032103c08b887b0399023e047886b0e060bc20b3c57b07ae20fc614855f0c561a5c34881e90b4204c443582f0813301f43978099091215240b342258e1209ba0bbc26f08a1059e0b381310ff210e416580c3107e15c40bb826f0f06171417881e3039231ac1bb813f06fe0ca4980821711ca0d346f083d71ad6050a0bbc1310ff210e441f855d0a5e14f418f863105e21ebc40e813f07ae4c0410b83812425059e3fc8439059618fc41f948d03d20e5c77b813f0d02491419480190e120ddc0848170813301f43978099107e0b2c2b8849f0c7e03a47b581bf0d961b3413787830b8a4bec0f192a11b8610ba04cc19702ce1bd407a870305e205dc2e7819500fa107c18b88a70262012c04c809d0d4a18fc41f872f0b8a32542d4879908ca26540a185410212184c0e2800d06f610e41c68009027d05de0ca807d02ee00648cc865c82ef466432f416780fa1cbc0b380f50ef21cbc03e883f037e09bc0cb816701ea1a940bb8019062e229c3e781f90cf6065409f800d08720024103c995192906fe2ae853d0f8905de07a81bf0cbd059e41f890d044e078c0e48c331d1e059421586cc82cb094c4b340e98dea059a06ac83f103a065c21c826501d21044137855d26ba1a5c6248079039e10dc09f85251dd200243c38703113a265407a92bb18060bc40ca882b210a09041c0804b19fa45f406a84a681d310e441f816501d217040bb801909be078c22886970f8611aa0bbc83f0aba14dc9ae814681d320fc40e819701d200642ae935d189201e409f852500121e1c4ca80f519720652074c83f0f2a19a40f184512752113c34b81cd05e20e343d9836f027e06547d9800901d203d20b2c439040e059400c81770aba4d720b2c83f103a065c0f18451089e1a5c18e837f071a1f0c03c813f032a2a1c004814312ba11e490681650cc6370c07a4207907e081c0f181691d35081e41f80190aba4d7403c8cd511260c74292844d0f0e0e54762400d801a1d52065c83f044900363978107032e173c244807d001a20fc06594fd0e060c7c6a89194838b0c5c18087ca819747ac2af85710ca2032c9b0816781ea1a9410340cba3d6157c41f80cb0d2e078c2218166819747ac20c883f019610f465a8a4d0392033637a890c8197157c66287cb0a5e28ca048c31705fa1f2a006c07d0e5e041c24480cb027e106441f8131001a114422681e703c60dfc1ca82f1019a1d9c1ea82a7055209d404840cd883220fc226839505e211440f181e702ce0334969855f00f20a94182823b0f8e150437a80f5032a1a947ab40cd813a279417e837d07aa00840664167907e145400c8787003f06fc07a400d80fa1cbc08384890196065c2e7841904ca0c7c18e8317038a05ec529800d04660aac7ed83d504ba4cd2006c1c503ce0c5c065841904ca07c44a1800d0032059c1ea81a3040a) (ReplayFast.packedGroup 6 0x41c424891b3012a138c37a817903da430a149cb0916021f7c93289c9005a321c531873d0e762c1c946879f15d90a461658029051338c4586424fa68e32920b3c92501e904f677f83f70eb61244203859e805320cc6b580290eb232143ab80fd02820d9c7778b66818f0dfc02b813d28b6031c0b3862f02ef056412582e2827b059c31780fb00ae361410582910b3e11c46c940c7a1ce04f402b945b018e082c0bb40c782ce01d403b837f00ae516c0288289027a255c063875b0a8a4852063c051018e0a5c149824f1bd50a2609e805706fe279c1b0820b28b605de1178b0d06b22c220b3c05706fe3bfc4f3836306c203f403c822b28b504f6313837f106604f477f8363103a03f4642413d8c4e1104165883306fe01d403b855f0eae20741e3816702ee045c09e4167906620740b3813d05121e4c1808e7285131f143e58289017d0a5e02880c7052d092e12581c28a8f136c04a453d8fb6015a29bc01314a203d228dc1e90b6e1e82284c1b72399141612c81c28933354c55c442389322cf21afc08f0bce185c31381430ad60d7c0618195099e24d47e8435f86be03d4738875920ae1bd416782d502ae015a1afc6d5016302c402b41038da245641b340b181ea1de435281950162185c3138d7f028502c64198e4502060d7c64287570802079c058813f03f20e3478182b086bf1ebc083813f065210e2081c1950ef21a9473c82ca80f7025c03d814301ea1a94199883703d218ac0ca8721106e18ac0ca81430d4a14241af87af07e2040c09f407b89be09c4211862f00ea20d464287f9059620741fe807b027e10e400685710a0a03d491584c105e2030c2a482170a2b4c0480f4505859601ec31787f9087220d403a8c85103a0ff409f832909be0eb635283a880f718bc41a8075190a20741fe82cb0ff2190c03d8ad70ae2375457c922b05521f8c0a2c821014f20944e3877f05de474453c407b8596190c317883500ea321440e83fd09be00441d6831f014e14548ff86fd00f614140a24515812e208226fc62f106e07a421f44c78bb625da25ac08f032a030c0a184cf2a163f42252c3eb07aa1d9c3aa449f832e0bec5a242b180f21f041b1814d0561122639587270efe1352232c5f320b1117e9998760888b37745b08d7c887f16dc925859687671ddc1d9443d8c4e16dc2cb84910f5110de35c86c10d460b043384433990e30ec48d86c0885f321c6048347868e3fea16cc1e905b21d7a064c0c908b50bf66438c3b12510b6641b82d90ec6142417e421b857a291c1888d7d08fe2374351821b0d810fb62a894a90fb640ec3bb8e491392180c3008c3b148e0af440243198ec207941f785ba85b30c6416c92bc87b315443348aeb03de1f6c81d89c9060e30ec752845486f70fb41f7921486f30f5c2228dbd100d0dbe326864b103e1e8c9c08c630c710d5e32185ed0e090c868788ed3223e21b20a2c59f028a165a17ec8371ce21a6a166c54f0c8e1f6c2a88f351396273c4e385eb1c6e330c86b8fe9034e2a045bc886c85530cd41c185c2854b03d46f682ca85172d7437c92fb0d950a0e32884d1094a151c8b9895f1111023e04787850506065a0adc5f502b60a2c2c2428397e20a0665282ca84fb179c87e8616844732943aa413d906620743fc8eff084e04f405f84b4827b157404e838f06ea0ddc11191950a5e0a0409e4223871e1574141827d037e04f68bd86970d2204f46bc410388720ca49de4025804a040c3b7407d8dea081c04d807c840f1e245038df300321574a6d87c8839b1bd43c48a0728a637cc97d84b113e9068637a846308f23f6c16a8d8f00f2522c7b78d0529ee094c19080190f1215743e4417786ca35e434b8e530b89059e201835702ce1bf48e481c30469059ea379460822f02742ae87870f961f1416886fd064103a61c88d7081ab3bcc52140998eaa10e2047c00d00ad01f671292fb28a5003603e81170286003431381970b9e01f408b8143001a408c18e8627091218a4309872f0ae21944074815705aa2e9a006c1170286026403e883f0e5e44bc098800d02ee023c20f826f085a10dc2ae8d6b25a612243b4853718460352047c07d02ee078c04c8195011e0f641658789233203d2047c08f0e5e01f4244817703c6033407a86a5022e050c04c883f225e003421c81a100320c5c2268167071a04fa0d0c08f0e5e01f4244817703c6033407a86a5022e050c04c883f225e003421c809d02ce04fc1c692b30cda462c2e482291b3a0dea047c72f00fa12240bb81e3032e033407a86a503ce045c0a18099107e44bc0068439032a110c04792d30ed232544ca8009027e47f41fc83c6811f1cbc03e848902ee078c06680f50d4a15740474177822e050c04c807d107e44bc006872f0d2e06ec0fc855d0912065c13785cf02ee023c35280f50dea38947ed868d25f62d742154177907e1a5c2ae826f0abe44bc0988451062e035208bc09900fa20fc2bd81a1022e05dc34b855d04de113c1cb850e82ef0684397807d107e045c40e84890132079c0f181e90262003421c80cd02ee107c1378437086646542ae92d30e0614dc0e6813f06c20a6462441778af605dc09f81f9079d05de0f48131039e20fc40e81970af6002444e81770d2216841789121032905de0f4813103ce073c41f855f032a01e4890831d26ae0bc208bc1a10af6)) (q (ReplayFast.packedGroup 6 0x2cac95c8ae705221a7c4c3894f163a1204a6e42a38ad22b7209ec0c500621f7c00d813d003b51343e98329003904f63ef89c7198627244d090331f420d64a268ef1174621fc8e781f507860ad4151401b938e006c56e869f260204f226fc69f163a1f8424084018a8a2722167ce31169107c639786b716ee2072062c01707fa20dc1f3838d059603143d78e71059e31bc22640c5802e0e341f3813501820ab4a574031802e0314165803129fa093a018c017018a0a2441b803105961fe471881f081cb012c36e812f03ae043407241f195f62b9c55c8b1d15a219442b882a90652098c6b786ab0d5a271c66189ff22e61a4c3c084131055031616587f9018a07c493c83c709fe0ca47b341f18fb6178406282cb002e20dc31387f9184a17ec307881d0f52100426f81f08c1f3a340f885b705b107c64e38c25198627240f884710b3e223491645fb85762bdc69c83588bc303141658ae70ae21fe457d8329289a2d22062c2cb002e20dc31387af07ce1cbc10582d70bc249e47f78dab0189178600b838d07ce336c06082ad046910f65a4869f17f61ae2144c017087a16dc144871a806300c400b45d98ae23d322dcd3590e4d04ce354813306a1116634e87df1392311c7dc8f6510fa216200bc01700ad01f62fd8984802f0b2c87b84590ea201f400b8b030b7217a43ed856b139230242c28df124b5173e78a8ca488b3116402b4597990e165c3c58c090d3e3ee443c8941065a19cc2c4834124c914f625588c710a20a7c3be89391a95085634f873d0429116629e8b090d3e01f458380171606282487a90f70f2a27244e389d11306047e41288210efe3f2c6618c090ad2473c7bf901312823c3c42c8a7906620cbc0b78a4f08b22da408f86768b931fe457b4215842a1aea2cbcd650b2d16e603e8b06805b00bc015802d231e280203ec07d00ad16a623e847501aa0f022d2c32d0ce6178435e45a18e5e321435c817b0ce50fde10b856b0d3e1f847a689c906560cb46438c090f161af4239867281b31de44e489cf13762e441978331143e300c253841511a501f687b80d9059601f41fb459d8fc230b44e485e7191a43b440e407d8ea20b2c82b94c300f9125e3bc8651213612b425582930fc20dfc24b810902e20cbc198889a852727244e389a112823cfc4158413082a0a4a06cc2cb01b20fda2cbc78b078111ce2b585f5266d0f163978c850d761ae40bd88d4822f2b949878c9515b5037e06f85b881b30b2c3fc801701b22c0c58481150ad61a7ca1b8bc681b343dc16587f91066005c2cb8a0916062c245768ac30ad61a7c32880d9082205741bf945b08e6397c6428117077e2c020aec41508261a7c2b587dd1e9a27241978331078a24fc4d085d91f2e183c149871509a617d447a8daa81b32c2487b85971586194434f8017160615ac5768a090b3a0dfc1c38ff9175625742d589ff1056127408487690efe1e043798dc706ee273421380d9160203440d283bf0b12212c52783d712a61cf439d833102b91676328869f0ad61f747a689c913a20cc46438d65160212042038bb502b623d22cbc6fd01451656a618a068adf1a7c593422b84560d82250c1b7079108ae1158e70836b06d4250456d8ad2208c8e783c88ac34ae45738afb0d3e154e1948f648a9f1a84354413d9392273c64389a10b4638dc3c5813c8a8b321c60489410bc22ed2293c54d09f21e921a6c037069905be6618569207a3fa4a238f3f02dd138e32f80188943154c3d144999daa1f72203c47509a61284440401d8fb6273c71b89c91342321c2038f65003a356c1a09446880f1aec10c8211080e04f66d98ef10eda46d40db813c880f50d45954037865600da201c7dd138e330c3314301a9ee1e22148d3f315f5068610891a6802f1fe40d08017059632943b483f721ee281c86d41a1a1ee0b2c14887511ad606841fb429180ae005c08a82910596189c2db859708e20c02148d0f705221d446b581a105960fde32890c2878f2b6c8cc8ae48523015c00b8115052211c41658301802e43dc3fc8ad90ca2208458487690d3e499410b8297140e430a14bd26104c50a4600b86270b3e034416581150fbe271c66189c9191a15c4555865113fe2fbc5808b09207a3f2c56c89fb0d250a2636185a483e3321c3288ca513fe3b342b88fcb1fea4f8429384a10b461a4c24c413d85462e8a063c3311099005e00b8eff0c5e015c063811d027a100c1fb8aed160207c4583928d18e63b4c18484111b0a0e445859219239507c687380c78512005c77f862f07ee015c063815905c607c416587df138e330c5808aab160e2bb49468c65082615c44c68bef207a1a4a144c0171dfe100c02b80c7051220cc16587570abe1f7c4e38cc305210a4e19883c3172e134c2688aa0852327fc7668651194a042424e90c30ed2485c86e93948513005c77f862f027a0fdc02b80c70fc6271c66182cb16122c045558b0d15da435c88f857113fe3b3479f84a10d2505e65fd86c0802f279c0bc875d00ae005c238859506ce082c6c9401782f2189c00b81590b39005e0bc86270eba39fc159861d0bce031c02b87e313a2320498b89c71986272449f8335160e190c2b88973161217442e9849d1e9a132c00b846f195505e616587f913ce015c063829102b2166c07e8289190a279c14481590b3603f41b584710526) (ReplayFast.packedGroup 6 0x29c165822d0ae2164409f87510ff210e41948271028617a411c8e2508e213cc4c48dbb0156105420986ab0d5a253c4898f970a46057c2aa4239845a0b2c09f87f908720ca41d680f4845b1fe40148e970062029c13180170ff20b2c0148239005200c405382630ff208b437a82a9218a025c578422d84c61fe416580290459098e00b88350ea21fe4165802915962bd4570927b070615c48f98b3f0982415c7128b25041611c42ce4239898208b686291b91bfd08ae35291f30fc215e42bb89cf1722421436d8a1f23da2134253804f11a507ce2d9804b11c2441a053c7f9059607cc01480a7167a2b2c570927b1e9d029e014864300222b5c15487dd0ae2029c65241f3827e030c2a487b9059615c4018801700520bc410b800d0a2900c600d80ac805300c4014822b002e00c401487510e063f9c18f822c83cb19442f487df022707cc63240978c8e3d747c84029854a005c018831f072a00a411c826324f2044c33482cb0ae21e5c1b78b4715f22c6c32883a9078e0d2c194809703c90ea61d4801686df1de41b743a987fa0efa1b7c029054a00c413182cb0f2e15c493c82391afe2bbc58c8a0d092d0d2e3cb8669063e0f1c19481e50b9620aa089c03104c600a415282cb0ae2044c5a38b3f165217a465f8b1a822700c415280290596098c0898f15252e25149b74263a456005a089c2cb2332044a11cc017072a0fc420c915c822737fc58b4029802e0e541528031063e1fe4165922b24f2044c313860d1c8a00a41e3823915f22adc194838504c500a600b83fd005108e61258239233a08ec3bc8d430696266a089c017006248ac16583950ff20a9408992790ae232948dc8553261d0a9615281430062005c061836f245603d21b7c017006200343bc8134854b005c01887f9087215241ca922b0162044c09f83290549044e00b831f106a0ff46a793db0eae044a152c03101ea02c41d482ca82e31be4a3740318062006c0ca8171003603d437c94f5002d05c68cc82ca8063006c01882a4826b35a40ca4031803602b400d8135027e1fe421c83290062006c0ca8135027e1fe421c83290186083c098808f0a922fc416585710ca22f0c14185b902e211dc02d4031811e15241a285b700610d160618143099e4daa12dc65102e108b600b88350ea23ba4795422b802e20d4381822c83cb15ac93c894111b224ac4ca89c9130e253c3f0805d03ca2ad46968ae283cb1e5412f81e515b62b945da8d43041608ec8ce41e589061e2c2398385086a2ab46588868835b078c210845282fb0be42284135802e0e841fe813504561eba05bc3a303ca03dc0aa403d891e05b200dc01b002e02dc01e817d035a4b3c06882cb0ab2329417d834483f71ab439a417d859602dc00d817d1682190c0fd9288807b0b2c12d8ab9016e005c20585cd15a20e1c1f38229259e03441c6801b168200f4595875d1e060dba205c2cb0036096c5a08ab915ce34b44e88c81070a02dc3218c3510423f2c5f5877f15a2004458e8c1114f10dbe624815905c5096e165817d9c6a05f20fdcbeb104105f600d8345194902de00b80b7169207ec0be83fd07ce279c1058b2b0d3e356c58e417d802e02dc0fd83970a322d2400d8b41144a1ffc573817d15a2082400882a9042e0fc416487dd0c8e073c4e489c713a2323466189831f9620948698c9914f20fa48e787d11b5505f600b80b703f62d2400d8b4104be05f45a08647140620642b042219cb605bc02741fb816e2d2400b8ab904b60e3428c822115a20e1c0fd8f4c8443005c12d83e7259e006c05b8b4104be08841b7817d82fa1f6a12dc0b7251202dc55c8ae71a5a271c5a48017072a146434f88d903f715c4165417d939e2e444e489a116924d1c5a7817d23c24d2c0a48c4705d606dc12d81fb0d1d02de00d8dbf002e02dc6d283e686df486490b93e304a610446739368864309bc72f40b7803636fc20580b70036108c008811d18e61f6c4e78e3704be4f5c2a8836f139637940c483208847108c3fc8ad725f21a7c39882a91b5d108e00b801b08464d1c6ca840a8847280c961440b80362cf41a28ae10ff22bd493d8a1906b2513410885730aea213486b804f10450b662058824816f006c6df801b0ff202dc0d8801125f2425205bc01b0ff202dc16c91e105950b6600d87f9016e31cc2089049002d02de50c8ab3068a124c57a8ae105b249ec1c287dd0846150c4e4845d09de02dc21fc3bb1de10f4e3268a7885b32acc1a28ae117460e1424c42918ca629e20d8d1610b8500c63138017106e07a416c843f0f51006e00d829105961fe401880c5036238c45958b4f15f62b9c2b58329055247ca0d8c017268e0b2c1ca87db138e330c0d8434b922e06c632881b113fd031606285cd002d0b3e63182eb0d090a4600b801b05961fe401885710ab253f40628c251c620aa45128afb15a230ac140c3290ca2302464688fb127e218438c84731f76141c35688cd086a282c2688723009e0f4a062c017106e0ff41f3838d046239bc0f3834a803b162453f80db13e1006e00d93470501006e16582cf0062031400e82910ff20b2c2b8801b0bc10a461488b48827b19448e78c651f96104453c90490575007616582cf059600c42b880c5027a2cac26f8ae680371f6c00e801a8bc31f6c4e489a120660a8c56b944d1de20f0c5d142918ff2))) (q (q (ReplayFast.packedGroup 6 0xa0c32883810652043c35586ad1056105420986930fea22bc66e407b8062000401d82890c4e00a4050403b814e006c09f803b002e00c48ad82cb003620dc5f8820f00f607a41cb844f08224c6a03dc1430262038401482f1070200c473882b30002204c2f382cb0ad61fe421c832904ca19a40ca85ef009609f44e9810712aa25641ed820b125e2294368812f08e2069c7f181d70a9a0c3201dc0a7003604fc00b803100362fc405881e9072e00ec3d4807b01b21044091403b802e00c441b8029102a00ea091d31b0595036600b8031106e00a429581228163005c01880010036083c0588c4f106e053438740b1828604c4070802905e20e0400b803100020b2c2b588370ff210e4194808f04ca19a440e87a907ae139443588ed11d2307c6408195009633f47168473025e069c0eb847111621b4421a820b06160a7416340a78062005c0008029014e02c41af90570dea3914a458232814f00a40008031002e1d441658837014e07a41cb8ef7248a1a0400c81bb0e1206fc31f83770dea04240af82a90fc2271c6618f16814f000401880170ea20b2c41b87f9005206c40538ad715e22b045548aef0ad603843f08dd91392179c2fa85f11812323440e858907ae11d41aa84e70425029e0008031002e1d4401481b1059620dc3fc80d9157e2b1c9308aa50ad6038405383d7103a179c6ec40a7874a38b435280a681b3000401880170ea205742f3915b1ce20acc18e81570dea00a40d887e113a2320498b82cb01b21f542b58b1316524dbc11540d9805206c43f089d119024c5c4e389c90596070c56d80d915c9070e194930123e60d3c58d415f878e0b2a0aec0010062005c3a882cb106e20743d481418abe05341e78fb503c6110c29785c4800300c40008141002e0ff431387af1a9e00a41f3838d05ae057a0a0c03100020b2c0ae81430ad605043fc8439002e20dc5f880290a92023c061826507ce0e3410587e90d7607a44c381311736195a0a0c031028200020aec0310002006c0a0c14102ba005c3d78e45291a00a433083e682bf52bc8e481c28283005c1fe80290c4e35ac7228c850eae03f40a08b6706cd05763168017291a00a411c92cf071a07e413792f1228e2a8c318878722bd000601480010ff20574178813f0186152421c832902be083c165857119a1057e00b80310c4e1fe421c802905e2085c047860d059604c41c0857106521f5c98088ef130e0d4463f86be82bb00c4000801b0052005c30681b10fc200a400080170062006c30681b102ba2b8c3fc8af706520b2c2b88651156a2b3450e89c9138e323449f8f9510c2330c7dd8d470d5a3c5c086843110a2174426284f109ea1ba458c415d82ba00a400080170062006c30681b105961fe40af92610bb1057e01480170062006c30681b1042e005c01888370c4e1a7c3ee89c9190e323435e86bb08e21cbc2cf881d01a20f5c6e2415d8002046400b80310036183455387f915ae00a40d882cb0ae2280432887dd1e9a271c149832f19861e043bf8ecb1e2e3d0c349410781c23784607827c8003000400d80c3028604fc2a4801b041e15a401482f11aae261c98087b88003000406185490596050c083813e82170cec69f41078ad600a417887b9042e4c0412a400180020b2a055c2170d3e321c64682150d7a30541a8847f07b6323c9934001806200a400b800103d202ac56685c3157e2b1c34f83970d021f84844829713920cb40838c87078902ae01480ab143a2b8c59382a90ad61f844e482810b9102ae3fc8031002e00040f4883700521a7c055837f055249143408a0115ba2b5c2b58adb090219440ad810b1dfa096c3978109037608941bb410b890215ac00b80310d3e07a408e8837065e0cc477b80190aba1a5c29a810b130e263c60f84070b120354445410b8d3e005c10a8d650d7a168447a87a908ae2f42055c0310d3e005c0f488370fba27246438c8d0156085c1fb86bd0d762bc41cb83290d0207c2055c7dd1392302464389d10d3e2b7456b856b1aca3d341988adb09022ed42c284070bea23d2000c029036200045668ac70d3e15ac3d387f924c1000601481b100022abc55383f71569000601887f9005206c433480ab143a2b8c5938af7065203842b58dd90fc217d42f889c913a230246468f95190216247dd835110ea084c45891130002042c0eb912081571e5401886690155037e328815d18c902ae01481b10fba27244e78c87181232344978215005a02ac56e8adb0ad63594240804b0992037c2c440ab8fba27246438215139e314c646869f042e0fdc05586bd1626351c23f81f281571f744e48c87042a273c6298c8d0d3e1ffc1fb82170d7a2c4c35d92111e0211fc23b82df061e0fa401b88de814f37c45674031802e00c441a80a705960ff496783e7071a0344055815f02860e7413885e90ad608b43a882290462207416e809301061404285858708de38944a7849d01ea004c858422d802e0b2c0068549018634440ca415f8062029c00b838d01564b3c06883e707fa20d4165822d0ea208c440e80930a1638940af85ce845b00c400b80a705960e34055857107fa08b48fa8239802e0e341f383fd106a00a417b844d063a4722116cb3d164a510458b415f9bfe0bec9b740ab802e0ff441a8d4f1e063382053c031002e029c165822d0156130400f40ab8062) (ReplayFast.packedGroup 6 0x4cc0df809f018a13f4085c2a914061acc37f40c5813e006c099810b037d027e00d8133037e0314000809f162106fe0008aeb15c2495c57341338002006c043933f0002021c5978b2715ba1b5409981b587061acc903413380022cbc56e8a11020f19a43ee8a611391021e0838b09020e021c0998115021504ce0008b11020f000400d80870266041c50e8b4d16322d245a387db1086329ca7589c9139e30ec0048b91217a455441185b3036e243c20b882302fb0bac9bf41078266041c043415f8112318c0da41338266021c0008b4d003653ac5a487db139230ec85e8a1d22aa10d40048af7138e330c2b491cf0766088a099c0870036027c1548a030fb62724062800919c63ab421940c580021f6c4e48b2128b22d5c09b842f288e15142d187450e8e153a04fc0870002006c3ee89c9190e323401689c7198630240858b2128b22d5c04f8137023e16242a28e5b239e447c06d81d0810f006c3ed89c9190e09fa00dc01b010e050c267800104e206540cb813f04ca29d2043c0010036021c56e8b2f0fb627240048af1018a05f427e40c5810e02860508adc810f006c043815f15c5021e00d808709fa0314154922b020d03160008aeb15c240dc56d40878002006c0438b4d24ce1f7c27d89c8810f006c0df8133018a021a099c10b0075031600d81bf018a042e3ef89c91812323461d89930266321c016810a82671f4c09940c580361f7c4e481bf013e00045018137018906fe0008aeb15c210ec488415f80022cf44b18b4c82bb473c53c40878f2a1f7c4e48c0918763234043899302ba4df4099810b82161f7a0aec7df13921f4c3ea815e810f00043ef89d11306273c5c889c9191a321c5168b53168a1a747dc8db5010e11644a091b70c9a06ac224887921a617fc1e041338fa21a8c35080550265047e0008a0315fd021e00087df1392302463087d50fa627444c189c702be4a1c08f8b448037021c061801b01ea1a740a1813f032a133c0df815d0ad2537a0aec0f500021e543348265032e15a434e8545207e069c46c8bc3226624ac4ca8605130e1d3c06d8bf5176a08440ae41bf8d3a050c0df87d506720cec60c41bf8d3a050c3ea8545132a2fd44958795037e023c69f41bf80020cb419587d50d3a050c0cb82650cd2038c1a0833f0c8a419430289df132605720ddc3e3043211b20d3c3e50c0e038c4e941a19806350c66382eb118d057e6438c0918763ee44a089931bce1692043c01b010e2c9c54c815e82fb256c154415f80021e543348a1115ba2cbc594804d1625057603283c1129a21242ab8477094612fa026c7db139e2e446da92af139230ec4c9892f095200d42b9857519761f5433385a70fea28e41d5812310ce0e140264157918e1bba097c5a31b6a30ec4c99169001224fc328885b18ca0f042d38161109211846e7410f8ae615d4087412387ca42bc69a410f80ca0f044908849090a068201ac7db139e2e444e38db5255e272461d8993198632347b285a3239e0cb446385a70b5e1bbc5278217070600d2043c01b25c2006c0438107821e048c34e87db1392321c02e81070ad2168a091ca21163615a424087db29d632fca2389c90c0a036c61d854513e20bca087c001026e2c84a2c8b530d3a15144e48648821727247dc81078fb6272461d8993190e53ac48283c110f23d941968673250a469a043c01b15c6021c57240d981b21f6a081d0b91049021e0008aeb14020a8c3ed90471392273c4e38c0918762e446618e05239e169c3a792ad28ed006e04381430ad204fc061808f0a92006c0ca810b0689006e043813f0036040c17882530b7e281c6fe839a820700040ca8549011e050c2b480c3032e085c4f68345067e11b2062c00128422bfc9808bc6810f021c56e80c50141027e0008c8d1812321c5a68b2128b23ee40008ad52682027c7e78bb5202e466c60984f9058a1aa2058c7df138e330c8e78872810f021c06280b081b300e44e440c5818a0452058c0b10876021c00d811d01b228742b48fdf0fbe3b8c4e489c707c60f9461d89a10072330c72d8435078216045bd40d9816210ec043801b01b2094c03d85bf1dc60e6c212931e81b310ec3f089c9190e414c9f48a62816300040439421026e00040588b11018b01ec15440b180022d34a2c8b2108021f82043c7db1392321c04340a780f60bc2050c001165e10ec593856f15062b1c86384cd15e1021e56d800115c62bac21d81191a5d00a61f7817c8037006c02b8ad9160604543ef89c918762c24604803b13262aac6a085690d3e00a201dc0011621006e00d813f007601ee41f831f072a06b42df403b828615a409880e101860bc41c089ed0329006e000866900a200c43b981b10036017c3ed89c9190e00ec59389a9158d00ee21d87db1392321ca3e89d11902271c66181b11dc60f941f186050b2e10d45668ab5163222c407085691446075c36e4031863e1bf468640298f4e5404195832d0ce5006e0008aeb15c6046456e82a3087600045758aa7140206c43ee95011fbe3b8c35889c9138e0dcc64383c1147e021c5314017888e024a000c01700620004062801a802f005c00d83fd006200043a887af1ce20c7411881630205006e00b803100020b2c3fc8669005200ec313828900f622ac3d4801b041e1cbc627826505e204fc21c8195026205ec5f8804b0ae2)) (q (ReplayFast.packedGroup 6 0x2e2001c055005a070c04280550006070c03f81d104be1d0c3ee89c9190e30ec004947d02ba0fb45778a03160105763a1936d14062c1a042c7dd13920024042407f805a000c3ca8055057602140e880550006070c3ee89c9187642f4643802d003615ec3a18b6302ba3edc4028b7f07ca131421a891f00fe0fb4a5482e1076619342a541d1838600b400180550cd200043ee89c9187642f46438795003615ec96c92e316f651f41f28b7f0bae13d47138a631fe9070e001802d037f1f744e48c87134206d60008b4d0f2a4afc327885f1b663bc4173851f09d206dc66b418180022c820bac7490bee37ea016c7dd138e00b466185710ca232942d58769093a0c6a046cc6513fe10440848164805b000c3ca87dd138e330c71980550576003e2b8865118ca14241d84003801e000c0168755263e1a2a016c0011622003e01680552456003c3ee89c9001206fa016c00300aa00b40008acd169a05d4042c75515ed01fe9f38e94805b02140018055003615ec3ef89c9190e30ec646808d087601fc01680ab02bb37748b58aca81571f7c4e48c3b100a200c0c78993138e330c6468c8716fe0f042628647207a00dc05586bb073e0d42055cd9518e60bbc1088a4b239e24ca03fc7df13923234643802d0fbe272461d88051006264c4e88983138e330c643807f1f9e1ae456587d11bba31cc6ca91cf05de24ca03fc18f09ea2dfc2628647123e0ba403f408d800202143ef89c719862724646801100aa4d0494388211f962094046869f0ded02360008a2d0e761dfc1f487d502b902160018055010a000c3aa8208810b006c2bd80850fba27246438c8d005a041a042c0010fba27246438c8d005a274464089c7139e314c0298ad526822c848cd808d01562af43868f0128da021440d8fcf1262214423f82bd098902ae309810a810b3c0415f8085015502360008613021606d455e8dc50096061a001c08d1612000c046922b169102363ef818100aa272461d81c3011a19a46468c87003615ec0168a608387060402a89c90012000c91581bf94062bea0c0c0030fba00045ab89c7198615c43288ca518ca1da420882530f1e0df424e8bbe824315c43288c6c801f00049158b5680070154001800f00022d3450e87dd1bf627244e385f70bf230ec40283e30782018e6618571013e1424632400f800210ec5a6400380aa006c001800f0af61f746fd89c90bda321c7db8a60801f000400194210ded000e02a801b0af6003c03186d50fba27246438c8d005a1d3c3a687dd139230ec42d84c5123e16cc47088c3139e314c6468c8700062b0a031c0011622003e02a801b0e72018a001c217202a0c3c1398249001e000c3518f010e0d018e00087dd1392321c646802d2682018c0908011168a190c089412180022b543ee89cf18a6272449f8c87138e048402981810e7a02aa0c0c9c9127e32340da835506a206043ea86510ba506d600080d101ba2af42db8f1c824313dc27686bd0fa219442e840ab80023234643857b0b66131434f88e1220e2c848cd804b006e0fa405588d880c700049a087dd1392321c646802d127e13e40318011168a0fa43218dff186a1f541968fcb0c860a1c38a816080c7000409084f90af619a4590919b0c22018c4ba82c5069904860c6818f06a9018e26386108053079c014401d8096007202ac00115c62bac00d857b00aa1d0c5b187dd1392273c6438c3b1c6e2014031812102f21d5498f417980022bac3a188051402280c56b911f02f20984878823d104905e60008a0315ae447c57583df04be063c3a18a010bae1e9410d8ada824300045008aeb136a2b5c5018ad880c7000400d857b15d628045718055157e04cc03187551d2d018e000801b0af62bac5008ae3157e04cc5b187430fba272461d8805031e273c71b87950cd22b6c060817900c642dc3ba812082f32d8c0c787dd139e24bc71b874316fe175c27a852722a605e413687691d62130a099cb630e861f744e48c3b100a063c71989b5008e17dc51f81218fba273c6298e371392321c160830b0d821e9413d84bd1239015602a8ad8813f27a4652405595ce48ac00087dd139230ec575809f15c23a5c02a80c59d5e1d5204fc001157e1f744e7892f18a6272461d8c8715ce2b8c5008aeb003615ec33480551bf620142f3818f15b6014c04f80a102162a9c06286c11e0211fc15e886e821720fc1cb81e90b6e49143198185003103160c782c10d6a175c7f140a1831e1aec8f882c110dd027e000818f0fba27246438a0115d617dc6328ca5042a1dfc4388a3e810f0c5c00c4055800210ec575401d93a2320421a84c51162223ca8b8e928037007400080870186065c00d820f0e86050c09f805513be37244a9809f0fa2133c35c409f8286030c0ca84cf068d015600081970e86219404f401d810e030c0a1801b041e00040cb813f0e860154132809f13be254c4748755087213ac5dc801d148236ea00ec6070c0a23a44a98dc90e862ee40908a410afe00749f2409f8002065c442809880ab15ac2f9886517a6277c6e4895300aa161423d8a4118be1aec1f186a30d51021e000801b013e021c99f409f80021b5404f8add165e06d4050809f8002006c099809f169a2b8c584810b00022d349338b3d16921f7c81c89c90dfe30eca7d90bd22aa43c4224935f05fe3f2a04fc0010036) (q (ReplayFast.packedGroup 6 0x3a5c5028aef1db21014204843511ba4e24019841b104a3f2c11d81ab0366424476e8676827348ac01bc139006e00440dd8057028609c40cb834501e906ee01b801103761f744e78b91062906ee01b80110fbe273c5c8833b037607ca19dc139006e004419d8205965208145634037827200dc02b814304e2065c07a8341076e0d1600680130d4a35b441189e1134a1c9c6238e1b05ce0f4a1a0c271032e17f407a813f08720ed419483dd13be278433a89a501b63b4c62380130d4a3aac6638feb0a3900de01b8b07027200dc581803b0677145c3ef420d842600245784037827208341db895b0fbe27244e789c7181230ec5c88cc318c20cec59f8ae103e2526c6f38fdf1cb63c5420489bb0ada13149288036867f30242f98d3300710cee09c820d12b61f7c28b804c841b04e410687df06320cec56e851704350cee3ef89c719860ca416181f304c2084c36b901286332bc428b802c841b2b840f882c315e908064388cc682730ccc026820100221f7c92e89c7198604e459f8b170407198c3aa41398f2a4bcc10187df1baa272461d8ed913a2260c4e38cc3139e314c510928316362b3c7e58f890812106c1e08435027206ac0d98a4b11ba19dc2d8820d0976441a18acb3f0c162b2a102c7dd0cde273a089c6430bda044a100d25b04022b84101d30f1b290806100804d809a07ca100c0070402085c20c8395063e1c0c0288159052a0c547d38203040a0c64248848f23d61b9c0b583d486331c0c52287610d95085e20c83950e060c647318479247603bc06786cb02d6124437342018fba27244e7800917222be457a81bb988e029e6638e1b0942350a003c007014e015a0b0c41903d2146c1cb93c6814f001c19d8669027e030c0cb8265003615ec04781bb14c226b4053820f17e238c46d990d70f3a196c63187f511b60c4412f8755075d029e003813f04ca0cec0618197011e06ec2a482010ca215c46328ca51f96004c3bf80a724560bc410b89a908da40844c383e506560cb4489843102c1080619d801b0af6001c09f82650cd2030c0cb8a61132a023c3f28099067e04fa053c13f104a0804053433f832e0f742368217067d0cee19d800700ad0cee00382710676368c107433b800e0316138813f0186065c3f6833b08720d040cb808f01890d064ef8dc913520cfe91582f0867748ac008400180020f62012c00100490ce6000849e863700043b7430f800216f2186c0011a050bfe00085dc85f700042b242f38002262a177c0010ec909de000827685d3000432740af800202ba033c00100cd0b86000910485bf000499542dd80023df216bc0010e150b2e000924c858f000441642bf800239aa159c00106e10a960009458826f000409b4297800250f2149c00128410a46000942a8513000437f428380021bea140c00124fd09fe0008e2884fb0004a08427b80024fda139c0011ccd09b6000933e84c70004947426180024a1a12dc001264909560008e8884930004324424380024afa11fc001097108e600092d8845b0004955422b80024c72112c001249d08760008a2c83df00040f741db8002076a0cbc001032d086e0008aea8433000455e421380022cba108c00116ad07ce0008b5283e300045a241d1800218f20e1c001081d043e000840c815700045a6408580022b52016c00115fd001e003802d00062d1c023c7dd138e330c3318b18806b1f744108dfb1392171c693402d800e2b8c00080851699001e000802d0006006c2bd8007225626ac3ee89c9138e321c61d805d006a2d4c5a781f313263b643a1804725063f2c05581390fa2043a01ac001005a000c003801b0af626ac68180010fba273c5c8869d1392321c02e8c3b225645a44c98ed910ee00d4333810e800f070c0e8800703e107ce3a686011bf5001e3ee89c90d3a321c61d8107000601744e78b91003645a495780071db221dc32681ab104a06cc4e889830f2a19dc74583fe800f15ec00341f18386074401687dd1392321c001805d13a2260c4e78b9118fa1e540ebc69d255e45a45708c871876041c8178e5110ee01940d58667129a467a0e8c1c3000600b45728a21167e4a0c3ef89c9138e31f461d8e511bba264c7e581390fbe272463e8e511876264c6ee83c11496084464390528273330c8e78138838700040168003145d01360008dd51689001e34e800702461f5401a4007800e1f744e491691876264c026415d80121d54576412f8fba271c6618a8c820f1d3c40282c10d7501fe3ee89cf1722272403f83e121f101fe61d866b0d3a4abc8b485a710e201b2016c02d0876000c93c8669003615ec0838dfb0fba27244e789c7190e30ec5c88cc300ba2ecc8f8880505822dfc957807f078d041e0168003003615ec510810715c902e63348a60805b00040018aeb005a000412f8b530d3a1f744e78b911b6a00045a987dd139e2e444e48a2d1d1208744108823036e233c49b92af10ae1dec4d08ca5048602e2026c69d009a043c01a407f8d3a15c44a0832d025d01a61488c6480ab252c0858aa6805b00b40018669003615ec02a843b24f21f7454189c913fa298202ac43b00062b9455f930f0fba3b7c41080691392090411f8c871876268465089bf100a2e7c41183bb11ad00b6000800315aa2bac3ee89c9139e2e440008b530d3a36d45168e89043a20844119085036e) (ReplayFast.packedGroup 6 0x3f6c5d3805900521eb437540c78dea1e246f99453029a00642588539241a1a4434c87c503361d82044c07b107e07a41cb92450112026c04540898dea1e2400c86ed28a6157412c84b10f8a48ec3b080eb2835002e044800700561bd401b800b00e2031c21280db07260ab41bb8f51091e010a06dc09b08c61bd43738cb304a60a2c31481dd06fa072450740c78112001c0158037001601c411b86f508c600343c480190dda48f4a29855d04b212c46678f510f7601e40e6816b01e61cbc067810906da0f541eb80c7032e14a440240c794364a52005c6f50b6e002c23c8fdb0d1a48ec10380ef03c2053a044c02b000e003401b808903c6026c41f84630dea01ec019831b04b24e5c1228f510f5a4bec3754089806e20fc003802b08c61bd403891eb048a1d8431481e7051a393400c87bd27ea4d72038c31b001900ae006801f001a00ac032cb0b08062c02020c94b0096090417686e080570034032800d0112010403887df139200ac510833f165100ae044802b018d01c60068089008200dc03887df1392271c4e88c3b1902216c98b834480e320fc0b0402b92b617cc2b587df1bae272401580708083010421c800d027e06540cb800912ba198c07a4065825e2b92020c00d00ca2b940208ada80cb0194044c1f308060602032c2c300ab2be40208aee801b1d54032813f032e00dc21c832907ba02240d2819500aa179c3098143204e15a406d80e300ae065c21c83dd06520994006880b13be27644a98feb11c62f248df81fa80ab00dc044865f00ca0394070805500ca00dc044800700ae197c37a883f0216078c21080330d2a09647a8842b091e164ca7b8ba681cb019401b8055034e015a070c057107e078c287408980ca001c02a86f5006e022430c8761121a015a044c0550f12001c37a80371be6006400386f50aba1974376923d04ae1bac12c85c1096205b46678233174d01963aa8055006e019456c8ad7000e1bd441f80e1154e1f7c4e489cf138e302461d8c5300f62afc0448adb006608ec12c868524223d44183820b091e32a45d380f306021baa044ccc304360cf45008add05463f7c04440e184362804003829d15ba0a8c3ef833d1fbe27244e38c091876330c044ce5b1c0a473c43988711f8d019602a803700ca00ec01b805500ca0c543ef40658cd2019410e802d0112084c09b8181041a08640b480e1065235bc4e489c713a237646468719198632047678be114460392106c065005a02241098181026e48ac04287e11392302464688611f7608342f381a6841b36446dd847d0795069e1cb81e9107e18cc1904089800e0a7410c80891ade05a691580848217184c41f84630dce079c31986e70dea094400c81690b82249c12b8a0f08d50226003829d0432060430986f5139e314c03d8033010a08ec12c92110d0a3d441058307091e2e9c0f380f302da334c09c40659856042c00386690d5e302461d89a1001208346308de7256227dc20487df00ca176c05889d1124222cc04487811902545c411882108220b9c31f807b15820ae45548d412242069a15cc07b107e1bd40f483972a1a00cc227831d21960de43de8fda821730ac003800902161f7a14ec613107e1bd4897800b0cbe2432085c9cf18a62bbc309883f0dea01ec560803300a608ec12c810b1ea22aa4238868524221ba4183820b0a823f6c5d387cd0e5e079c3b488c880ab1d5402a41a79752121c355872c818f0edc3ef89cf1722182c85440a78d4a4abc053405580aa031c0cb8265027e03d40a18439065200244ae899500ae06542b484a922e6069c00680130d4a1b8c2dc88d905ca0a744a78a6d237e10d2063c055006e031c0d741fd939e2e441a540c78cd21e543ef89c9139e271c6048c3b11f624bc5c88cc30656280456e8ae515ae0a8c56d8e05296a3f7c2549047239e2ec432088590d4e02c40fe88ad129a0f7c85f85571dc612fc15c8475018e0f4202ac05500ae1d541a3434b83e6060412a8cb8868f01543ef8ad900760c5618a89c880ab1d5402a832d8872065c09f80f5032a002425489951805015602a81af83e60bcc97587e080ab00dc30986690f2a06bc02987df139e24bc3aa832b15ca2b5c56d8abf296a411c254866700a90cae13a87de835f00dc0d7800684eb27244e780091f1d06be18f87030196184c1ca813903d2079c13a4139907e18cc1378452806f04e402b8347027200dc0a1856b04e2190c0cb85ed027e00341a58d6d1bfe44fc195832d13b21dfc3c084d30aaa244c41281af1f2d0d2e2b58643032e00346ff84650e3e44fa01bc13904e20d1c3218007006e1bd4231834d03b60d2a1a6c2710c86065c2f6922b002200346ff83f50efe1e044bf882520ba29e21a3c13900ae04e401b922b0022026209cc34702722c1a1a3c139068e06ec01d434b90421da491e8df318b6514a1a3c139007604e43aa87df13922b6418ac00915d904e609c8315143207c457087df1392271c61d885b068b10241a0c06306772dc46e683c0862b04e40f88ae10fbe2724004875515e904e609c8643000e00dc37a87df138e330c41087691d6225ca09cc139006e48ac0088755005904e609c81bb83661f7a09cc755027106ce2f689d1190231f432183570892427c20d86e48273001c01b813900221f7c4e88983138e330c4e78c53139230ec37a87951582))))) (q (q (q (ReplayFast.packedGroup 6 0x10d406540dd800602ec3aa87df13a2320498b89c91876002c15d820915822aa457790bd21ae012c05a8011019610d41f280dd100e062436e40cb939e314c1d98859059e208a05ac7df13a2320432d81028007002c05a8c250006002c05d80b5000207a408587df139230ec85e80cb05920f5c8bb85588197002c3ef89c91876216c15d8a050ca23f2c065410b872e00040f485b700a6054c3ee81091435000e05a800103d202ec0078003001608243288397196a022c16491e7021247ac12c81ff24762cac2588c70816b02ec0078003016a1f744e48c3b01f3002c57390d71402000400783970eaa2b5c04d81f701de2b72065c00b1c724ac405840b5801602ec15d811d001e000c00083970eaa08245608a050fba27244e789c7181230ec71b8c53198642f457780ef1c724ac406594eb239e22541d980b11046318c53982eb04f212f425d858922ca02d408840ef8016082430994f304b236341ba40bb801e53f400140b98df2002c50182530c462d741cd8f6f0a7611a400c82ef044a2f8a034c74b061620141608f0080231d242a68dfb09ea1ba2000c00b000207c410d80b9043234b44e38cc3001e084487882611f960b64115801100d21d5205cc00103e2002c10881810fb627444c189cf1c6e0b2c08e90f114e6098479a8c7317ca06a443640899d5e03ba000c00f017202245708001195e06c2000c089205e002c5738ae1140202e41bf811d15b637944e588250c02180c0e781a915021d2c00040898172003c1548a03005602243598af481131f6c00780b90552280c1c289c90112002407c40b980161f7c4e489cf13a231f461d8e37130602e45008ae115ce40bc7288fcb15b62f940d580bb0e96201415e8d868173002c3ef89c90012271c05c8b4115ea435c079c75501cb330c007800b0ae204f205cc0b9001e002c00187df1392002407989d119024c5c4c189cf125e38dc61d811302161d54072410b95722c745689281009620947e590bb217229e205cc7df139200244e38cc3072e02e457a8cb5021227fc3aa40b98fbe04744e48009011202e407cca0501f102e63ef811d0171022608e800b2202022207cd3890a962bba079ca03247a365c57a40e5a1e242f45548ac115de154479d80e50c9a2302077c8651649039685e8ed9017743c442c90e30869003e007800b042207cc6a28180801f039457280bb0fb627244e380091986435c57c800f0ea903ae3ed8667296a049a072c0050175036e3b88821036e242420b82eb26fe057a065d0bd22aa379c21a40c78b6e07a41bd82c88177002c5738b4f163a1f6c4e489c70012330c1018afa8137196c7cf40898016096c940870480f7097c3ed934725ae273c5c88821250606dc940867902fa049a005c07b00ae002c08a807b8176026c005807b0b860224062d161033e04fa044c00b013602ec03d883f06fe02240f4801b248a16dc28d805302aa061407c8789003201e42ae831d0a4a1a6c85594e68177002c05d84fd00ad02ee05d800b013648ac2e1813f070204c41bf80c50dea031c21c808b24020ab43c3923b0962514a063c0bb013648ac14d813e818b031405dc00b013648ac1548ae10436170c1c3801115ae1f6c05cc3570ea9026e005837f013602e409f80c702620e041788057063e20fc06d80cb0e06097441f8761052e079c13780bb08a9036e05c813f0016031c07a81970186065429b9199132a1d5400485e4818f02e402b80b900160dfc04d80db018e014c07281430ad203d40ca84a9027e065c04780130d4a300c94c8995066e276a072c83f03d249142db851b030a055400c80f90aba14c43b0814681b7026c41f80b9027e065c00d80c302c210e400489950fc902e604d800b06fe02e457280e50362045418f883f01d6032c38180db198e1044229844d03ce163c0e140eb81724e943ed89cf1722045a072c00b022a047405c821b15ca280404d866900161e5406385c301ca0a8c56e87db01b2411c4e489cf138e302461d88fb125e2e446618e050eaa473c56b94b510b20ee40758adb095246fc2b18a39086a293c85f826907be0cc49c183cc81d702e4a5e8ae481cb20fc08e8adb00b218fc3288613225d02e604d800b070a0aa408a80c7156e002c1c282a9022a031c41f831f06fe02e4065877901b60c3c4ca8cb91559036e20c8a888173002c1c282a9022a031c00d8ab50af633ac1c289f901720862063c83f063e383c31081e904de02ec2ae8703003616dc298869b21564b4a04dc33300160dfc3ca84fd013628045708ae50c8e031c57180db03622a9c18f870300a22b6c14a84a90fb6199c745823b104a273c4e3810d1722330c36f8fcb1475036e5708647023a016456d40c7843628043ed89c9139e274463e8b911306075a04dc00b070a026c5598ab70c8e0164556409b8136002c154838509fa036c1548385018e256c071896304c207cc0c081371ee9038e59f8b171e2a4b72070c31915e9036e10b80c780e209d43ed409b80161f6c4e78b9113920e1403892a5087649e417e407184c207cc02c818080df198c58b40598cce0c2201bc3e100dd00ce08987da80570c3c6754029987643647698876801b17b4592400b80560034005859500ae001c94a89c71986329444c8ecc8017002c003802b006e01c441f8089018e10840f1809b00f61bd401982590856) (ReplayFast.packedGroup 6 0x3c002c005161900a60078b0b00521f744e48c09196e1f744e78b911392268461d8c090052003c86190470ef21a946a18cc70cb62c0c64582eb0d4e27dc702893d110e1354392402980020244309844100521e5463b800f16161f7c4e7892f0cd22bb4a5a8ac315562c04823809b0952252a048c00f161605cc007c00f035d016606d80ca801f003c02c824e801f000404880590052003c0f383fb213a0004039838d2696104490f920305ed003e0008029001e016404880ef189213943ee89c9139e271c6048c3b172232dc07cd347269250cc9a590c921a2396c43840ef800219a42bd8105007a31243ee84e5092227244e88c3b19024c5c06b872f100620141ef8b7e81af0004a5986d1045e0492048c0590fbe274463e8c8101ae32947e08357213e00aa02cc00f0052024407780f9000203bc41f838d03f20164081c00100ea01cc0f383fb0561016600087dd1392302407781f9071a20fc3b08c490206142c1e7863f10421da43e286c706ca0d84068814122ea047459480591625040e0008c490ec21f7407781f90206179c0908dfa8207272449f8571079e144431f84cb104217442f9936e81f300a4043c001107e0e340fc8f030ec2312424886252852167c288809509ae1b44137835d089e11340f1808681df1f7c4e489c718fa30246618c65194a207c077857128624ddc60e802a81df00043ef8ca518ca207c4e88c81139224fc1c68f0318921394248836b0bce34d41eb83bd13ce175498b852103d5039601e80e50ec203bc079c0010922123c363804681df000430986d10b3e30bc04a855f09b60a6201ec0010c26079c1fd80fd0346167c8dd803c81cb0b4c0004091800200a406b883f03f2036c06e8761189218541e7863f0cba197c410826f00321da418b81c501220c1206ec001107e0e3403a81e70c32119c319826e81b700040fc838d1e06184c3b08c49092250a428885470b3d035e01480cb0fba1edc28b80e281ab00041c68e2f016e1d8462486cb091a0542065c001071a3c0c6248491018f186c1b540c583d604ea03fd17707ae501c8c5405589b61702020c001071a01cc1fd9333213a4d6a015c007005500fe003821f220d003e01487dd00822bc44e48c3b181238147ef8319139e2e4471b8a0515f2003c57d8c01007e10d406d404195f2411c4e78b91125e314c92e8055000219a457c861315de110425486671552010457d877118020f24370404180022be43ca80bd00822b02023c095264100fe3b891bc801f00044e78b9115f202f40074029808e00ec0238b09008e2c2c3ee869d139e2e444e48c871876041c02e9169018a01fc0148739007d03160238aec81773cfc5c88331239e0682023c047035d02e631f83ce808f02e45a38af7143a011c59387df0ad2272461d90d1296a0cf4058404781722d1c02380b915ee2d1c75087df139230eca5a904701361a9c4bc91a1000a2d2400086690af60e3421d84671bf6201427283e10c1102e6000838d12c21f7205ac00722ee062c8ba408d8dba160c00a408b8ad617cc8ba8f3f01ae011201fc7dd1392321c34e8c3b020e271c6fd880519420f845bf847b07824aa406a4035847610442da402b8bda0d4a00dc01b0002321c02e8c3b071a10ec93c8b7b001620145a38b3d07c20f7c95786010401006e57c800f8c162b02005cbc5000100265858a0916122bb458387db1392273c61d8b910cd600a2003c3350003001c0008056800f000456c8007000200ea003c00b00022c3408a87dd139230ec85e800f0246282400d8175086a002457689c71986001c3e88ca5239e0eca00dc001022a1f740ae89c8801f000408a87d306522bb4003c755001600045868ff30e6600d2001c7331681000600180070002006c00780c529fa0bc2007c01b0002002c001802b03d202e41d7800f0ea9006e0058001041e000c003801b018a0bc45018439032e04fc88f80c30e86435c04d87f511b60f745f88d6706223a7200dc01b0016001c001802b06fe000408e81e9007e0ebc164808b23ce32d48f582592476122c26b93de807f0004005820f0006001c12f8a03071610e447890d7223e026c3fa402b8002002c0564011896248ea003c007001f3294000800b17e1001e00180070eaa002c00094fd075d000e000832d0016083c07a89250ea90006007800b0002086c1088003055253f43ed89c9138e321c4d08cc3011a06d2001c00b000202ec11582110fba271c86b80f304350006001800b00222804573802b0362000400d8add0fb627246048c3b22aa03e44329177136a00fa000c1b100162b9c500837f0002003c05a80c715ae1f6c4da80ee816b00040d885b70af6002c57381e914020dfc3348ae30e86014c0a987db021227244e38e49190e30ec661880513fe0464050402b801e00ac00d8add0c462d740b2849d232500ae00794fd0af6003c5018ad700162b9c5008ae30fb627244e789b51c92321c61d8e3702f10046001800b0002003c1548a03005607a405c801100161f6c4e48c3b00124b8c57b834306b101b620a806c80231acc57d4003800602ec00580b514022b9c5538abf15b61f7c4e88c81139e314c4e48c3b00d2012c0088187100e06240c686dc816b037405d800300160aec3ef89c7016a38cc07240b599862ae463285710ca2194c5f783b08023435c0258011016a)) (q (ReplayFast.packedGroup 6 0xf6001933c803b000400780290dea048c231807901fa187c2cf848f0fbe272461d801d045246ec6958fda803b05b406789270b824fd40e494048007007401e87df139230ec023872f100604f402380010e5e000c01e801d001e00a41c68a6b1db61f7415389c9187620141eb918b00fe0d84853806b0d8a09cc13f91470b824da41138c32809315a4058404780020074014800f28be1f744e88c81139e38dc4e48c3b000600f41c68041008e201440183d7031e179c8c5836101a2082c02483df00fe4c5c0418089831e27244d0814081072c7456887e7157101fe000838d06c208a4118832102d21f0404186c709b24f7a024c00715f62bc44fb876d237a4bfa023c001003a00f400187dd13a232044e7892f139230ec334800f0e7e4c543998a25163a2cac56880490e82434440385db16e210d41eb88b3008e462ca8b85e301a21b72024c73f0cd2289458e8b2b15a21d0486883c1086a22c44a49517008e02342f1404780020e3419085130136013c09d40418002272461d8c0900fe049a001c01d007a1f7c4e78e37139230ec001872f100608fc603825b0eda36cc77887111b1246d420a8a1903ed000e000801d0052003c01e87df03de273c71b89c9187631f40208c4909ca000c6fd8805047e301c12d876d1b663bc46c491b5143207aa001c00103de01046248077071a517c023800300d64bdc1eb918b26b6451ca5b81bd26d230ca023c11d00064c5497b8ed31002191c024403d86360004014803d14d6000400e8029001e3f0c01e872f1bf61f744e48c3b100a0f5c0238613088227446409317139e314c334857b01121b3c177820b09ca2dfc1ef82bd15de2b047808aa8807b000402386130052003c00e8fc3007a52cc07280010b3e166c3638bae81cb0394a148491254d03960008613012a03cc7d89071185e0d6c1ae84db01fe0a62023c047003a1f74072811d025e0d5c50c40e593a2320400e9317025d022636292b2808f0004044801d00521f7407289c9187620141eb814d00020334286848f0d92011a044c001003a00a43ee80e51bf6272461d880507ae179c0448113029b08a49594113800203cc1b540e580021cbc04480e5045250a424892a72641039607980cd800207bc0208c490c360b8c2cf80fb02b1022600081ef008252ca013c2a702c1007600380010fba272461d80e5001e00a40a68027019a02246fd88051d5e20fc2fc85f30bee0f5c5898a1115e22b1c03683df003a0cec55789e9074607a48e38822819b00040078029004e1bd407284e10e5e1b2c2388113107e010e06681e300020e340218421089d044e3ee800d2a0e053a013c7dd001e03940ae8dfb0bce0584014800f139230ec0008c07100a0f5c37a814d071a03548c58017222e117c08980d1041616ec3f38411004d0576072800f00521bd439786cb265a057400bc0010dea048c1c6801700021bd4365932d09c20354021918b214e17049fa866502d7072431d404380021bd436591fd1a121234a71878700861e2206ac14d00a61bd41cc80d482bb1bd43658123107e033432f81e302422e7403c414d80021bd43c640e58002003c0728028827f0004072c46323fa1bd4091814d00f1017e000846323fa1bd4091807901fa46ec072861f06c6166c1d18158805310ec02f810b0fba37ec0c789c9139e321c61d8e3728fa00a40628b0d16021db46d9857b04fa46f46c4879b0b8e175a014c43b00be37ec3ee815d005204f62f981268053017c0ae87dd139230ec4e389a1027a042c643802907be10ec6048dfb0bce063c1eb800f02ca030409f8001071a0ab40b48001071a52846c68c3282d300041c683211dee4f2432e85c124e60d8a0b2c00104be051c1928822828f001c21d8ff5279e4f8453d814682bb000402f87dd1392321c08583d7001e353c1c6815f0496462c90c922d012a10847eb409fa7b6000202fc05f013e30ac062c43b190e2c045848fd11605027e04f805f08761f746fd89c9138e17e46438c3b28fa201457683df0681027e02f843b0fbe3b8c4e48c8718762deca3e8b090002179c2bd869f14c60284238866906d5017e21d800f00be1f744e48c87187651f4014880507c20f7c06285f700da027c1e040c582ba1f744e48c87187600a4007805f0bce03140b0c001071a07e41e7865f0cba2e82062c43b0fba272461d880507be0f84643947d24ce301c34f8d2f014247c41438ed3018a0f020aec15d08761f844e48c871dc60f5c0afc00113ce054a0aec00f01471bf4051415380020e34959918b041603448298b19159a1f9c55a4029887651f45bd8805031e2bdc34f91f10051049e508812680c32bbc578806115ed05465ff947c829f06cc592400d8be600320a6c0fd2315051e2408436824f049c57841418eda36cc77883bb062504fe5a48b2b257210f47a68f3f066219ca09ecb7b25c60a24933825b087e45b2097cc7d00562bd44da8b40824f26d459541239c0e0002090c2a70cbe14b208cc83f03c6197c287411780022f1457b4115987a0222051c0a30001010e021863a82272acc6b68aae82231104000410d80020e3c125410b8fba30f497140ef800203ec687930a81b700041c88d8513ce03ec11482e122be02462cf848f2475019692080008053001c57b8107147d003e014800f007500a6014800f00c900a60078b0b0052) (ReplayFast.packedGroup 6 0x21644568b010952158c8df8a39149e42fc21a826906620f7c36f8c05100902c600089e71b0a0b840884067808a00ec022800118ee00043ed89c900060dfc5e28b088093011401d80450092019c048c7db160e145c58140678006516c06d8066810702440a540678002000c02dd45b13ce3614170822d01f60dfc4e680231bf1012602280490075013605d8f64809300040228c7700110116000800700060dfc024821d03e600b40338219070e021405e80ab0d3a0604026805b04260a9409b82f3008a198c328895d170248140ad8c870be20cbc5484045800204dc109831f03f208640c081f3017a02ac34e821d04aa0d2c0418f752532265439e863f06620cbc60483cf0bce011202dd199003300049ed8625050a0c7c41f81ad027219fc0588a35003213642e0927300b502c608d88271fae4da409685c0809b012402640838d3a02c432c865b0106265465691d904764674105902117660cc41978987173614f2041cc871716020a058c69d1c7e12b4255808312ba26542d691d91d3220aa041cc871342250435c872506620cbc0644067809207cc001837f0302019c8cc809680cf012408e80708093019c04180030fb6271c66180490ae201bc1c3937880930004058808300061f6c4e4804906fe021c5e280ce816300040248067023a0934037c7db1392271c6048cc3196e036408040678002020c024800306fe07e406e87db1392321c61d8067016201bc3b08c4925a618543b48c41079d01be00081f9107e02fc21d806e80cf000c1bf8097010e033c043805d0af60dfc04b866900ce49e45bd80a11009033e5668387156902c6000809701ba20fc18b831d011a0a9c03c850f0232110c00c84d929aa170204bc00103f220fc0f49245011a1a5c30a82a723fa0c740b1408d8cba138a041c0490106000405e843b107e1f6c4e48c3b100a0f5c637866c8107012400080bd087607e441f80830fb6272461d8803100a179c1eb83cf011a19b2037c9c9187620141eb806e811b19741374083800202f421d86690af64f6c3ed84e51392321c61d805d100620145bf83df05822be4a3b8af680df1f346fe844c80b7462c2168c328093000c024805b0fb6271c661806d00de2cfa036cc7d06ae00ac1c389fc80b7000402480bd04be016c59f8b3d15ea286434e87db0ae219447b289cf138e20948238f3f06622e4420a841302ad016e0008049017a1f6c4e48c7d190e017401540498092000c02d80cb0fb6020c01f806d070e2d7a041c05b01961f6c08e80e300db191c38288210bfa4dba02fc66b10ed016e024801b8fb627244e78b9100350126000800306fe02f402d8b3f167a2bd450c87db1392273c61d8b910cd6026c43b90d1164a012402f405b800202f4001837f00b6017c03687db139230ec21d803d1ada311c594406d86321f6a02fc00127b6186c0bb405b800e097c001811d071223c447988f70fb622d44e489d1190e30ec4c1805d00920c6476990d903aa326417a87f5086a52d43358b46809300044f383d70876201201fcacb070e2aca01ec43b21b22dec40285fd0c020f7c7698a110029003e000824d03d2084c0a580d10565000e001800f0076007600086510fc6271c66185331049003e001803b007a000c00e82110302003c3f189cf1c6e435c6c68001005a026c1c681cb010a084410e8c3305ee14ac12c82df1b461cdc80d8db303e2005431f817b1892335430a85c109b61364073403d800600ec001802d003a08440c087dd138e447c01e8e3300da2164055821d001e1944632816f004a084a01ec003003a06fc1084031934202ac108829305d23bc41e18940803b007400080030fc2271c6618c6513fe00ec013c4110acd0076007801d000600ec37a812300be084c04b802703e10076001803b000600b4007801d042600c4055821d2456037c042403184261f844e482a500620004604838d02c2179c30a82770b1a47f462e4031842606043f089c7005307c4055821d04c20884639401d8002000c055802d001e06043ee89c9190e2684012882318f6319400e8029049a184c10c80510526298c3c0847108fe11dc2cf80d101361a9c49e80310912016c16b402984c22092012c001082241241c682f71866096408480ef139a034416b401d80061f744e88c81001e0074000824d0432184c41f8181071a48ac2828085139a034416b86dd0212073c319863a803b0004001802d015606043ee81f11da6273c6298795001e1cf4143922b010a09846398fcb08220b6c17b8c33047603bc3428218802b0f04438813a8007007400a87df139e38dc4e48c3b000600945868803100a063c581876d055e46f46318a090091009601e8015863600a400e800f0006020c0468ee307ae011c00a8001004a500c3b040159dc61f7c4e48c3b1006063c4e88c81139e24bc62980290006271c04686690f2a1abc98b8aed067a2c045618aab1606012c3028435098a23744a488bb002a00fc2be86ad0b51009600086f509c238949968024811b000c690876a81070004014801d001e1bd4270812300061cbca2f8e25265a01fc012c6f502460a9c7ed8e25040e197c09085c100f21234012407f83b65362023c1cb0001007618d8d210002011c00e857b00064b7c586880507ae063c3b687df139e274471b8c81160236244f38e27237a4c5c2eb4047803a))) (q (q (ReplayFast.packedGroup 6 0x400a800904a6486490b84271ef21bcc97d801700760004001837f295a1f6c4e480150189005e0008d8513ce0b8491b4009800200540048017045e4eac13180d10da211c45818569109d005e01480098002047400a80a902fe00240384015801e000c011801b002a00c400b87db010a27246048cb7136a272461d90c90e663b0c0448e14804f2b1c1c38aae802f000c55483871581005600080150036008c007800306fe009403a8017005a084c01b83211dee01040f48039049200f44e38651198620940138fe880830dfc19085130daa0844109811d03e209244e389d104c2330c4c182cd1f96026c2574037802e07f41244017802a009403a801b0046003c001837f006e0c8477b801703d200e401e80410fb500f630a865d09b2170201cd27319aa506a00bc00306fe00dc19085130036003c00b800f00361f6c4e480e1181230ec65b804d27a100de00a8025003600f2012c001189201cc3e040179656005c5a040158002006c011800f00060dfc00a8085004a1f6c4e48505008a00c406987db1392302465b8c3b0a26013401c403195720e1c5684015801e006c00a802d049204dc01889c8802b006c00780230fb627246048cb7187600dc001837f0642144c01c8015008a013604d81f6808b000c1bf8116802b006c00787db1392302465b89c7198630ec6438afb163a2d2495c90d114f619ac8e7801480731f6c4e78e371392321c5958ac7164e1d0c9e782af04d6368201bc01b0053003c014863680370004011800306fe006c0428f03006e312401c86250fb627244e78c3b134238dc5c880450636012600085051e063124248859f012a136c7b084b104de18ec295882724da1702022c00f0922139409284ff268e4d2c0a49349082a104c864827b1b3e46d41f083bb278629da01cc001006e000c1bf802300363c0c6248491010a00fc3ed806d018d00de00080230006006c0248084804b02149da83870645006e0008023001e000c1bf80fb00a6009400d8365241208c418d8001019a12443e04025800207a46f4401b8002003c011800306fe030407d801b061a00940f9401b8002003c011800306fe030407d801b004b0004156930a8037006c011c001004a003c0e580230fb62724643803704260a94121403780020094007802303961f6c4e48c872432302461d841110462dec97193cf0c0e0592011c001004a4864210922d0396008c007800306fe00dc1258fd704724da41b1917b07ae082c6cf8282806f05fc000402584be003c01b80010072009484e91fd007b139400787db1392273c4e38c0918762e4465b80f909fd00e60008025213a47f41fd83d704be003c24880d70e5e367c01bc1f3005a06040758210804b003c31b8025005309b43ed89c9139e271c6438cc300ba15a401481f301561a7402640298fb6273c5c889c9187630244e38e05190e017461d8e5b013607dc5a7805f1691009600787db139e2e44012800f00461f6c4e48c8700ba273c5c88c3b0af619a49a3927904724a9439492e3194a0282012c1f305ba0bcc14840238002008c00792190822209477892808047003c03d40118f0e156c3e4400f80020114001837f001e48d4a2d8023004a1bd40918e2f00a6004472f842906da07840ec941b0ec201e4076848d1c49004600086f51c5e1e1c213945300220dda012c003001e0dfc02292350046516c058803b0fb603144e4402380020114001800f06fe48d4a2d80230dea048c88b805300fe1d8422f86c901ee05549e5839880470004001800f06fe011491a803b28b6024407d89e71b0a273411682e1004612541b540178a2e1f6a007c001008a000c1bf8017107e07e4012800f0dea048c08180790ec2111c3e283cf0f0e05ac3c4400f804a011400180172456003c04280cf0fb627244e38c09187632dc01b802900c20e1c335808b158d00de1818160801f0094022800306fe005c915811d012e014c01480ab0426060401c895d13fe04240078955171200da01cc00104260a94001837f012e15c41908787013a48ac02981f91812003c2c48dbb01a2179c1e7926d1b8e4c2a01bc0af052634ba014c0610fb627244e38c09187632dc01b8039164e018c335833a804b00040228003002e48ac043824d0fb627246438c3b010a02bc7528152802f0114001837f004a00a418d800101aa1bd409180170ec21d4c22f83fb0126425c8c585bb214e108411393fb0b8100a6012803d005a084c3ed89c70052060201ec025008a48ac001837f00ce141401f87db13920c6461d80b718f600f205bc001082252846194067804a0114001837f023a1f6c4e48c7d181230ec65b80bb00ce2094000922b00a60e6405b83210f0e3bdc05e92c111260c0c0f640bd800202dc77b83212616000431f80ed24e612c426e917903a207b2033c00100060dfc190841105ee30cc12c8067247502ee01c802b1649019e2588c3b0a26000c1bf84dd08de126c272811703d6458a012c001008a000c1bf8f03004a118c6244025808a000c0338261004a2092033d22b00ce000491589e707ae1f6c4e48c3b015e2012042c085070e0862033c00100931f6c4e480cf06fe2f12022c04500060124033945b016200ec0018b0b0fb6271c8238cc3139e2e4449789c911f630ec60485eb28b60474334879515da2c0c56194b5013603642b48e050c82) (ReplayFast.packedGroup 6 0x1c404480d500d6029465a40278042003c00386f50246000c030800900e2106406a806b214e20ba00dc1751d863854034801a8043001c0078003002a009c00bd4fd00c201c420c808901aa033c00b8cb50a56014c90793690556112c1ea81b90041009e00186f508c6048c0448078804746f4058400f801e000c9a38222800b0014585400f801e1f7400183b7139e2e44028401780ee016c0414001809a1c0c0008bd90ec201bc050400f8006003c3aa801180121f744e88c81262e272461d8c0900060edc2f9856b22ee03646fd904b2a0213dc048400f8006001c03f802d00b2021c0dd85ce800f001c01d80070156000c1db800f04220a0c3ed89c9190e268412182e910be36cc77882e7056a07d446b400f801e00240088003002e008c0388cb50a0a02da011c0070022084c00a856b107e0a4c001806101560114074806303021cbc33e4017800e002410c80110426000c1db81f1049227444c180150672190c0f285e902510046003803b000e004410880370156000c6d280d28023001c01d800f002200da007c015000e003612a8ca4800f003c00b800900461f6c4e48c87006200540068027164e001c595400f801e005c3ed89c918760024001809d012604342128fd726d24b8c1eb80ae8047008c01b8023002a10ec00b800900060edca2d87dd1bf6042c4e485f90bee321c018802e806f0024001802980c201c40678419196a34dc34340238876003c004800300520274049810d084a3f5c04a8dad00c5005e21d80170012000c1db802328b61f746fd89c9190e30eca3e8805031e00542fb802f958600bc58440238146003a00bc003076e00dc3ed89c9190e30ec21d8b7b1b3e51f40c7805d002e00342fb8b27005e2b1a00bc009006e017421d8d9f0fb6272461d8b7b031e321ca3e89cf18a6000c1db80170cd2008c30280b1057a0b048298ab5159a3c0458c4017806e1f6c4e48c3b190e000c1db801680bb000c4ad800d0ea900de0018061001e00443ed89c9190e057a017c21501610046001806100121bf406d809f01760c7c05e801101d20be441f8951105d003e00a92790876000c1db87db1b3e27246438c3b134201745bd85f70bf2003a016c00900060edc01382048037063c058400d8fb6272461d85f3001a200a007c0b1020e0adc5a39297278500362b585f300060edc3ed8d1d1c562724162802f09ee00b2004c01b001200541248651138e209466185de800f001c5634009802a003c00480e1006d00260548015001a002400d87db1a3a27244e883d71812260c0318c65194a034440f91750b1502a600180cd07ae022c01b84910fd602a2003c00702650006465800081d7107400040e9848e0002073c2f70001039600386e481c707e400040e1820a000206fc24d0001036e5ca800081af312400040d5a3160002069c1910001033e9598000819b279c00040c988ce0002063c0f10001031690f8000812b025400040c19b0a000205fc4e1000102f6281800081770fcc00040b7a942000205ad333000102c60038a3e815f3bbc00040a986d60002053d30b000102864b68000813b485c0004097a3fa0002049d219000101ae03580008123001c4b8408ba2320002044cc430001020e89b800081033c0c000407f9d46000203dcc33000101c61c6800080df03f4000406d81f60002033c3670001018e1b1800080c30fac000405f87f2000202dc2310001014e1148000809b08bc000404587420002014c38f0001006e1c880008013011400180090036014c02680010dea0e4407491170ea600a4103404d8002002402986f51c0e000c026801b00fe1d4c0744053802a00240008003023a03a43a9806f13ce0f5c3f581c080a3029c585404d80020e9c0324045803600ea004c01b001200ea020c0010c261102004c009002a003c00080fb1b0a279c16a920a801f006c08e82bf001d002600a80370876002201bc00113ce0f5c21d8d9e80531094a0e400f960615ac0074023a8fa2c9c2b780a08037000400d80032526084c01183a307d60d8c0689449002a1a0c19c401b8002000c1f580232892006a011c0010052000c3418022806305445124023804600a400181ef00020e8c1f5841918860b2422681df01020f54252875506c6008407640298002000c949895b005206041d183eb076e1f6c4e48c8718121d5415980d106d2082c08f8280805b302461d80b480530004003802300064a4c4ad825f076e1f6c4e489cf190e302461d8e3708762dec971947d0c0e181451f8147058246f48298b48804700040019293076e008c0148683026e09840a2824880530004001802300374a4c08e86830035008e000800325260e8c1f58349004602ac0c087db1392302417f80148047000400183eb023a4a4c1d1834900371f6c4e48c7d1812005405d8bcd1421005e003843b16f6458ca3e9267180e063c34f81071afa28fa00ac7550005003e715802f01b1002608a87da8007003c00a803b00062c3458180090ad21f6c2f589c9138e30ec66181828013005457640038002000c00a800928b60dfc07d8d8513ce0b54170810f0332005c90480530105005e0008003002a016c004c001002a000c1bf8009002e08bc9d5909d03960674585810f05a2014414787db047612ca00bc001002a002400782c704a6486490b84271ef2071c7eb900a8013)) (q (ReplayFast.packedGroup 5 0x406c7788411009e07ac0498937284e003422b84d48023000c00380010f09003e000800902ce00040ca80f50132001c0008003001200143c282670d4a3be46638a37132900260038001041d001e0008057002220fc003800f0dea002403880e3017e040c3b080428023000400280030012050c13885fd000e003c37a87950b2215a419380e512ba25fc4a98fcb239e404c6cd807d096e2da2007c003000200440048143001e17cc40189df12a6000c00080090286003c2f984cf2095004621d8002801f000402b80010012001c00784b50bce0582007c00300020024267827101861c040a140098002015c003813f0011003604a80010186167c6fc847100ee298c11a8b8900ce27841eb82fa801300040068057000e00249158028801b000402b800d001e002400380710a0a029c04a831b01c6001c3098011083e09bc04687870962137429f401180e201ec06488271fae072402a400f8002015c000800d05e209c421c80090262001c0388505014e03440ca800100060014061804b00e215240058445113a24ac85d8c73082208f403d89df02123724095821503a621c2006c0a3000d002600080570002037c1388007019a0304915805f239231e407340078002007c3aa800100ae000400480f50d4a004c0478439001a09c400081430ad2001c07a80dd01c6035c0ca86150172392a006c001000a000c35281430bfa35b441189e1134a1c9c62382a10786013c43e8d5880130164003c00100ae000400f8001000e03d404780130002050c09a80c2800f1d540038001000610e406f8131018603d4038801905e20654025808f002614dc2cc8995133626845ed93c3173e0a7c64b845b126e29b2003c755000210e4000800301ea030c0388013001626548ec8035198d001600082648007065c000c001007600040048005000e011c0428003003a1d52002c001001a0052000c0070012003c1bf8001000a05c4016945a800b0004007800700220014003837f00120194a2d401186fe0024035800300c201fc0318089228e4da40754001801e0dfc00380090006000400a801102e2005ca2d4011802a093c000c00f000e002400183b70002516c043803f0066032a007c00f004200540088b02801f008400a80090fba27446408007001e4c5c63e8023008e1f744e78c53139230ec0048003076e2aac5618b0100362c32011c6f50246118c00180010006022c03c806f00ce082c0048aab15862c040159211160e08ec81186f10a764bec2cf4021802a00243ee89d119024c5c0108027005e05d43ee89cf1c6e272461d8003076e3b0c70a876d031e008a017c011165500b600180610012) (q (ReplayFast.packedGroup 3 0x1c000800908720014005814317e201c400186ab0d5a365486b911f04e200340358ef10022003c000861500e2104420a807b0a561554413808d00aa02ca008c00f00e2011c06b80970c3202d406a80c70326004420f826f011a13742e04011800e01cc03880e724060312006c00f00e2011c0128ef7064207a403a80390079002e0008057001e01c404080d70c3612442cf806d0091001600084390a92002c0a18003800e00040048003000a00445f8856921ae026c77881f713be278447189a507861c9a005c0010872015c0008009000a003c0018007002215240618bf100e2065405690d70016184c02089ad0a0a) (ReplayFast.packedGroup 0 0x1238c43aa80011c620022000c00100ae))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472094 : (runProg 6 (evenMask 217) (s2472094,get4 s2472094 0) p2472094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h52 h53 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3178,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3907,Z814,Z814⟩,Z1523,Z2343⟩,⟨⟨(R u7 Z292 7),Z3388,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,(R Z3991 u100 100),Z981,Z981⟩,Z1707,Z2470⟩,⟨⟨Z469,Z3595,Z469,Z469⟩,⟨(R u71 Z1155 71),(R (R Z4090 u32 32) u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨(R u6 Z641 6),Z3760,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,Z2126,(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3927,Z873,Z873⟩,(R u91 Z1566 91),Z2363⟩,⟨⟨Z315,Z3436,Z315,Z315⟩,⟨(R u53 Z1022 53),Z4011,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u43 Z1748 43),(R u57 Z2496 57)⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨Z1210,(R Z4111 u100 100),Z1210,Z1210⟩,(R u7 Z1974 7),(R u53 Z2713 53)⟩,⟨⟨(R u70 Z679 70),Z3803,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R Z2169 u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3311 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3948,Z905,Z905⟩,Z1626,(R u43 Z2383 43)⟩,⟨⟨(R u1 Z383 1),Z3501,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4034,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z565,Z3674,Z565,Z565⟩,⟨Z1277,Z4143,Z1277,Z1277⟩,Z2011,(R u53 Z2762 53)⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1436,(R (R Z2273 u100 100) u107 107),Z2903⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3971,Z952,Z952⟩,(R u1 Z1653 1),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z437,Z3550,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4055,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1902 u69 69) u117 117),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3721,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R Z2059 u100 100),(R Z2801 u117 117)⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,Z1491,(R u125 Z2318 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3182 u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3913 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1529,Z2351⟩,⟨⟨(R u7 Z297 7),Z3408,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z3997,Z990,Z990⟩,Z1718,Z2476⟩,⟨⟨Z474,Z3608,Z474,Z474⟩,⟨Z1170,(R Z4095 u32 32),Z1170,Z1170⟩,(R u70 Z1947 70),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z648 6),Z3776,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1396 u27 27) u32 32),(R (R Z2141 u44 44) u58 58),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3933,Z880,Z880⟩,Z1614,Z2368⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,(R u43 Z1754 43),(R u57 Z2503 57)⟩,⟨⟨Z539,Z3652,Z539,Z539⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1979,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R u43 Z2188 43),Z2887⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,⟨(R Z924 u27 27),(R Z3954 u32 32),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1632,(R u43 Z2389 43)⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1825 u44 44) u52 52),Z2586⟩,⟨⟨Z572,Z3690,Z572,Z572⟩,⟨Z1286,Z4149,Z1286,Z1286⟩,Z2019,Z2767⟩,⟨⟨(R u71 Z730 71),Z3859,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1445,Z2280,Z2908⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z959,Z3975,Z959,Z959⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z446,Z3566,Z446,Z446⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨Z610,Z3735,Z610,Z610⟩,(R Z1321 u122 122),(R u57 (R u43 Z2067 43) 57),Z2806⟩,⟨⟨Z784,Z3895,Z784,Z784⟩,(R Z1505 u32 32),Z2330,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3187 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3917,Z854,Z854⟩,Z1534,Z2355⟩,⟨⟨(R u71 Z303 71),Z3417,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4001,Z999,Z999⟩,Z1736,Z2482⟩,⟨⟨(R Z495 u27 27),Z3613,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1189 u32 32),(R Z4100 u32 32),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1952,(R Z2699 u100 100)⟩,⟨⟨(R u70 Z661 70),Z3783,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),Z2156,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3939,Z889,Z889⟩,Z1618,Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4023,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1784,Z2547⟩,⟨⟨(R Z552 u44 44),Z3658,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1235 57),Z4132,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1994 71),(R u53 Z2754 53)⟩,⟨⟨(R u7 Z701 7),Z3829,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2892⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3321,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z931,Z3958,Z931,Z931⟩,Z1637,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z421,Z3517,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4044,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u53 Z1866 53),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4155,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2028,Z2790⟩,⟨⟨Z746,Z3863,Z746,Z746⟩,(R Z1453 u61 61),(R Z2297 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3981,Z972,Z972⟩,Z1693,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z453,Z3581,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z619,Z3742,Z619,Z619⟩,(R u91 Z1365 91),(R u57 (R u43 Z2076 43) 57),(R u63 Z2811 63)⟩,⟨⟨Z792,Z3899,Z792,Z792⟩,Z1511,Z2334,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3923,Z863,Z863⟩,(R u91 Z1561 91),Z2359⟩,⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4007,Z1004,Z1004⟩,Z1744,Z2486⟩,⟨⟨(R u91 Z512 91),Z3629,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1200,(R Z4106 u100 100),Z1200,Z1200⟩,(R u7 Z1967 7),(R u53 Z2706 53)⟩,⟨⟨(R u70 Z673 70),Z3789,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1408 91),(R Z2165 u105 105),Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3944,Z896,Z896⟩,Z1622,Z2379⟩,⟨⟨(R u1 Z376 1),Z3489,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4028,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1803,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z556,Z3665,Z556,Z556⟩,⟨Z1271,Z4137,Z1271,Z1271⟩,(R u71 Z2002 71),(R u53 Z2758 53)⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1429,Z2265,Z2898⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z939 91),Z3965,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1644 1),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z428,Z3530,Z428,Z428⟩,⟨(R u70 Z1103 70),(R Z4050 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2613⟩,⟨⟨Z586,Z3715,Z586,Z586⟩,⟨Z1307,Z4165,Z1307,Z1307⟩,Z2039,Z2794⟩,⟨⟨Z766,Z3873,Z766,Z766⟩,Z1486,(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3987,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1698,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z460,Z3589,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R Z631 u69 69),Z3749,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2083 57),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R u1 Z802 1),Z3903,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,Z2339,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2345⟩,⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z984,(R Z3992 u100 100),Z984,Z984⟩,Z1710,Z2472⟩,⟨⟨Z471,Z3596,Z471,Z471⟩,⟨(R u71 Z1156 71),(R Z4091 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨(R u6 Z642 6),Z3762,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,Z2135,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3928,Z875,Z875⟩,(R u91 Z1571 91),Z2365⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3437,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4012,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,(R u57 Z2497 57)⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,⟨Z1212,Z4114,Z1212,Z1212⟩,(R u7 Z1976 7),(R u53 Z2719 53)⟩,⟨⟨Z682,Z3805,Z682,Z682⟩,Z1413,(R u43 Z2181 43),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3951,Z911,Z911⟩,Z1627,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z385 1),Z3505,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),(R Z4035 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1822 u52 52),Z2579⟩,⟨⟨Z566,Z3683,Z566,Z566⟩,⟨Z1280,Z4144,Z1280,Z1280⟩,Z2014,Z2764⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R (R Z2274 u100 100) u107 107),Z2904⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3972,Z953,Z953⟩,(R u1 Z1656 1),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z440,Z3559,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1903 u69 69) u117 117),(R Z2620 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3722,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R Z2060 u100 100),(R Z2802 u117 117)⟩,⟨⟨Z775,Z3878,Z775,Z775⟩,Z1499,(R u125 Z2322 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,(R Z3914 u32 32),Z845,Z845⟩,Z1530,Z2352⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3412,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3998,Z992,Z992⟩,Z1724,Z2477⟩,⟨⟨Z475,Z3609,Z475,Z475⟩,⟨Z1176,(R Z4096 u32 32),Z1176,Z1176⟩,(R u70 Z1949 70),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1400 u27 27) u32 32),(R Z2142 u58 58),(R (R Z2853 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3934,Z882,Z882⟩,Z1615,Z2369⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z4019 u32 32),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u43 Z1760 43),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R Z549 u44 44),Z3653,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1225 57),Z4119,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1988 71),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u7 Z695 7),Z3826,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2888⟩⟩,⟨⟨⟨Z161,Z3318,Z161,Z161⟩,⟨(R u91 Z926 91),(R Z3955 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1634,(R u63 Z2390 63)⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4040,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z574,Z3694,Z574,Z574⟩,⟨Z1290,Z4150,Z1290,Z1290⟩,Z2022,Z2768⟩,⟨⟨(R u71 Z732 71),Z3860,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),Z2283,Z2909⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z962,Z3976,Z962,Z962⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z448,Z3568,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1914 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z612,Z3737,Z612,Z612⟩,(R u91 Z1353 91),(R u57 Z2070 57),(R u53 Z2807 53)⟩,⟨⟨Z786,Z3896,Z786,Z786⟩,Z1508,Z2331,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3192 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3918,Z856,Z856⟩,(R u63 Z1549 63),Z2356⟩,⟨⟨(R u71 Z308 71),Z3422,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,(R Z1741 u100 100),Z2483⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨Z1194,(R Z4102 u100 100),Z1194,Z1194⟩,Z1958,(R u53 Z2701 53)⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1405 91),Z2158,(R (R Z2858 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3940,Z892,Z892⟩,Z1619,Z2376⟩,⟨⟨Z368,Z3472,Z368,Z368⟩,⟨Z1057,Z4024,Z1057,Z1057⟩,(R (R Z1794 u100 100) u107 107),Z2548⟩,⟨⟨(R Z553 u44 44),Z3660,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1237 u27 27),Z4133,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z1997 71),(R u53 Z2755 53)⟩,⟨⟨(R u7 Z703 7),Z3830,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R (R u43 Z2196 43) u59 59),Z2895⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3322,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z933 91),Z3961,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1638,(R u43 Z2395 43)⟩,⟨⟨Z422,Z3519,Z422,Z422⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u53 Z1869 53),(R Z2593 u122 122)⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4156,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2033,Z2791⟩,⟨⟨Z752,Z3864,Z752,Z752⟩,(R Z1454 u61 61),(R Z2299 u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3982,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1694,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z454,Z3582,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4081,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3743,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 (R Z1369 u89 89) 91),(R u57 (R u43 Z2078 43) 57),Z2813⟩,⟨⟨(R u1 Z795 1),Z3900,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2335,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3924,Z866,Z866⟩,Z1562,Z2360⟩,⟨⟨(R u71 Z312 71),Z3432,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z4008,Z1009,Z1009⟩,(R Z1745 u100 100),Z2487⟩,⟨⟨(R Z522 u107 107),Z3632,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1202,(R Z4107 u100 100),Z1202,Z1202⟩,(R u7 Z1968 7),(R u53 Z2707 53)⟩,⟨⟨(R u70 Z674 70),Z3791,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1409 91),(R (R Z2166 u105 105) u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3945,Z898,Z898⟩,Z1623,Z2380⟩,⟨⟨(R u1 Z377 1),Z3491,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1806,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z557,Z3668,Z557,Z557⟩,⟨Z1272,Z4138,Z1272,Z1272⟩,(R u71 Z2003 71),(R u53 Z2759 53)⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2268,Z2900⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3331,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z942 91),Z3966,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1647 1),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨Z1105,(R Z4051 u100 100),Z1105,Z1105⟩,Z1883,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z590,Z3716,Z590,Z590⟩,Z1309,Z2040,Z2796⟩,⟨⟨Z768,Z3874,Z768,Z768⟩,Z1487,(R u125 Z2305 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3988,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1701,Z2463⟩,⟨⟨Z463,Z3591,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1926,Z2678⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R (R u91 Z1373 91) u123 123),Z2117,(R u53 Z2818 53)⟩,⟨⟨(R u1 Z804 1),Z3904,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2340,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3911,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2346⟩,⟨⟨(R u7 Z294 7),Z3401,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z3993,Z986,Z986⟩,Z1715,Z2473⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,⟨Z1158,(R Z4093 u32 32),Z1158,Z1158⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u6 Z644 6),Z3763,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R (R Z2138 u44 44) u58 58),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3931,Z876,Z876⟩,(R u91 Z1572 91),Z2366⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3439,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,(R u43 Z1751 43),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z533,Z3645,Z533,Z533⟩,⟨Z1213,Z4115,Z1213,Z1213⟩,(R u7 Z1977 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,Z1414,(R u43 Z2183 43),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3313 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z919 u27 27),Z3952,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1628,(R u43 Z2387 43)⟩,⟨⟨(R u1 Z386 1),Z3508,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),(R Z4036 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1823 u44 44) u52 52),Z2580⟩,⟨⟨Z568,Z3688,Z568,Z568⟩,⟨Z1281,Z4145,Z1281,Z1281⟩,Z2016,Z2765⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,Z2276,Z2906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3973,Z954,Z954⟩,(R u1 Z1659 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z442,Z3563,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2626⟩,⟨⟨Z607,Z3724,Z607,Z607⟩,(R (R Z1319 u89 89) u122 122),(R Z2062 u100 100),(R Z2803 u117 117)⟩,⟨⟨Z777,Z3879,Z777,Z777⟩,Z1500,(R Z2324 u105 105),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,(R Z3915 u100 100),Z847,Z847⟩,Z1531,Z2353⟩,⟨⟨(R u71 Z301 71),Z3413,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z3999,Z995,Z995⟩,Z1725,Z2478⟩,⟨⟨(R u43 Z478 43),Z3610,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R Z1184 u32 32),(R Z4098 u32 32),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1950 70),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z651 6),Z3780,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1402 91),(R (R Z2143 u44 44) u58 58),(R (R Z2854 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3935,Z884,Z884⟩,Z1616,Z2371⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1054 u69 69) u117 117),(R Z4020 u100 100),(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u43 Z1763 43),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R Z550 u44 44),Z3654,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u7 Z697 7),Z3827,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2889⟩⟩,⟨⟨⟨Z162,Z3319,Z162,Z162⟩,⟨Z928,(R Z3956 u100 100),Z928,Z928⟩,Z1635,(R u63 Z2392 63)⟩,⟨⟨(R u65 Z405 65),Z3514,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u53 Z1858 53),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4151,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2023,Z2770⟩,⟨⟨Z735,Z3861,Z735,Z735⟩,(R Z1451 u61 61),Z2289,Z2910⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3979,Z963,Z963⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨(R u7 Z1129 7),(R Z4077 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1915 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z613,Z3739,Z613,Z613⟩,(R u91 Z1354 91),(R u57 Z2072 57),(R u63 (R u53 Z2808 53) 63)⟩,⟨⟨Z787,Z3897,Z787,Z787⟩,Z1509,Z2332,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z3193 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3921,Z858,Z858⟩,(R u63 Z1550 63),Z2357⟩,⟨⟨(R u71 Z309 71),Z3424,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,(R Z1742 u100 100),Z2484⟩,⟨⟨(R u91 Z503 91),Z3625,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1196,(R Z4104 u100 100),Z1196,Z1196⟩,(R u7 Z1962 7),(R u53 Z2703 53)⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1406 91),Z2161,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3942,Z894,Z894⟩,Z1620,Z2377⟩,⟨⟨(R u1 Z370 1),Z3473,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1796 u100 100) u107 107),Z2551⟩,⟨⟨Z554,Z3661,Z554,Z554⟩,⟨Z1269,Z4134,Z1269,Z1269⟩,(R u71 Z1999 71),(R u53 Z2756 53)⟩,⟨⟨(R u7 Z704 7),Z3831,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1427,Z2261,Z2896⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z935 91),Z3962,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1639,(R u63 Z2396 63)⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,⟨(R Z1295 u58 58),Z4162,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2034,Z2792⟩,⟨⟨(R Z760 u32 32),Z3866,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1475 u89 89),(R Z2300 u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3983,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1695,(R Z2459 u64 64)⟩,⟨⟨Z457,Z3585,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨(R Z628 u69 69),Z3745,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 (R u43 Z2080 43) 57),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z798 1),Z3901,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2336,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3925,Z868,Z868⟩,Z1563,Z2361⟩,⟨⟨(R u71 Z313 71),Z3433,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1013 53),Z4009,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,⟨Z1204,(R Z4109 u100 100),Z1204,Z1204⟩,(R u7 Z1971 7),(R u53 Z2710 53)⟩,⟨⟨(R u70 Z676 70),Z3792,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1410 91),(R (R Z2167 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3309,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z3946,Z899,Z899⟩,Z1624,Z2381⟩,⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1812,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,⟨Z1274,Z4140,Z1274,Z1274⟩,(R u71 Z2004 71),(R u53 Z2760 53)⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R (R Z2270 u100 100) u107 107),Z2901⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z947,Z3967,Z947,Z947⟩,(R u1 Z1649 1),Z2410⟩,⟨⟨Z433,Z3546,Z433,Z433⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1889,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,Z1312,Z2045,Z2797⟩,⟨⟨Z769,Z3875,Z769,Z769⟩,Z1488,(R u125 Z2312 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,(R Z3989 u32 32),Z978,Z978⟩,Z1704,Z2467⟩,⟨⟨Z466,Z3593,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1935 70),Z2680⟩,⟨⟨(R u6 Z635 6),Z3758,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2122,(R u53 Z2819 53)⟩,⟨⟨(R u1 Z806 1),Z3905,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2341,(R (R u125 (R Z3155 u117 117) 125) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3912,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2348⟩,⟨⟨(R u7 Z296 7),Z3405,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z3994,Z988,Z988⟩,Z1716,Z2474⟩,⟨⟨Z473,Z3606,Z473,Z473⟩,⟨Z1163,(R Z4094 u32 32),Z1163,Z1163⟩,(R u70 Z1946 70),Z2691⟩,⟨⟨(R u6 Z647 6),Z3775,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R (R Z2140 u44 44) u58 58),Z2838⟩⟩,⟨⟨⟨Z35,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z35,Z35⟩,⟨Z878,Z3932,Z878,Z878⟩,(R Z1584 u127 127),Z2367⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,Z1752,(R u57 Z2502 57)⟩,⟨⟨Z538,Z3651,Z538,Z538⟩,⟨Z1214,Z4116,Z1214,Z1214⟩,(R u7 Z1978 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u7 Z691 7),Z3808,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u43 Z2185 43),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3314 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z922 u27 27),(R Z3953 u32 32),(R Z922 u27 27),(R Z922 u27 27)⟩,Z1629,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨Z391,Z3509,Z391,Z391⟩,⟨Z1079,Z4037,Z1079,Z1079⟩,(R (R Z1824 u44 44) u52 52),Z2583⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,⟨Z1283,Z4147,Z1283,Z1283⟩,Z2017,Z2766⟩,⟨⟨(R u71 Z729 71),Z3858,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,Z2278,Z2907⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z956,Z3974,Z956,Z956⟩,Z1661,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z443,Z3564,Z443,Z443⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨Z609,Z3733,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R Z2063 u100 100),(R Z2804 u117 117)⟩,⟨⟨Z781,Z3881,Z781,Z781⟩,(R Z1502 u32 32),Z2329,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 Z3186 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,(R Z3916 u100 100),Z849,Z849⟩,Z1532,Z2354⟩,⟨⟨(R u71 Z302 71),Z3415,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4000,Z998,Z998⟩,Z1727,Z2479⟩,⟨⟨(R u43 Z481 43),Z3611,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R Z1187 u32 32),(R Z4099 u32 32),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1951 70),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z653 6),Z3782,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1403 91),Z2154,(R (R Z2856 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3936,Z886,Z886⟩,Z1617,Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4021,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1769,Z2541⟩,⟨⟨(R Z551 u44 44),Z3656,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1234 57),Z4121,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u7 Z700 7),Z3828,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2891⟩⟩,⟨⟨⟨Z163,Z3320,Z163,Z163⟩,⟨(R u91 Z929 91),Z3957,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1636,(R u43 Z2393 43)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3515,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4042,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u53 Z1860 53),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4154,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2025,Z2771⟩,⟨⟨Z739,Z3862,Z739,Z739⟩,(R Z1452 u61 61),Z2294,Z2911⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z965,Z3980,Z965,Z965⟩,(R (R Z1687 u105 105) u113 113),Z2450⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨(R u7 Z1130 7),(R Z4078 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),(R Z2643 u113 113)⟩,⟨⟨Z618,Z3741,Z618,Z618⟩,(R u91 Z1356 91),(R u57 Z2074 57),(R u53 Z2809 53)⟩,⟨⟨Z789,Z3898,Z789,Z789⟩,Z1510,Z2333,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 Z3194 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3922,Z860,Z860⟩,(R (R Z1555 u27 27) u32 32),Z2358⟩,⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,(R Z1743 u100 100),Z2485⟩,⟨⟨(R u91 Z506 91),Z3627,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1198,(R Z4105 u100 100),Z1198,Z1198⟩,(R u7 Z1965 7),(R u53 Z2704 53)⟩,⟨⟨(R u70 Z670 70),Z3787,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1407 91),(R (R Z2164 u105 105) u122 122),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3306,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3943,Z895,Z895⟩,Z1621,Z2378⟩,⟨⟨(R u1 Z373 1),Z3483,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4026,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1800,Z2560⟩,⟨⟨Z555,Z3663,Z555,Z555⟩,⟨Z1270,Z4136,Z1270,Z1270⟩,(R u71 Z2000 71),(R u53 Z2757 53)⟩,⟨⟨(R u7 Z706 7),Z3832,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2262,Z2897⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3963,Z937,Z937⟩,Z1640,(R u63 Z2398 63)⟩,⟨⟨Z425,Z3524,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4049,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2606⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,⟨Z1306,Z4163,Z1306,Z1306⟩,Z2035,Z2793⟩,⟨⟨(R Z763 u32 32),Z3868,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1481,(R Z2301 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3984,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1696,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z459,Z3586,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨(R Z630 u69 69),Z3746,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2081 57),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z800 1),Z3902,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2337,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z3231 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z3926,Z870,Z870⟩,(R u91 Z1565 91),Z2362⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3434,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u53 Z1019 53),Z4010,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1747,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,⟨Z1207,(R Z4110 u100 100),Z1207,Z1207⟩,(R u7 Z1973 7),(R u53 Z2712 53)⟩,⟨⟨(R u70 Z677 70),Z3801,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1411 91),(R (R Z2168 u105 105) u122 122),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3310,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3947,Z902,Z902⟩,Z1625,Z2382⟩,⟨⟨(R u1 Z382 1),Z3500,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2566 u58 58)⟩,⟨⟨Z562,Z3671,Z562,Z562⟩,⟨Z1275,Z4141,Z1275,Z1275⟩,Z2005,(R u53 Z2761 53)⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,(R (R Z2271 u100 100) u107 107),Z2902⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3968,Z951,Z951⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨Z434,Z3547,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1901 u69 69) u117 117),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,(R Z1316 u89 89),Z2051,(R Z2800 u117 117)⟩,⟨⟨Z771,Z3876,Z771,Z771⟩,Z1490,(R u125 Z2316 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,(R Z3990 u32 32),Z979,Z979⟩,Z1705,Z2468⟩,⟨⟨Z468,Z3594,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨(R u6 Z638 6),Z3759,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2124,(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R u1 Z808 1),Z3906,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1522,Z2342,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472094 ok2472094)
