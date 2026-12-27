import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2470804 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 89464347790445215167578120) (lf 117657945423896) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12027736546106338197510) (lf 6778806339)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 119861129461846) (lf 12819226795) (lf 12819226795)) (lf 14966989007) (lf 16175145189)) (node (node (lf 1269787) (lf 3490139) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 122609976631447) (lf 17114718439)) (node (node (lf 10805829789) (lf 12214255621) (lf 10805829789) (lf 10805829789)) (lf 34638576148511) (lf 9298167940976811344076) (lf 1711436586065690684))) (node (node (node (lf 9740061023700435124228) (lf 3293455) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 14564237449) (lf 13134568224772871192612)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686381) (lf 126458870415456) (lf 16174686381) (lf 16174686381)) (lf 16174948559) (lf 130857723052202)) (node (node (lf 1286173) (lf 3506533) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 136903762043033) (lf 13577312605488510992464)) (node (node (lf 1351717) (lf 12080021511) (lf 1351717) (lf 1351717)) (lf 17114325175) (lf 52232909938767) (lf 14093884496544365527102))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 138550545711156) (lf 4094042157) (lf 4094042157)) (lf 119860593524939) (lf 61029808365639)) (node (node (lf 84022336846697872777953286) (lf 3178821) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532083) (lf 139654083887216) (lf 1532083) (lf 1532083)) (lf 6107586579) (lf 16175177901)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 12765696389844702937114) (lf 9445818464107210014928)) (node (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 17248526497) (lf 122610245099727) (lf 17249067261))) (node (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (lf 15906480325) (lf 62129454243941)) (node (node (lf 31338296188951) (lf 3342673) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608667668) (lf 8117540287063797563540) (lf 62129856897103)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (lf 16980091067) (lf 123709890978005) (lf 140754200363224)) (node (node (lf 12282355879) (lf 15302008932) (lf 12282355879) (lf 12282355879)) (lf 1613893) (lf 193520556818464) (lf 17248952545)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (lf 127008023109831) (lf 57731139264581)) (node (node (lf 1220629) (lf 3277107) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 15638241449)) (node (node (lf 32437673615379) (lf 3375457) (lf 32437673615379) (lf 32437673615379)) (lf 104465887019174) (lf 972895731106496662) (lf 17114718383)) (node (node (lf 15100813471) (lf 14630469637) (lf 15100813471) (lf 15100813471)) (lf 69823216672815) (lf 9298154428528259072156) (lf 139104127525053))) (node (node (node (lf 368657) (lf 3522835) (lf 368657) (lf 368657)) (node (lf 11745468587) (lf 138549740404776) (lf 11745468587) (lf 11745468587)) (lf 972891882010476680) (lf 128108474179749)) (node (node (lf 116558702772373) (lf 3359035) (lf 116558702772373) (lf 116558702772373)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 2214830101) (lf 3457383) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 16711885013) (lf 13577312605488242360368)) (node (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 69825364418639) (lf 141304358887615))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 100615985504407) (lf 3342661) (lf 100615985504407) (lf 100615985504407)) (lf 31339638579221) (lf 119861130461395) (lf 16980484301)) (node (node (lf 2214846491) (lf 3424627) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 122610379350171) (lf 9445818464106941382832)) (node (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 140750240579744) (lf 140202699612319) (lf 141304358904033))) (node (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 16644522042) (lf 3154468903) (lf 3154468903)) (lf 5436465227) (lf 1621353597059760168)) (node (node (lf 10330428896601853558792) (lf 3473749) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366241173652) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 121510733455565) (lf 140754200363224)) (node (node (lf 1035927981531660455) (lf 16107315312) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 55531042086981) (lf 123710025212121) (lf 3195139)))) (node (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (node (lf 97318121808009) (lf 139648178307096) (lf 97318121808009) (lf 97318121808009)) (lf 15637995717) (lf 55531981545509)) (node (node (lf 46732801122323) (lf 3473717) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 123159932829786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8781650092566125297862) (lf 16712016041)) (node (node (lf 10404368998033204142098) (lf 3490145) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 14564384981) (lf 1974385)) (node (node (lf 8264866511433774596240) (lf 16107044869) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11732696719070832476190) (lf 53332690034767) (lf 139104060407996))) (node (node (node (lf 630789) (lf 3277077) (lf 630789) (lf 630789)) (node (lf 12550791339) (lf 116560312827956) (lf 12550791339) (lf 12550791339)) (lf 1044953874766004360) (lf 127558718357668)) (node (node (lf 30238247673875) (lf 3522875) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 138553766936676) (lf 3691405331) (lf 3691405331)) (lf 5839167571) (lf 68727060930605)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665754) (lf 15101272217) (lf 132507192107217)) (node (node (lf 12148088997) (lf 15435874311) (lf 12148088997) (lf 12148088997)) (lf 140200551833775) (lf 123710025195727) (lf 140754603065534))) (node (node (node (lf 647199) (lf 3522845) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 126456051843126) (lf 15906218155) (lf 15906218155)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 100066162573463) (lf 3342663) (lf 100066162573463) (lf 100066162573463)) (lf 33538930286629) (lf 186922681647124) (lf 132507057823917)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 122610245066955) (lf 1007667)) (node (node (lf 10847144907794660253702) (lf 14228267092) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 4765294659) (lf 8265145767599913156766) (lf 141304224751841))) (node (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 119307280507029) (lf 3408215) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 52232641372183) (lf 17114734831)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 16980091061) (lf 139103053766813) (lf 8389615675)) (node (node (lf 31339370061863) (lf 16912621692) (lf 31339370061863) (lf 31339370061863)) (lf 15369609413) (lf 123709890896033) (lf 3260675)))) (node (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564253833) (lf 59930162274341)) (node (node (lf 46732801187861) (lf 3408183) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 16644784218) (lf 11879702697) (lf 11879702697)) (lf 12396644407632502292496) (lf 15906463915)) (node (node (lf 120409073901723) (lf 3375461) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 136904298930391) (lf 62129856913489)) (node (node (lf 1400999) (lf 139271) (lf 1400999) (lf 1400999)) (lf 12819325087) (lf 69825498701911) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 61029942616163)) (node (node (lf 47832447000599) (lf 3309887) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 6107619411) (lf 13429788193594314162220)) (node (node (lf 10805813397) (lf 3375473) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 1794139) (lf 141303419347177)) (node (node (lf 15369412773) (lf 17046683655) (lf 15369412773) (lf 15369412773)) (lf 17248542909) (lf 140202833862871) (lf 140203706269886))) (node (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 127558852591782)) (node (node (lf 1253401) (lf 3260747) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 119311307530389) (lf 139104127590573)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 999920078253867162) (lf 1666398938913718322)) (node (node (lf 15503532199) (lf 14630920282) (lf 15503532199) (lf 15503532199)) (lf 5033746499) (lf 9371950412022486253726) (lf 17249050849))) (node (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 7449731143) (lf 16712016103)) (node (node (lf 972865490711134356) (lf 3539287) (lf 972865490711134356) (lf 972865490711134356)) (lf 30239992635415) (lf 1540278906820018198) (lf 132507192058063)) (node (node (lf 53328528793625) (lf 1187845) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971869) (lf 139103322218701) (lf 2072701)) (node (node (lf 57728185999397) (lf 98966247473176) (lf 57728185999397) (lf 57728185999397)) (lf 1630279) (lf 9445746397716005126304) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 89464347826474012186542088) (lf 119856968712216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14430101703) (lf 6913024067)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 123159664394326) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 50029859676187) (lf 3539291) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835849238) (lf 122609976533143) (lf 16040911055)) (node (node (lf 123705863954589) (lf 12482723845) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 8265136760400524181660) (lf 208915598770236))) (node (node (node (lf 11342651529) (lf 3326223) (lf 11342651529) (lf 11342651529)) (node (lf 32438747504683) (lf 126455112319016) (lf 32438747504683) (lf 32438747504683)) (lf 15637979273) (lf 13134568226422339960868)) (node (node (lf 117110136316053) (lf 3178809) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686377) (lf 131956428636256) (lf 16174686377) (lf 16174686377)) (lf 132506252353743) (lf 15839346858)) (node (node (lf 2214830107) (lf 3359079) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 15101272277) (lf 13577312605488510992432)) (node (node (lf 29140078370853) (lf 12214255623) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 139650057355316) (lf 7315267629) (lf 7315267629)) (lf 1679437) (lf 61029808136231)) (node (node (lf 84023517438318590189256710) (lf 3195205) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 16913465468) (lf 1482805) (lf 1482805)) (lf 14430150867) (lf 16980484325)) (node (node (lf 14832607389) (lf 3506545) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 12765696388194831515674) (lf 9445818464107210014896)) (node (node (lf 1026919682631073957) (lf 12080021521) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 17248428193) (lf 140202699612375) (lf 141304358969585))) (node (node (node (lf 113261375897744) (lf 3309861) (lf 113261375897744) (lf 113261375897744)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 15906611405) (lf 57731273498665)) (node (node (lf 31338296188949) (lf 3375445) (lf 31338296188949) (lf 31338296188949)) (lf 103915996995749) (lf 990910679573217428) (lf 62129856897071)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 123709890977997) (lf 17181909224)) (node (node (lf 15503581351) (lf 15435874321) (lf 15503581351) (lf 15503581351)) (lf 46734412128323) (lf 1585320401457250336) (lf 9482770506747171700960)))) (node (node (node (node (lf 1161964988953313284) (lf 3227913) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (lf 126458200178887) (lf 57731139264549)) (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 16644751446) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 16712081641)) (node (node (lf 50031738740763) (lf 3408225) (lf 50031738740763) (lf 50031738740763)) (lf 104465887019158) (lf 999917878962077846) (lf 140203773452495)) (node (node (lf 10805813401) (lf 15033171973) (lf 10805813401) (lf 10805813401)) (lf 69823216672799) (lf 9298167940976408625308) (lf 140754468831452))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 12550774955) (lf 139649252048936) (lf 12550774955) (lf 12550774955)) (lf 1044949476048404616) (lf 130307497435301)) (node (node (lf 116560313385109) (lf 3391803) (lf 116560313385109) (lf 116560313385109)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 16175079633) (lf 62129722662989)) (node (node (lf 4093911069) (lf 3506535) (lf 4093911069) (lf 4093911069)) (lf 67624193450011) (lf 14564368537) (lf 13577312604388730732592)) (node (node (lf 10773132750418941878276) (lf 14630469639) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 140200551866551) (lf 69825364418591) (lf 141304358756543))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 118208171548823) (lf 3162439) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834789) (lf 1744981) (lf 16980484269)) (node (node (lf 2214846487) (lf 3473779) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 121510733439179) (lf 9445818463007429755056)) (node (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 1153025970829394080) (lf 140202699579599) (lf 17249067249))) (node (node (node (lf 401425) (lf 3375401) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 10330428900450345598984) (lf 3490133) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 99517749035156) (lf 1761367) (lf 69826438291503)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 139103053766869) (lf 140754200363224)) (node (node (lf 1384489) (lf 2031633) (lf 1384489) (lf 1384489)) (lf 11953868503918561476612) (lf 141302345490653) (lf 3219847)))) (node (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 15638077639) (lf 59930430971973)) (node (node (lf 29139004497941) (lf 3506485) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 125358956118106) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1712209) (lf 9150666052579048063144)) (node (node (lf 10404369013426501156891) (lf 3514795) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 136903762043093) (lf 62129856946281)) (node (node (lf 1368229) (lf 2031621) (lf 1368229) (lf 1368229)) (lf 11732696719070564040734) (lf 69825498701915) (lf 1153060608667254972))) (node (node (node (lf 368669) (lf 3162391) (lf 368669) (lf 368669)) (node (lf 1433771) (lf 117659824472116) (lf 1433771) (lf 1433771)) (lf 1663051) (lf 129757741613220)) (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 139653278580836) (lf 3959840787) (lf 3959840787)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550600218) (lf 136904298930329) (lf 132507192107185)) (node (node (lf 15369314469) (lf 16107044871) (lf 15369314469) (lf 15369314469)) (lf 140200551833759) (lf 140202833862875) (lf 140754602934462))) (node (node (node (lf 647215) (lf 3440927) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 13758980293) (lf 130857454854342)) (node (node (lf 117658348617879) (lf 3162443) (lf 117658348617879) (lf 117658348617879)) (lf 33538930286613) (lf 1531270608053633044) (lf 139104396091597)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 122610245001371) (lf 811091)) (node (node (lf 10847144912193109417990) (lf 14362001425) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5033730115) (lf 9371954918371161194654) (lf 17249050873))) (node (node (node (lf 1450129) (lf 3522857) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 123159530176596) (lf 7449600047) (lf 7449600047)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 119307817394327) (lf 3424599) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930775) (lf 1540282755446358086) (lf 16175194319)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091053) (lf 123709890928845) (lf 8523833435)) (node (node (lf 26940786663433) (lf 17046683665) (lf 26940786663433) (lf 26940786663433)) (lf 15369674949) (lf 9445746397716005191888) (lf 3285391)))) (node (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 117659019165736) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564335813) (lf 13134568226422340206660)) (node (node (lf 83417800140907063963435012) (lf 3424567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 138553095848026) (lf 132503030849705) (lf 132503030849705)) (lf 12396716465226540220432) (lf 16040681643)) (node (node (lf 102265185861787) (lf 3391845) (lf 102265185861787) (lf 102265185861787)) (lf 1405154423445291032) (lf 123709622509721) (lf 62129856913457)) (node (node (lf 1466535) (lf 1187847) (lf 1466535) (lf 1466535)) (lf 17114325179) (lf 53332690001951) (lf 1720444884832075870))) (node (node (node (lf 1286289) (lf 3375385) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 126455917625396) (lf 3020251173) (lf 3020251173)) (lf 13893214411) (lf 61029942616135)) (node (node (lf 47830836371475) (lf 3326271) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482931) (lf 139653412798566) (lf 1482931) (lf 1482931)) (lf 5839151171) (lf 16175177957)) (node (node (lf 12684894365) (lf 3408241) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 52232909905947) (lf 132507057856689)) (node (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 17248542881) (lf 123710025162911) (lf 141304359002361))) (node (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 3342667) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 121510330785941) (lf 9298240007367613317292)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (lf 12685107381) (lf 999920078253801626) (lf 1728691)) (node (node (lf 100617059377319) (lf 15033171985) (lf 100617059377319) (lf 100617059377319)) (lf 5570617411) (lf 1843297) (lf 141303956250849))) (node (node (node (lf 3422724115) (lf 3260715) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 16644735060) (lf 12819243183) (lf 12819243183)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 972861642219094152) (lf 3359067) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638307581975) (lf 1540282755446259734) (lf 132507192058031)) (node (node (lf 53328528777241) (lf 10200743941) (lf 53328528777241) (lf 53328528777241)) (lf 9298010295745849426076) (lf 139103322218653) (lf 208915598884972)) (node (node (lf 57728186064937) (lf 100065759117336) (lf 57728186064937) (lf 57728186064937)) (lf 56630687883331) (lf 9445746397715736690848) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 89464347826477860678582280) (lf 123155503644696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15503843527) (lf 1594330349893869634)) (node (node (lf 3422773267) (lf 3244337) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 16712016101)) (node (node (lf 32437539397651) (lf 3318163) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 999917878962176198) (lf 16040911023)) (node (node (lf 10805829785) (lf 14227767301) (lf 10805829785) (lf 10805829785)) (lf 69823216705583) (lf 9298167940976811344028) (lf 141304224653533))) (node (node (node (lf 92369178460297) (lf 3358995) (lf 92369178460297) (lf 92369178460297)) (node (lf 1342104577880981547) (lf 131952670539816) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15638143185) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 3211577) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 16644833376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15101206733) (lf 15973564586)) (node (node (lf 1946378261) (lf 3408231) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 136904298930389) (lf 111225344864161882050265136)) (node (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 17114325151) (lf 69825364451407) (lf 14093884496544365527102))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 102266795671606) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 13208364209916567371846)) (node (node (lf 84023517546404981246148614) (lf 3227973) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286643) (lf 17047683198) (lf 33538930286643) (lf 33538930286643)) (lf 14698586323) (lf 15906676941)) (node (node (lf 8117414157133615939732) (lf 3359091) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 104576584825607806998102042) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 104466222547104) (lf 122610245099679) (lf 141304358969569))) (node (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 8707854109071898132676) (lf 62129454243881)) (node (node (lf 84626873552489231146975240) (lf 3391829) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103915996881045) (lf 972894631594852500) (lf 69826572574799)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 139103322218715) (lf 17181909208)) (node (node (lf 15503646887) (lf 15436226662) (lf 15503646887) (lf 15503646887)) (lf 55530505150531) (lf 1585320401457250336) (lf 3162371)))) (node (node (node (node (lf 73733) (lf 3178765) (lf 73733) (lf 73733)) (node (lf 128104447402149) (lf 16644243480) (lf 128104447402149) (lf 128104447402149)) (lf 14027382981) (lf 59930162520133)) (node (node (lf 46730922074131) (lf 3391797) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 50031738707987) (lf 3440993) (lf 50031738707987) (lf 50031738707987)) (lf 100617260679318) (lf 999917328870719638) (lf 140203773452463)) (node (node (lf 15100813469) (lf 15301640197) (lf 15100813469) (lf 15100813469)) (lf 11732412989545260630046) (lf 1826911) (lf 140754468831420))) (node (node (node (lf 237573) (lf 3195157) (lf 237573) (lf 237573)) (node (lf 1417387) (lf 100067638165556) (lf 1417387) (lf 1417387)) (lf 1044953874094915720) (lf 129757943210180)) (node (node (lf 116560313417877) (lf 3440955) (lf 116560313417877) (lf 116560313417877)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 8855446076609906966672) (lf 62129722662957)) (node (node (lf 4093878293) (lf 3539303) (lf 4093878293) (lf 4093878293)) (lf 32439015923739) (lf 136903762026649) (lf 132507192107241)) (node (node (lf 10773348923201055662084) (lf 15033171975) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551866543) (lf 105784551419033653416149022) (lf 140203773386943))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 123157516910646) (lf 11611234469) (lf 11611234469)) (lf 7315529805) (lf 13208364209366475784230)) (node (node (lf 118209782161559) (lf 3211591) (lf 118209782161559) (lf 118209782161559)) (lf 33538661834773) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 4228128799) (lf 3506547) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 121510733439131) (lf 1007715)) (node (node (lf 56628540203047) (lf 12483436602) (lf 56628540203047) (lf 56628540203047)) (lf 140750240481440) (lf 140202699579551) (lf 17249067233))) (node (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 10330428900450345582600) (lf 3539285) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846776247694688404) (lf 52232641470535) (lf 13503521126143398363182)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 12685058221) (lf 121510733455517) (lf 8523849851)) (node (node (lf 26940786663461) (lf 2031761) (lf 26940786663461) (lf 26940786663461)) (lf 11953940561512599404548) (lf 123710025113761) (lf 3227907)))) (node (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 100066832859176) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027382921) (lf 59930430971941)) (node (node (lf 46731190542357) (lf 3522869) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (lf 62128917192783) (lf 16040960203)) (node (node (lf 120407194837147) (lf 3195235) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 119311441764505) (lf 62129856946257)) (node (node (lf 1400997) (lf 16912449541) (lf 1400997) (lf 1400997)) (lf 12819325111) (lf 53332690034719) (lf 2089087))) (node (node (node (lf 630813) (lf 3211543) (lf 630813) (lf 630813)) (node (lf 12550791339) (lf 119858847760436) (lf 12550791339) (lf 12550791339)) (lf 50032947060803) (lf 1062977070777794724)) (node (node (lf 30238650343447) (lf 3162431) (lf 30238650343447) (lf 30238650343447)) (node (lf 11289668611578937106450) (lf 131956831289446) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 94905178115550791936065562) (lf 16711884953) (lf 141303419363561)) (node (node (lf 12148121765) (lf 2031623) (lf 12148121765) (lf 12148121765)) (lf 9371806279240076607646) (lf 123710025195679) (lf 1153061708313116862))) (node (node (node (lf 9961593105864873607174) (lf 3490079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 16644489270) (lf 12685025453) (lf 12685025453)) (lf 14832738507) (lf 130857454854310)) (node (node (lf 117659959230615) (lf 3195211) (lf 117659959230615) (lf 117659959230615)) (lf 31339638464533) (lf 1531270608053633044) (lf 139104396091565)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 120410684874907) (lf 811059)) (node (node (lf 11745435815) (lf 14362484822) (lf 11745435815) (lf 11745435815)) (lf 5570601027) (lf 9371954918371161129118) (lf 141304224686305))) (node (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 125358553464916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7449731147) (lf 16175145191)) (node (node (lf 720660063086346376) (lf 3473751) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772698647) (lf 12617996332616565440534) (lf 16175194287)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 16980091037) (lf 139103322218709) (lf 8523833403)) (node (node (lf 31339370061861) (lf 17046839422) (lf 31339370061861) (lf 31339370061861)) (lf 125908377247941) (lf 8302034753247350751392) (lf 3293443)))) (node (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957384) (lf 119858042454056) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15638077637) (lf 13134568226422340206628)) (node (node (lf 83418980732527781374738436) (lf 3473719) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 139652607492186) (lf 16174686383) (lf 16174686383)) (lf 14027448525) (lf 15973843146)) (node (node (lf 119857371906203) (lf 3424613) (lf 119857371906203) (lf 119857371906203)) (lf 1405154423445192728) (lf 16711885015) (lf 62129856716849)) (node (node (lf 1466539) (lf 10200743943) (lf 1466539) (lf 1466539)) (lf 12819292335) (lf 69825498701903) (lf 1720444884832075838))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 131953475846196) (lf 7315234859) (lf 7315234859)) (lf 14698520779) (lf 61029942616103)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 16644964464) (lf 12550856883) (lf 12550856883)) (lf 5839151123) (lf 16980517101)) (node (node (lf 14832378013) (lf 3441009) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 12765696389844703002698) (lf 141303419347121)) (node (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 12685025441) (lf 140202833862863) (lf 141304359002353))) (node (node (node (lf 1433759) (lf 3293473) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 31337759301653) (lf 3178833) (lf 31337759301653) (lf 31337759301653)) (lf 11363446580124630417428) (lf 121510330671253) (lf 1957999)) (node (node (lf 86441664369572614550798358) (lf 3416479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107373) (lf 990912328639266970) (lf 1720498)) (node (node (lf 127005338443943) (lf 15033573472) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 193520556818512) (lf 17249018097))) (node (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 14027448523) (lf 15638257833)) (node (node (lf 972865490711134344) (lf 3391835) (lf 972865490711134344) (lf 972865490711134344)) (lf 11437260579666835947558) (lf 12617996332616565440534) (lf 140203907735759)) (node (node (lf 10625473221738958618640) (lf 11274616837) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564735) (lf 139103053717709) (lf 1711436586065690684)) (node (node (lf 89462576903014139050622984) (lf 102264782405656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687948871) (lf 9445746396616225063072) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 548871) (lf 548871)) (node (lf 89464347826477860678565896) (lf 125354526933016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503909063) (lf 1876069)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 126458199326806) (lf 16040452263) (lf 16040452263)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841239) (lf 999917878962176150) (lf 17114718415)) (node (node (lf 123705863954585) (lf 14362001413) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 9298167940976811278492) (lf 141304224522429))) (node (node (node (lf 237585) (lf 3391763) (lf 237585) (lf 237585)) (node (lf 163830319906859) (lf 16644374568) (lf 163830319906859) (lf 163830319906859)) (lf 1044953874766020804) (lf 130307766132901)) (node (node (lf 98966516727957) (lf 3227961) (lf 98966516727957) (lf 98966516727957)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (lf 16174948557) (lf 1941613)) (node (node (lf 4093878299) (lf 3424615) (lf 4093878299) (lf 4093878299)) (lf 33539064422427) (lf 123709622493337) (lf 13577312605488510795824)) (node (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 69825364451359) (lf 141304358887647))) (node (node (node (lf 112161730035856) (lf 3162395) (lf 112161730035856) (lf 112161730035856)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 84023517546408279781031942) (lf 3293509) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638579237) (lf 139654889193596) (lf 31339638579237) (lf 31339638579237)) (lf 14698602707) (lf 15906676909)) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 122610379350219) (lf 9445818464107209818288)) (node (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 140750240579760) (lf 140202699612367) (lf 17249067257))) (node (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 1695823) (lf 62129454227497)) (node (node (lf 10330428900450345598996) (lf 3424597) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366241173668) (lf 990909030104334484) (lf 69826572574767)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 123709890977949) (lf 16712007896)) (node (node (lf 127005875364007) (lf 16107044881) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021443) (lf 193520556703776) (lf 3187075)))) (node (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (node (lf 128104984289447) (lf 138548666662936) (lf 128104984289447) (lf 128104984289447)) (lf 14564253893) (lf 59930162520101)) (node (node (lf 46731190509587) (lf 3424565) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672361) (lf 139652339056726) (lf 62125695672361) (lf 62125695672361)) (lf 16040845519) (lf 16175145129)) (node (node (lf 10404224882845128286226) (lf 3473761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 123709622509781) (lf 9372026984762097385646)) (node (node (lf 15100813465) (lf 15435874309) (lf 15100813465) (lf 15100813465)) (lf 11732696719070832541742) (lf 53332690034775) (lf 140754468700348))) (node (node (node (lf 368645) (lf 3227925) (lf 368645) (lf 368645)) (node (lf 12550774955) (lf 102266661453876) (lf 12550774955) (lf 12550774955)) (lf 1044953874766020744) (lf 129757943210148)) (node (node (lf 1237015) (lf 3506491) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 16644866148) (lf 3959873587) (lf 3959873587)) (lf 1728595) (lf 68727060930637)) (node (node (lf 10478020867438799962132) (lf 3178857) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94905178124558541550665770) (lf 16711950553) (lf 141303419363565)) (node (node (lf 11611218085) (lf 15301640199) (lf 11611218085) (lf 11611218085)) (lf 140200551866527) (lf 123710025195735) (lf 140754603065566))) (node (node (node (lf 647175) (lf 3440925) (lf 647175) (lf 647175)) (node (lf 12684992683) (lf 125356540198966) (lf 12684992683) (lf 12684992683)) (lf 7315497029) (lf 131407277777063)) (node (node (lf 118209782210711) (lf 3227975) (lf 118209782210711) (lf 118209782210711)) (lf 29140480991253) (lf 186922681647172) (lf 132507057823949)) (node (node (lf 6375612447) (lf 3539315) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 121510733373595) (lf 1007699)) (node (node (lf 10846928735012546469894) (lf 14227767313) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140750106263712) (lf 9371954918371161194702) (lf 141304224751857))) (node (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 15638257893)) (node (node (lf 84122774184073) (lf 3359063) (lf 84122774184073) (lf 84122774184073)) (lf 103366241058964) (lf 47834326425623) (lf 16175194343)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 12685058205) (lf 139103053766861) (lf 8389615707)) (node (node (lf 31338833174565) (lf 16912449553) (lf 31338833174565) (lf 31338833174565)) (lf 14295867589) (lf 141302345490593) (lf 3252619)))) (node (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 102265856147496) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15638143175) (lf 57731139018789)) (node (node (lf 46732801155093) (lf 3359031) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192781) (lf 16040960171)) (node (node (lf 120409073885339) (lf 3309923) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 15101272279) (lf 62129856946225)) (node (node (lf 1466533) (lf 17046683653) (lf 1466533) (lf 1466533)) (lf 12819325103) (lf 53332690001999) (lf 69827243532351))) (node (node (node (lf 630829) (lf 3227927) (lf 630829) (lf 630829)) (node (lf 1532075) (lf 123157382692916) (lf 1532075) (lf 1532075)) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 16644882534) (lf 12282405043) (lf 12282405043)) (lf 5704933395) (lf 13429734148748914294828)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (lf 94905178124557991190806554) (lf 9150593986187843240088) (lf 132507192074417)) (node (node (lf 15369347237) (lf 16912449543) (lf 15369347237) (lf 15369347237)) (lf 12819341473) (lf 123710025162959) (lf 1153061708313116862))) (node (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 117659959279767) (lf 3244363) (lf 117659959279767) (lf 117659959279767)) (lf 93089501971846011145191444) (lf 186922681532436) (lf 139104127590605)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 999920078253867210) (lf 679987)) (node (node (lf 12282306727) (lf 14630469649) (lf 12282306727) (lf 12282306727)) (lf 6644342851) (lf 9371954918370892693662) (lf 17249050865))) (node (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 1540282755446358038) (lf 140203907735783)) (node (node (lf 53328528793629) (lf 139269) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971885) (lf 123709890928797) (lf 8255135803)) (node (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (lf 125358554316997) (lf 9445746397716005191840) (lf 3326211)))) (node (node (node (node (lf 9739988966106397196292) (lf 3260687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881915941000) (lf 123156577386536) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15638143173) (lf 13134550210374361710628)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686313) (lf 125359358771296) (lf 11879686313) (lf 11879686313)) (lf 15101206735) (lf 15973843114)) (node (node (lf 119859250970779) (lf 3457381) (lf 119859250970779) (lf 119859250970779)) (lf 1531963) (lf 14564384921) (lf 62129722695761)) (node (node (lf 97867944738980) (lf 11274616839) (lf 97867944738980) (lf 97867944738980)) (lf 12819292319) (lf 69825498701855) (lf 1720444884831944766))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 16644472884) (lf 3288703013) (lf 3288703013)) (lf 14698537163) (lf 57731273252903)) (node (node (lf 47832447049751) (lf 3547567) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499315) (lf 138554572243056) (lf 1499315) (lf 1499315)) (lf 6107586627) (lf 16175177933)) (node (node (lf 12684861589) (lf 3457393) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 12765696389844703002650) (lf 132507057660081)) (node (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 17248526513) (lf 140202833862815) (lf 141304359002337))) (node (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738501) (lf 1908841)) (node (node (lf 18143619768329) (lf 3211601) (lf 18143619768329) (lf 18143619768329)) (lf 11363464594523139899412) (lf 990910679573217476) (lf 69826572574823)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (lf 12685107357) (lf 999919527894007962) (lf 141303956185305)) (node (node (lf 127005875314855) (lf 15301640209) (lf 127005875314855) (lf 127005875314855)) (lf 6644392003) (lf 1585320401457250336) (lf 17249018081))) (node (node (node (lf 1812127763) (lf 3522863) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 972865490711117960) (lf 3440987) (lf 972865490711117960) (lf 972865490711117960)) (lf 11437260579666835947542) (lf 122610110881943) (lf 140203907735727)) (node (node (lf 10625756950164884652048) (lf 12080021509) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638576148527) (lf 139103053717661) (lf 208915598884924)) (node (node (lf 89464347826477860678582308) (lf 116558433779736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12027664488512300269574) (lf 6913040483) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2470804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ac4b681fd0406197c3ce871b0ec61f744c84b33977a25fc4bc8013001e2f24435886d100a1fec44b88e505fa1d5c15784d31306261459d85cb16662b925e4c011001a080c32f8bc78f8e1d8a5e2cbc50cbe19944c8851d0fba1d825e2c0130022003c006820310d621b440287fb112e248c47282fd0eaa1d5c32484d307f226142898bc3898614225e0c65f0cca26443e18bbf8a3a1d825dec011001e0aa416e82fd17772bac4454bb987362b925dbc91b0c8e2ed63fd892497671a443b34bb18d221d825d7c58d0a0d2eb615b830a97570a8c1e7465192f219442e587b78b9a018a328c9790a1a10243288063074a1eda5d3c6dd0ca92e7e2628b9e844b02bc11280b9174d2ea637887ae974f26040e28ba5857e0c325d1c7d317431a443b14b9f8ac215625cec6eb00a92e6e40188949733197c5c04b9786e6011a112c987044a25f44c98b958d222e025c9c80111d52e463e98764971f187c5c6c4d31717247c4a088e896fb1f1c3e98b7c97130b745c3c8eb170b244c4494b8392ba23925c0c51d0ecd2dce594889096bb25a44b34b5b90f6044216bc5ff0c3d08960e280e1015e089416b865f16b602e44c0899316e62d725bec9970eda26525b9c30d0ec60af43e989830ee226525aec1c516ba260c15e830c96bb2dcc445880511522d544bf82ab061e0df45be486792a2219a5adc2d70cbe08940e280e102a202bc0168977000225d44c3899316b626040638b55106a20dc4bf87eb0fde212440e810f02220aac5bc8777111620144548b5d00aa09bc5bec32f069e26545bac7d30ec52d764c081c516f92d6e0e2899303962d6a1d4c6ef0ca90b5e11281c501c20544057802d12ee0044007800d000225d45ae80b91302264c5aa897f05ae081c435886d100a1fec4b3888d16e6260c08782bd0752212418884670fd60df41d5881b132e0154138879d0ea20b725b9cb5516f225fa16bc981038a00b44bb800112ea098c16b8b7d00aa206c3f58849021e1ddc08842d7838a26045ba826316aa25fc0168977000225d45be805510361fac424810f05562dcc16b832f16ff20144544b7d88ce2dea1d4c2bd07520c425bdc979061e0e7c1ce8062875325e41d483a700c52dae3e0878a96bb08940e280e102a202bc0168011001a00044ba8b5d1302031c41a88370fd61fbc424881d021e04443bb899316aa25fc5bc888d0ff621b45b5820696f30aac5bbc011001e0b725b5c1c516aa25fc155897712ea098c02a8b7305ae20145b58b7586fa0c3a5b9c28b02ea0d241a789950fa60f3a5b5c28b02ea22a44b3832f06922dac1e74b71880e2d7a5b7c68116db0fcc2184b6b8f8e1f744cb89910dca1e725aec1c516b92da6361878c96cf14a43b04b6387fa13cc23d864496af23cc4a9896c919f1f743b145a1880e1962196c81d064f2544467422582a209a41128327065a071407080af005e00b44bb800112ea2d5c0888b6313022d9c4c38b6905ae201447785a116cb01545b2881a8b4312e42d083fd09e50b5e008800f11160b5c5aa897e96d309a4017897503a62d944324b6784d200bc000897509d6031c41a8b658fd621dc1134b63838a02e45aec1cb16ba264a5b0c4b309a52d7e26185110a112d764c38b5b969e263a5acc371079d2d5e134802f10f721343f9887b044d2d5615b830c96a71f6c3b04b5186e21e325a7c4070cf2196256ac4070cf2147456a4225805e00b4000810f044a21345a6c93510f52d2e155834f05b12d2630184bb0eb12d1e4b48922968b17fc30e4b438d5e1ac401c4b3588aa2cd259dc4c30a26141a246c48d16752d06386848d00c52cfe11b86a4967b1bbc3524b3b8512018a59cc7c30f5d2cde4b4886a966b115c3c54b33875e0eb40314b31817e02f456f4b2f940a025c51b4929928224a2596c08909a12cae1a081710ab12c0611b8b0096531ffc48f4b2781720bfa592c1cb05f92c8e5028b218172025c27b84d1163f2c344774b1d88c61a7258dc7c10f1d2c6634b87a70f192c5e2e485c700c52c563fd888d05b52c4e3f5809116231fa40054b0f81221342586c80511c52bbe00581a915dd2c0e2b7804696032c0c58589dd16022aa45878aff0d4a1a7c5818b05154e1dbc548843f00c60eb45864b0f96022aa458183af161b0b041a34b0586d62ba2580cb0313ba1db43b98aa715222c145808b0b85820d12580c76d154e0dac5804b058d462ba41b58571068a1d6c2ae4b0393ba2c1409a8b0302322c2457f8aa90eda2c045538ae90d452c2634f86a504ba115c0234b0396062c12583c51f0a112c1655282c113ba0cfc0b48b050d3e1a9422b8b07022e10fc023806304b60a140cf4b07952204743b9876f026e2aa455387bb0f1d2c160b489dd0512018c383848915521a8c3b68773154e2a4408b8ae896072a443b78361154d2c064ee876d0ee62a9c5488369087a011a57fc7090e0e018a57ec81b15f700e457cc7eb101d2bde3f3809115eb1f940054af381322bc60058aef80721f944aa880c95db25543f24aeb92d2225a574c6cb0d92011a573c43f0b8e155a572c2b906b60d02571c3830f392b86203850495bf073456ec00b00aa1fa44ab881a95b71fac56cc81b00a92b5e3fe895e95ab10bc216845909592b4e0ec865895a303342844acf83be1962566c1b105d52b2e05184e495932abc55b86611579) (q (ReplayFast.packedGroup 6 0x894057899300060df41918bad12fe00c418c897d178a263c5d087df0f8e1f744c589971322164c36f85e10bbf1e6c107cb5d121100c6008800f001a03b41708be31079000e4c9802d02a200044ba82f505e2031c41a87eb1092044408788370fde207446a8987044a02bc0098011001e2de44bb87650a32144c4c589850966135c47188e511d620143fd880111f6242c4498003132e0e845d6830b061e25fc153831905be1d8c4be8349041e0f1a001c0310006164c29e85df183f11a421b4c1d850a018a4bbc97712ea1f7c3e387dd1316265c4c885930bc2242440289670f421b943738054981f23ac3bf880112c52c36586896696f3004c007800d01da20f441f87fb0ffa2234472890d16f225fc5d68c0f0eca144c26b8984981f0e843ef89971316164c2f0481b87f2191217ac987044a05444c082f505e60bec40d8c0f13253066237879a981f003c00680ed10821ffc4388bf98ec62f9e008800d0cbe1a445f3481b9036264a5f1c95d1119206e0168977001e003400089750fbe1f1c4c5899707120e0c08788490fd6206c02a859d17c6259c402883b01d90bd617a8bf9132614746074bf985ea089408080af17f20c5c4be8ba11325246e4ae891a97f3003c00680ed1076201444b82fd05520abc4bf898317f22ee44cb4c178daa011a17ac22502a2003c0068c1705ea03b441d880512ce30744c58c19005a25dc00089750f3e1e742ce859304e22b5260ec7df1325306e5a78766982f08940578c171833265c3e389929087244c4214c178026003c5fc831712fa264c3ef87d30fba262c4ca8991182e261426b88e311ca239c40287fb0ffa259c485895f0f3a179c38a877a982f144c5d94bf98026003c00680ed107620f440287fb112e259c4728bf8982b1a2c3b04c1385fa1d543264c1187de137a607c761169f07145a78c0e908f25544234c0f931e1a440e5897c981b072c4c74c0b8f3e11ec3ce4bf98f3e0bf42c687571326134c59d898495ab0154088881b05ef255c4244225820202bc070822505ee02e44c08ad512f325e41d0839517ef265c3ba898292f325e44ca877117d6260a4bcc97917de260c3ba8777132e26243e087b10f661c2458b4bef857a2fe256ac98117ee262c56a837d07420e544cb89830b32264c5f789950f3e259c402886b1116238c48c8c0118132f943b28c078a522612600c39513061f741dc8991002200345a58be512fe261415b8b5505ce30044be8203180b197c601c5290ecd300600881df037e263c4c68bff8d5219845a24bef8022003c5ff897f05560b745f7888a97ff0dc415b8b5517fb064c1734bfb911e1ff44af877e97f30d841a04bf793262fd63ef8bc897e713cc23c879a97e31b943cd4bef900a259c3cf4bed85460f325f5c2bd06152fa6292876497cf080c4be4be58026003c57f4bc98a5e1d925cec7070f5d2bfe25884d286571ffc43842f782ea0404057898705ee2bfc1be832b13062e744cb876d132a0d845dec23706852bfe17b8987044a03840ba8101015e25e45de8aff132e1dd43b9898313120e641cb84c700c62f062e0843f0abd2bfe4bc839b07460e944c180630ee2172c4ca87c115fe1eba5decb9d132e1dd43b68983132a2b941b0897f06822ef415e8980973b2e744c487770ede260c4ca83610f820d0c3d98b190f61194636c804685ef19441be8987015e264c17b8ad597a2260217bc37d044a03840a8810101b202bc4bc802f005a25dc008800f001a00044ba82f71782263c5e4899707060e244c1810f15ca211c424897f0fce1fac16e88571102206c445888d02fe015440287fb0bb6119c2ce896710da2f8c5ef897d004a07f4149871115a92f8e3ee879b0dca26425e4c175173a26245f0897d0f8e2f243b2886d0a261fec4c288e516c12f863e38bdf8cf61d8a5e0c37d020200b44bb8011001e00044ba8bc1132e0e0c1c48983021e211c42487e70fd6215c40d817f00aa1ba42ce8ae512fe0b744458bdd900a259c3cd4bc182ea1f1c5ce8989174225f43e38011001a1d945e08513040626144398b61100623b25edc84912ae20d25ecc58d0f352f5e2be878a973b25e42e1817315fe1ee259bc95d12b52cce3ef87608ca3261c4c9822501c2054408080af005a00044ba8b331302031c4198835106e1f9c3f587ef10ae2204424881d021e1944088471b8a261d9a328c02f005a25dc008800f001a2e744be8b37131e05fc32889970b262f5c4bf82ab05ba222c44688050ff6259c43687a503fa080c38d826705252f5e0f28b548ca31f1c1d0830b061e1d6c0f38650966f25f406c802f12ee0044007800d17a6265c59b898b0b262f544bf82ab05ba222c44688050ff6259c43687a503fa1b7c375829297ab0adc5aa8bad03260b9c175836f077202a45e5c5130ec92cde28c8011001a1d9c3b2865f1796080c59b896697a70e845e8c2bf06152e765ce898f178b077c5d24b9d805a25dc008800f12ea2f144cb817f0b262f444bf82ab05ba222c40289670f4a1ba45ce4bd183ae2d525b0c013001e2d825e5c7db0f3a1b7c4c84bc582ea1f1c1d0830f079a083c3b14b998a261d82599cb9512fa2f144c78b33132e2f2c17e87550eae2e640098011001e0034101886d0ff6239448d84d30c3e26144c68513179f19b43b34bcd8b1a1e7a5e5c011001a225c44d88050ffa) (ReplayFast.packedGroup 6 0x2f5e0c982ea8da713142ac42258fae08945cb86d317ad08963c7878d0afe089263cc76d0efe2564402896715c531de16f8c7586920f3a41ac4a9106931ce0ef821c972f0dd45cb4c7188ba11643164c6f83c61952635cc6b0af21b5c3c54c6b8ca231aa636c18d0af617da635c78b0f1a15ec5cb4c69966a1102633c665080e2ada632c51d0a5e2a0a631c45f07ed3186038807513aa277428c85fa98bf316c36b86d918bd1b5662d86d50da6317e581804718bb0dd43c74c5b8f161e341b98b0298b3164c54c4b038ae22c0a62bc6fd09421d2262ac3a10f65314e29885fa98a30dc41744c4f880a194a5e1c515178531362db85f298971fec48585e09893075410d4c4783ae0c32622c75b0615310e2db8c418806142a61cc18f01f930de353862c986b071432e4c0183ca0c325dbc58f0bc12df620884e496f70fcc274498187061fba48fc259008d1ffe0e286548003264c001897b167200045be89928003264c0008c3885af0e84185400185ae264c00080af0022003c5bd87d30f8e1f744ca899713222edc4c08bc513060aac1a782df11221ffc48f8c00976f0c4c5db897c90671dec17acb5d12b1031629087668003264c5bd80010fbe1f1c3ee898b132e26442cc82f48003264c16b8b7b000600044ba8c35018a0c6c4198955114530d63ee89910f8e265c1798679180230dc4c74c018cbe1a1433c8c3496f7000c4bd8b4f8a6a1d9a16bc99305ae30e259cc5350ec925e63788b3885af264c16b8c01000625ec3e387dd132e264429a85990ece0bd632f86850cf226344bc898e85af264c5bd897f000625ec05789870a421d9c32f8011001e1a1433c82f5131a263c0e28b4f05ae260448f830d0ffe0a9c44882dc987f25a448c4c3d96ae13ca61dc95311e52dee5bd8c398eca000c29a897a98372c7c2794be792d223ba5bdcb7b000625ec05787df0f8e262c4cb85990a6a1d9c60d898117662f9c4be4c0d961a1e6a5f3c679181a0bd25bdc987000625ec29087650ece02bc3e987c70fba26544cb899116f60df45d6898105f60bd25dbc65f0d0e19ec61c898d131e0bec2ff86df176e0b5a17ac65f0d0a19e417a8be6986b30d44c74c398cbe1a1c33d898d131e0b5c61bc6df123e1e743ff896e85eb263c17a898c986b0b5c4c64c2180aa0e3460cc81f126a22da607c6bd0f15000e001899298131aec3174c079066255442b4bf988da30625fbc013001e135a5eac2b906b60b9a483c2a3078921c628885069047241c3fcc0550ff2208a001c0af17aa02e44c0800316fa21c44bf8bf9130221c44bf8b7d0ea23022438cbad178a0e845fb4003815e2f5405c8981000603844388c2097fb0df43f7487197fa21c44bf87d3178a26544c1834f181e301a438cbad06fa1f7c3e3898b10e2265a5fec7670cbe2ff44bf831912fa1f7c3e387dd0cf61a1c4c589971322263c4c6859912f31b7c16b89790f352ff65d68b5517d70adc454c3b917f9000e0578bd50172260400188a917d625fc5e2898305563026008800f05ba224c40088eb18112fae5ea80b9130202bc00188a901b22faa617c4b90b1e14fa454c8a918031f7c4c548a993021f4c3e38bc5132a265c4c18599115225fc5d68b5506fa07143f78967100a21ac44588e312323002454c01105560d3c5a5888b111e20143fe88a912ce257c19a879b0efa088436e86a70d3d306e32f87c7132e00440068bad16aa0adc1be83b9038a1e7c1738967041a20144be886b04052f564c38c2f130e02bc60d851d0ece0364348897d062e0c644c08bd512fd306e4c3851d0eca261c28e8c3506fa261c05780130022003c00687d30fba26544c88c1b130a135c47288e70ff61ff441e886d12be03b43bf877b02ea0d24354898d0ece0f1432f86870516081c4be4c1b8fba26443e389971676130c284848b0b1a101c60d898e986b261c05787d30f8e1f744ca8997132214745bdc013001e2dec4c284d711ce1ff44af877b0d522634609c6850ecd2dee59d8b5f0b1a122c203898f0dbe1e7c4b3896d100a1ff4435889b124e2dec609898085eb0bd416b4c338d9e011a439c3710f1d200e401887298371b7c3cd8967100a21ac5bd898118362f9c3b34b7b96f61d9c0e28be698272d7c1fc8c1b182530c6374879a90df254c437497996ba2462001c0af0202000c61880b912f22602618c9930006261c617cb7d185b14743b240038006264a16bc01300220b5a615c3f30c59305e369874a906b1b3c3a542258da6305a018c3a11759000e112800301722604057883506fa2eb44bf8bc50616260c1538c2b064630840184c2b8022003c3e98995069e2fec16f497795ae223a41ac0030172260411280af106a25dc4cb87c71841303e6078be498532b5c4734977815e089400180b9130220d44bb8c20984f1b7c612c5ff0c89308e2ff8648984303645f5897f17f30c645d0897c97d70adc5aa876503260b9c175836f0a5202a24bbc7df131621c62cc879f12ce210640289090bc120ee2ff86df0cc2191a41ac00d001e03b442087ff10e220ec4028967106a25dc4bf8031107a1fec4468011178a260c19282dc978b0e545f54b7983be19524bbcb55038a2fe2424c2bd07560d0241ac7df0f8e262c4cb87ef8b321e7a17ac91b10d900b62038652800700b40a8800112ea0bd417880c7106a1fac4248111021e))) (q (ReplayFast.packedGroup 6 0x27d42cc84f307f235b60c986589ad7064c32a4d699ace00ec01f877916da162a6b0c7011ac12db62948b6c9acf0ce403a80711a7714bc69d4d6392a6239a6aec7bb1a3d31864a9891c8bd327544f6851d0bd120fe4a9883e8bd327b45c885e913da275401d803f0a2614642c545e998c227b401e803b0bd23574160837b1ac627d46b2c7c70ec9358e039807100b2015c3ca83b50789357668e8d4f13a917a668e8d5d13da0ce44ea84c70a0e318402b85e901a135863e387ae9abf1f743b24d5d867227b403a8071007600fc69d858a98c327b419c8d5d0bb61f7c6304d5d93e227544f68d1d098e0ce401d803f0b16144c6ae850499db17fc3318cec9abb144c3b287dd1a0632044fa8cdb13d20fe44f28d591ab72db44f04d598eda1aa46138d578bd61dea689c5111a25355628b85fa825704ac2f048a1917e22826a9c7cb0f5d354602b803b0235353e263875c9a9b1a2410e4d4b8d521fea68ecd1d13d935260d382dc9a8f13cc3228d45925223d26a1c07500de016c69ac40b085d347668e8d350ec933de039807119ed34d63e98d349a8319846138ccd0f3d34d668e833900ea01c401d803f1a6934fe03a80730d4e1bbc3a24d3d83b2195269dc7df0bf534e615e875c9a6f19b432a4d358b0e17ec699c7df13d92db6342807500de2db2698c96f0e5234be4a0893e9a5b1a046154b8589861412475c8eb170a0b6a695c3e1099d347668e852f13d934a644f82fe9a4f0c5405c80970552329417f8aeb11c53496340874a903b207402a4d238de21ed2690c447086d203601c880d11a7255446984369a3f1c043d74d1d807600fc2c1852913d9339e3778ce69a371b3464e4d1987b210da68bc055103e24d442d817c9a2b1f0462a491192262442689c4c315c134463e389ec916f08dc1a345e980e201bc29688b686730ce44f687c70bd2343e29487649a1b1a9c3174c818f8e01cc0388c809a171dc41a7877e8bb301d403985d89a132f9c4844cf180e601c401e803b19e20e6c1bd83ce99e301cc03883cc95db1a9c37887468ff71fec4ad877a8bb31bc43a4457580162bb442b4339867217a402d80570bae15842ec4339867233c42ba89f113ea163463a4cfd8dbe1e6a3f9c76d00ea01cc67e45eb968e25622a4c7550c8d0ce63f98cf10aea17a4261858d00b6015c2f585d50a8e15244f685130671341e4b3880592d224e219cc9c90fba27d44f8876d0ece341c3bd8959100a259c3cf833906fa0e0c57289cc9a0f27a402d80590d4e1aa44f0866d1a0b1c3c34e4d038cbe1d9a680c2b9068122de05180fe8fe733c44fa857513e21db42f484c30b1a01cc0388c750bd627743f9877f06920f141ca89cd069e33044e247f385e227c43b6899b00e601c4032803d007625644ad88050ff6259c485879b0f3e17742f0827306fa2fe40a683c500aa207c3f988b7071a0c7c660837a99ff0bd43bf4cfd8e961d2435386dd19f71dec67cc2f50f3531d63b6807300e231d44ac880512ce1e7c67bc37d079931d6039807118ea1dfa19cc9f10eda01cc038803d00761e6c3cf86dd06fa0f14352837b06721d7267ac5e10efe33ce59b890a8aeb17a402d80570ad615d42ea4cf1807600fc2dc85c30b0e17a44f68513196d33be34289e099d3040429f4cbf857a0cfa634c08918d12f0e0668bc298d30f842724c3f834e2d1244bcc3f112d17a601f803b18d217a42dc85c30b0517a665f85e913d233a434589ec99db069c30f4c9580e601c43d1879b06fa1dd464a4ceb8a421d92674c6bd00ea01cc3eb874a99cf01d403987cf0ffb19cc3a445e998d217a401f803b0b06131c3fe8ce3139133960f6872299c70afc3ae47fd93ea16343fe89f50eea338666e89cc99bf1a9c30d4cdd85821d72196c32d00a91ff64f687fd13ca336e03a806f19b3101c33c851d085d1ff636f879b12da1ff449389ed19aa2e0266bc09705b9335632f86850d2227844e085ff195f072c32345e98bd217ac6574bb583961d643238bb5128d334e17e8cd192da333e4a9889a999b25b4665c953124d332633c8760998f01d403986bd0e95331635e878c96b301cc0388b58997f31a401f803b0b1616bc2c44c6980b6015c6348cbf0bad31a601f803b18d2162c2d98588998704a42f0489f91ee244c44f4c698f8201cc03883cd079e1eb43c48c68989723c44ae894691cb312c4724cbf8bd232fa660c2b70eb932fe4f6805b00ae00fc01d87650bd6175c3dd858a997b0d243bf4cbb85ba224c400c80111d6329260dcc1b194932e61fc8428908321044774cb78f761d9265ac7010f6132ce05c84f69963015c0694caf8eca27b2656c8e30172201447784f698d3016c34f819d18d21a72655c6dd0e8932a625884ce98e701cc0378c72994f0fe42154ca589621342651c1e50cb932860f28658993f15943c74c9d8f7a1e3264dc5990f35326615782fe95af2b5c48e4c97856e0b9a64ac3cb06c22732649c4bb0fcd32463538790991f12d425b8af09623022417547e992ae1fa23f5c7eb07ce2c4257ecafd00a9323604982da95ff025c57f4c8b901a00e2644c39b0795321e28e853513aa26f45c6c4b115b7025c268480f95b6203a57acb8d0c351f9e3f38af4990b258c641cb9309a132061d083cc98ff025c16d4bc1898e2f02634c75d18d2152c3c54c7d92aa234a63dc45307ed) (q (ReplayFast.packedGroup 6 0x377e2dc87b29bbb0d5c3bf4ddb84e609c417e4dd987162d0e2cf879e901f203c5a14dd781260d5c16d4dd5837a08bc12f48158072241440a4dd38b46374625c84f29b9f1d4c30d4dcd828217d26e5c93f1282243a6e4c165079936ee59b88f09b6b1a1c3b34daf8eda1df2463c5ff14e9221e1e888868fd31fa400548878e461c84148844b110e0fac48288c695f30a4401c8af9110523164a888c49b4f1b7436f802d14ed230e4ab88c29a0f0d843c640d594f603545d04bbb92a623cc27b4b498d2214d43b4488d8d222d3a105c1330159082601180f481ab03546ce8a471b4e082c6838a75041229ea210c7010ca908460cd8199067d08266d58a310d120a8c53c83c305161f1c3e987df0cb61d9c53f8a7d14e627fc1048b49042210843184209841234344464b498d12273c4c289a7043606845a48a770caa196436e840f186e2eea5a4c315017216643b682a90dbe326c4b68953111e226c479894905ba0c0417f84fb1692022c1c583fd15bd341e10580d51b3a291c6d38db51a0e29ea6d2c3f90ca5341e1518a7907860a2c0f587c70fa61f7c53f8a7d14e636943548a770cb627fc4468ba71777326c44acd070e45223605c876d038a08245ea8a3105520c5418087fb1131196e011853501f9190e3b7877a841736745238da713a237246d58a311b5e0d241b0835f06ba29f402383f114f60aa434487c70fbe1d9c53f8a730a6a1db44ff80b9062a2eec20c8643038a082c180863511321a9c6dd46438b320aa410b81a105b2225444688bf12ba23e44b9889909f6326c18086430dba196a5ddc2a9043e08740d081c505b22eec180465b8cb629da6e4cda71b6a36bc1a4835b06c228c453e8dc514f5371e05c89fe9b8b367452382a914ea1f1c3ee8b4f14fe29e44ff876d0d5202e418a877d12be254c447889b05b20c040d081c5042d36be6d78a7a9b871c0c3294daf9b6a27443ef8b4f1b5d37065ab8cb29b5f0b046d74dbf843e064c10e4dbd804610c206acdb51b4e13ac06a8a7a9b7725744ad877c81ab36745a780d49b4b1b7c4e789850fa61f7c53e8a730eda1aa464d896d12d625bc6d2895312ba2504462891d124e256c49f8951168a361c3be8723110a073412282909b731f1c53d4db78e021ee26dac69114f536ce36e8652983312942fa43918dc21b8c02a8c19072136c611b833e9b5f0d046d183c49b5b0ae419f4dab837e2f526d3cda714f536a62e187b89b4f2e545374da58dbe17fc4b6896f12a6250448e8927127e186c613872108960f441f54da382be04c40c84da18d0e1d8a6cfc6a90ef9248e3a98646900b20144914d9d857a366e0eb83089b331a243164d97897229c26cac7e109561d226c9c7230efa364659b893a9b1f0fc43164d8d838a02bc1874c33868e0cfc09a8b088da31b4461948cb92aa232a6c5c70114ed362630e86230c020faa6c3c5ff0dbe191a6c2c1df0611360e1578383066136060f283109aff13142b5878f0da635f62ab825d026a2cd40234d7b880a1962095c95f121a04ac3bf4d79871616ac3cf4d778afe15f40234d758af215ec0234d738b2e179423584f29ae30ee41844d6b85d60b9c09f80a89ad30e7c064830a9a871a343b14947928e1d6269dc1b30c5d349e28e8c149a3b0aac1548a44998f130c28984e299730ecc2e687b296e7069c5b98c3e996f255440c4b7396e60b62653c5291531312e3ac8c4b09e523be380839b0f71239e2a689ec90730154060881f126a20e23e7c2ab05b11d7e26785e99716187a2a6c7cf13d215344f288ef13c219842ff88e70bd234743af856b13a212c42b289dd007e32dc4fa85990dbe351c1fb8cb8992b351427948ef91ce17a42a684eb00ea01bc02d88ee91cf17a468e875f0ad6274419c88e70f761ecc1be8b59190227144e48d270a6a26f2643c6ad0c39239e3af87d30a9a27943e789e913ea1b7c68e875f0aca27742f485990ad627445ac8c95138a25b44a988e7190d31d63dd87ae8f9f1d7c3e7868b198d1fce4af87808ebf329c4f48d1d1a7615844ee89f10bd20ce46a187f30ebe25e44fa859918e91fce4f8897913ea1f742cc87f29acf1f0c3b04d43994e27a42f4854d09d633863458d4299371db464d4cd58eda1dea653c54d13ca0ce466a86df1ace329a66ac5e90a9a27944f88d3b1ad213ac6b58b6d1a8627842ff86a919c232e41f0861b123224744b489531246257c66a877b13921db46b7cc8113e933862a689e50bfe17a46b484eb1ad61914492895d12b633826b5c65f1a8532e603a806f1971356e330861a99c327c469d8d6919c21dec3548d5a99c327c468e8d3b098a1dc46704d698a5234ea6b3c7c713e9357615b82e89a770ce403a8071007600fc69d858a9a6b32044e44801812e20044b14ca78dba1b7c3d789f491df1a1469a454d867235ac6ae8d1d1ad623bc3ad854b0a9a35bc4e68d690ad600fc1fb8d6713ba17a44e884b10cf227d42cc8775194e26043cf89c906fa07941844ca780ea01bc4b6895311e6329c2794d6f846e1a8c3c4834491df34746b5856b1ad219e42f4875d13a200fc1fb82bf13920aec4e284b100ea01bc218842b0a6a321c1fc89bd11c602e44b488ef09f135ae6b38679007600fc601858a9ad319e46b389dd1a3a17a46b489f10ad61b0c4e8862d0c5e12c41f084cf11c625a44778d6b0e02) (ReplayFast.packedGroup 6 0x2e5c3e78443111622c4427853d0c0210da716c2f715b138ae25c84f69c530c8c29f4e278eea1dcc52f4e259c4a389c54885a31505389e2c98599150138965548a8f0b1e2a72711c2af05f93886240848b085d387e11b8c329c3b264c55289b513d62af450685e10bba05ec0bc8e1b892e125457e4e19814a0dbc1744e17817213ea70ac1650321384e1fa86329c230a0c143819e9c1f078c32e4e0d94aa29a46ff8ac49c1708dc6f3869e9c13379c34e4e0793fa37fc4fd4e058916102a701c16b0235380602d80570bad37fe1c1879e9bfb123c3878dfb80ba175a2e9c2bb0eb9173e2e9805f0b9d37e60b785089bef1cd439c869c9beb1dc43b68a6c9be705bc0694df18e9e1d4427b8def913e0c026f6c3ef085137ae3338aae9b970aec1744c6b89ca138c22f8587027a108c07f4c2793da011a5f7ca2714d228fc4a88aae96e725743bd496989ca050426f4947867215a44a3495d8ede1dc452f4957854a095c125869e92ab1dc4685877b0d5228e24a9c655082e19724a8c34f0ee21aa44a4894f92ee1df24a6c4ef0601252e34e89150db525260d38b4a928f151c2b68915008d251629489358cf21d9a48bc5291825245634e82510d49244e0d28b44920b178c6e5872a9203198c5b948fd8fb231aa47dc661184d22f61ca8bee803f019c00f402180ce008200fc015003d008600a8020807322f401c400b917a002a45dc8bd1175015648280548feb24143fa485d920a2172409c93510251fde49a87f68fe324d43f848d9926a23623f6c9510fd9229e4a888a690c32544430483792a220da417c951105d202e4a8880a8c0b255c30248d592ae235243bc95710ed20b64ab882c916b255445a487592aa21d2428c95310a123de4ae8946810f257404348bf92ba23f2455c95d1155213e4b4884e902f25a440b48b192d223ea13ac8bf04e904be45f812e903f22fc40f4889917e22c2422c8bf10890576489815c90ff244c4804855922623da3acc94f0eb1214e4a6875890a325243ac484f928a1d62414c94b0eb1181648a8604904f245c30242b591120ad213ac87f04e9057642a815c904b214c0ae412f90a204ba410c84f025d021e4138086903f20a40434817904a021a02ac82100a9204e40f80548073205c01c4811902200e23fbc8130071002e3fb800a8feb1fd400547f18fe2002a3f6c7ed001535663308d5887231b7c1c84b31802e2cc256fc01915bd1b563eb86d48fcb00443f24ce18a5233825ebc2bf17ad26063ba89809b8719bc6bd4d81857e360261fc663187d31b63ec8c6c8187005c061429380d60a4a0bec06902f905fe034817e813b003c04e4ae38eea2b8a148c06b052106ae00881aa835b00440d640c7802e031a060c0170181074600c81d0839f00640e741d38032074a1ffc01b07fd100600d840087db004c1f643eb80260faa24cc06d0931007e006801e893701b424d4021801a008204dc00f013536e63428b809a0f1f4c6834b598fa62d62639c67b18e512b603a84ac854b01cc152419180e206426d1c0711b451f962ff8603001606b43f2895510bd36762c784b9196614d44ff4d87857a36124adc02301f9250621f86a2927f102432e4927887e1a72479c48f09021d2206aca7b1742035453d4887887e1c0c34e40d5910e03541ca8a47073629fc4e883970732018c1be89cf130a269c3ee87d30fbe29e453e8a73124e36ac518893f12a623cc4a083f9081229bc16085990eba12bc27949418cf6370a49fc76d12be25b4407879c924f1f7c53980d5073629fc3ee8a790fa629f44438a750d521db433d837d170229bc41987ee910f221c53d491d887e124244dc4c70a09221e53b80d5072a291c1cd8a7f06fa07ac4e789850fba1f4c53c8a7d0dbe1db43ce896d12d625bc4a9895d1282247444d892712b624fc4438a750d0e36ac3b38a3105522e0429a8a6f13fe24be18a8b26910f1db436f86611b0e17fc3548b45184e073430d877d048a221a31fc20f0bc9035631f80d51b7119a628b850481ab29ec3e387d30fbe29f453f866914e6367452380d50cbe18fc5c08a6f193625b44a988f30b321d9c29a89ff196612bc3ae82b9125e28c24b3c02301fd24be154851d0a6a29bc4ff8599193602e418a896d12a6226c479830109f607141fc86588c7f03544e88a770c7e259c1af835d008e29ec32f892f14f20a8c25386bf0e9524be330892e92cf18fc1e382a312cd18fe53d8d9d148e29dc33480d50cbe1f1c3ee87d30fbe29fc53c8a7d14e6198453a8b811b5629bc5188599193625b44a9889b11e618fc3b34de98d2e18ba31fc2a90a6a27fc18a80b909f618fc1804dc58d8a18d26dccbdf14f5259e53c80d514ee198453d892f9b4229d2447c953111d206609883c88cd319a45d08a7a8cd319a453c87dd14f519a636e80d50cd20efc6dc8a7f0dbe29dc32f82110ca919a66f4836114fa0354389835b14620d246dc8a7f0eda1df44ac896912ce1b943738d9d148e273c4d38a7b0fbe29cc6ec80551032255449786689b4f1b1434e84530c5919a636f8a7b01aa197c0f586691b4e181c6e28a6e9bd31b746dc8a7f0dbe29dc06a865f13a20f1432a865303ba101403182c102be0d026f3c6bf0d82011a6f2cae90f19378e117833e901f1db437286e7101e1dea65bccb700a9203e3b68dd91bba203a6f0c5b30f65)))) (q (q (ReplayFast.packedGroup 6 0xf442258e4987da234e46988c09c73177423589af131a0f746ce88e3116214fc29e810d1ce536761ee84d1099e02442258e629b1738e45398a7114de28c453e84b9055631d46c5885310aa0e845238d9d0ec9362e2ff8d8a9c7339245468a81146631d425982ab1ca2238c42785ff1c713946268809716722802724c4b11c9226244d589d7143a28d454d81a7055638b663a8e51109e238c44584cf07420f9c7168a4a9ca317fc3808a949c9312c47248e51148231d47328e5711ee0abc68a8a2c9caf26844bf84b111e2242c27984f70bba17842358e5711c622c429f853d021a0f64739c4451c8939962ff87011475395e26880db167227e2728c4b1055638d45148c751cae214c5c98e509caf17fc3808a229ca312c42688e4d812e2ce44fb4e49896226b4553898b13b6287c51b8c75034e0aac72b88f109e634644298759172621fc5cd853d07420f6471dca4d1c5b0c4c7244d198bfe38ea5b0ce251a321c747168ac50f3e25b44b58d6318762a6454584b909e613dc53d88bf16c2134429e84cf00ee0f64223801b1cdd38c615588f69a33389452d8a6d130626945318a2f14be2974713879f1a3212cc4b68b83117e30ec6548ca50a7e0f9c04c80911ce538b6712871d1c5a29fc53a898514e229bc518879f09720aac4b6896b1876214445f85ff0c0214fc29e810d1caa13ca716c71d1c4a38b45428a8f150228cc3cf84b31ca225aa716c71d096238b454e8a93131226ac4eb8a1d146a1e7c0d3896b1c9a392a716c4b11c5a26344d78a3915660aac3cf896d12d6358c61d8851117e133c65284f307ba399429e4e2d896238b4521897f13421e7c4b6896b1ac630ec45f84cf194a13cc27b853d07d20f9c03b8e6e9c5b38b43cf8aa91c6a28aa716c2ab096225b44b58d631876214445f8b6109e614f42388e5e81bf38c43d98e2501be298452d8a6d130626944e58a63145e297c52e8e27096634645c188bf099e329429f853d07ce02640488e7310aa2f9c4b889090f3e1e6c2f0814d08ea09cc716810e9ce713dc0a8810f1cd71fb44254d1994b6298452f84b31c4e272c4d288f1121625ac27984f70bba17843cf879b08d6052c13987f910262344470884d1cd614fc47f8d63099e34641f486df093539ae0a5807f0246043a68cca5b14be12cc26783e70801301e083810b11e2242c2ee85e1088a11a40be8c0710ae13d463e8d1881bf1c7471280df148628c451c897f1342270c51a8a33096639ac5c188bf099e14fc29e83e907ce042c0868e6f09e621544b8879f0f3639c61c2847515b939be2388e449cdb17fc72a4e6b946228cc25988f112d613dc6ff80af17a228b238ec7750eee2a7206fc2ab1c4a037c53f8a7514de29c425c89a7139e261438e88bf11ee17fc300853f0a7a042c08687e91caa13cc42a89710f3e1e6c1c2847515b139a63c5878f1ccf0dd4574471d94e212e4478896b09ee37fc0578bd1148d037e1558e250e3a263451089af153e2acc5428a930972037c5c188bf11ee133c652853d07ae399604884471cc70fb43f388c09c9f0e1441c4e29906e207206fc4b913be26bc43688f1121625ac27b85e10f3e37fc057817502960e145278e2f079a0c6406f8763061e0a2c32f81c504091c761558e250e3a12cc7148a2b1cc623dc2ff8e4f1445398e50d84b311e225ac27b8dff015e2f4450a4e619bfe397647b896a9c5312cc7128e291c6a2aa472b88f112d613dc6ff80af17a2293272bc2ab11ee17fc7278aa09c930aac16e8e490f9d38d625982ab1cae23c448584f309ee17742f0846b0002052c71a83130632301c29f88ff1ac6397c4284c078296041c086817d180e030271ac06d08d6006c0d384b31cba180472f88e311da22c45cd853f0a7a1f3c083810d088a38d272fc6010bfe006c65280911ca5397603681a709660aac42888530eb223fc5c98b9b0a7e14f465287cf020e111404b834b1cb705f472cc7f710b5395e25982ab170622fc47b8b61099e329429f853d0bfe18041f48099012e02440858e5509e62f9c48485dd0bc211a446cc17d086e236442d4e55803611c4729c40100162342714c1a709662a3c54689d513a626a45418e51121625ac3cf8387070a38bc18c8e289ca30aac47b85ff150e393e33c87628e3b389454e8a91143a2a6c540871d1c9b0c6459c8a028e3b12c40d389d913ae26ac4c48e4b10da23c4485896b09e613dc6ff879f0f3602bc5258387070a11e43fc8763061e238432f81c503fe0a2c1e683c702ea2e5c2f284430e3a126a725c2ab17062f8c47b82dd0f9e1804724c09901220d2c3f38c8b1c8f0fa42674e45886e1fb446b4e318f6638c2721ca371c8328d42c78a329c7f29cc538858f14dd38f62ff8e390b1e38ee3808aa09c731c045434cbb812e32ea718cac51c4a38c271bc60115b938d61a58af09c63389c53d899313da2a9451389b513d62abc54c8a6915862a2c51f84b3055638c44b6896b12e2358c42888bf12221344300853f0bc201e409280970fce042c719c85702f938c615584b3034e1e7c3cd8387070a38a418c8e2f121a242c6b18c3b10a222fc26884f30c0214fc03c847915b938be25985dd0bc22fe4409885b02fa048c094853f09a2358c47f4e298f3e38bc486890b111e22fc71487ce9c5f1e7c1c28387055617742f08bf902ea2b641e488d50692) (q (ReplayFast.packedGroup 6 0xcb22a6ce01063e3b1467b858d0b32316c772854d13aa131c6a8855899ef3ba42a68cf70f1e1e7c1a4896d111e1f3a774cee518b53b9e28e8cc89d8b069c62d8ec51dcb2ba462ec57118b905260a485e098b71e2c2a68c5a9dc7125c2f14ee18a3a10c276fc7230e420a3470d4edd845a1a7a76dc4b109ed3b6625888509c0327044bc4d8b85560d3404c82da9aff35fc3ba8ac71b1629fa6bfc0df1afe38045614ed782ca0f2a76ac2db024a0cc2769c1930c613b4617b8877044e0cd4767c07902213b2e35d8eca9d9b1b1c3194ecb8cd618ba764cd131571380671f8e009d8f1aac24b87209d8b1b0c4f04ebf834e188a6bfc0df1afe3afa760ce7515613afe6878a7c9aff0c7c6bf89f50e3a29fa6bfcd7f1c01380e1368ad49afb1e3c3c58d7d0ab138064e889799cd215bc2b889789aff0aac18f871d179615ac3c7834913aa38043698cf702021fbc76283308e3b15ac3c7878b04ba13146bf871d027e011c59a8bbf9c06157238ec4c50ad614a427140df81be1c746168a3e8e3b1c745df8aa49ca3180c56e4bbf9ca21c745398a910966287c55380df1d823afc54f8ceb140a025c5df8c839906224a5dfc2ab177d3b1644489729d7f287c762889317262b6c75f4ec5834e3b0415582dd1d87025c75f4ec186323afe3b2852114093af63b1879b1d7719b433f8eb195421b7c5514bbf9d620b6a38ece5101be1c7454e8bbf15893ac61a48b689ce31b0c3194e4b834e392a5dfca7f096628ac7388bbf15653a8e25982ab17122b6c0d188e3170622c4427890b0a7e14f42ee8107021a0f7c2228af09ce30aac0d38ea519d6284238ece5101be1c747518e709d070aac7414ead85ba13363a984cd0c3d3a8e38e8ea31d5a164c7584eb98dbe2b8a75bc3d707d93ad60d18c8e9d671a143b04ead9d5a3ac66168a989d5f0b745c3cb8709ad3ab638e879f06fa0c7c6168a7b1c1a3a9c755ca0d1d5303345e84ea789660aac18c809715b6238c47688b1173614fc19182da9d4b0c645c4c09717122b6a751c971122225ac45f896d1ac60aac6168a7b132626d454c84b30b26214456d8ea18a7e14f40838c1f821a042c60f4e9f832a18ca60fc3df0fd2002c42c88db02fa178c2228c1e977f1a145df4e9d896a12dc3f345758aea05f274dc65f177d39c67388a269d33033407c4e71943a164c50c84b3133e25f44df82ab1d32238c4588b5d109e14fc29e879f0f36043408583df1ce13a663b2852109a2025c4fb4e9789821fb235cc6b9007224ca74ac9e313622bf2749c1a71d23246c5f1861f18d20b72747c4c30a2a3a3606685069d1712fc47b4e7783922b72728ce771ca13a2635d8d2c9d0f344c5b8802d091e05bc2ea4e85819a0c2a741c34b03460b6273ec8cb118139de5e580de9c73130425f810b15b92036428853d0a7e180c2228469020e203206fc0df1cee38e473a8ac29c8b12c44b689711ac630ec72288509c7339f45628e7d151639f4712871d147e2a6455282ab0c0e3a0c25c896d12e2358c61d8851122213cc27b801b000238e453d4e838f361b743618e7b8d3a1e2c3c68b351cf539f63428e7c9d03134c16e8e7f87c206843184e7d8d861e2c3c6862d08be39ee0a185829cf32d5c3cd4e7781be394473ac6850ec539ce6ff83830626072c6688e229ccb0e0c17f4e5791ee39564b5879a905732cc52945cf8cda194a06fc5cf063e037c4158ab113c2285a415c5cf063e037c4158e519c7e2b0a721c387070a2bf271fc9ed142d20ae712882b151a275450b49d981b61782415c82b13b2285c54d4e3d8ce61d8a5b0c2af1cb920ae5b0882b1482271450b4e3b821a2bc2415c82b1452270450b482b855612e438e882b1c7a2b1c3f7896d1c76214271ec2ab097238fc47b896b1c7938fe71d8e3d8f3e362a71dc6010bfe12e44b6896b187622fc27984f70a7e14f4000810d1ca9301e296876490570aac25c871d1056213c42988f71212222c42a887f09ee069c15584b90a7e14f42f0832305be1f3c06d8313180d20ae2ff882b1c5b251455c482b8c02069c15584b909961c747168be3117e14fc083810d06460b7c3e7800f06321d9404e852d105626743f34e2d8c0217fc25c871d11e2242c4b584f309ee055c68c832d1b1727d450b432d80360e143cd8479065a100268cc06d00d217925b0caa713ba285e734857f0afa25e65748b970f19037e06f837d16c2346450b8a63145e29ac5348a5f14b612cc63a86dd0512362c4bc87010e0e299c53286671c5a27344928647039629141d980629c5b2e0c2688097167227f26c5c5ff0e02299268ccd8b1c7e38b468c8a99154a163c5454d199a321ddc72b8a9a9c5b2a7c542858f1525346672182ab1a322a345408c75096638f442788e31ca1346615584b11a32163c4c489ab13ae287454d81a71c59346615589ad154e262c4ed8a1f18ea069c68c884f11c6222c26783a107ce38ea6c5cd8b0eee2a6c54c8e5798ea0a2438383a51c6b27640314d8b9b1638d45574e45922213cc71ccd9d0bb938d653d8a8b154a28fc54c8e35144d362e6c58a75131a26bc54f8a39150a2a4c15584b11c722e0c45f88f709a2133c29e83df0122111c72b84f317ce24242ee84691c89395e267844709a202441ef89af131a39ba71cc4b1055623c448584f30bba11ac71c884f10a6238c43f84cf0a7a) (ReplayFast.packedGroup 6 0x3b0e2c685991d1e2a2a102c2051e6d363648b89ae840b0e0c1be8ec300d2019c03589cf138e1d8c3b28c070cbe144c4dd89d30b323464486883f10de03ac6c682049d870df429c8f3b107e21bc7618f33002e005400c80eb02ea0f343b1828b0cbe0812799c34f0556223c16d8dd71d06342c4ac896316fe2d744888f329d87223c1a782ab05b60e0c29c8d0b12c624447a08ec3025217842c685991e7a3d1e3b28f458a2614b45004ec39a16258c488895916ba2dfc1c283870a9a0d3c44782ab05b63a0c7614f43801e003400180e89e83269c603899c9e7f33ac5374f3d948e27fc7968a6e9e77257c6854f3793d6342c4af888f12c624444ac8b5d16fe3cda79cc385070e0aac1a7859d1d853cde1a782ab05b60e0c52a8f371bae04a45068eef0bc13cde1a782ab05b63a0c29c89b51e670e141c382ab069e1534761ced115b139ae449884301d122e61f984de899b12f403f84f68727074c0ff41498a720aac06f834f063e37d42668aa9132e26e44f98a2b1a16257c4ac89631ac630ec5bf89110f9e0c4c18c8ac5142233ac54784b119523294587885107ae02641c983310fda212c088859b02910e4e1c9815b10bb05342f04393994a026465483d7161e12c4155839304d60cd4735811087270e4c45c885d00aa35ce0be8d728f9f342c4af888f1ac60aac1a787cf05b6252456281a1012e2acc5088ceb151e32a443dc3e10d0a18c2266c0df063e37d4266887b143e2a947998ec3063228146758a830b563cd2761cec31e6b3ca43cf4ec385560d3c0aa85ab06622a0c456888f1d860b6a799caa51e663cd437386eb154638f45504f359e521e72686c2ab069e1b9c375826d15462a841978673115a222444789650f9e25243be81a11a1a2a7a799ca1f0a723ca44d689db069e302c4098055109a21f46858f318556257c4ac888f16fe0cc419782270066068c0888f2b81220b7a794c96b1e4f2cdc6854f23869e204c4268d0b0556257c4ac888f16fe3c9c198487b85560d3c685895916fe2d74198832f0f3a1e7c1368f291a1625645ae879f0b3a167c3ce834f05562dfc197826d0662257c6b1853917ee2c3c43d89bf133e3c8a43dcd63161e1e7c2ce859f0b1a1e7413687ef0a7221ec18983191e5626ec4ce8f229e573cac6758a489e5f026416f4f2b961e14e47958f2d13a63c8e4098ad9109a3c8a796c4c70a423a32795cceb135121ee3cf859f0f3a09b444785391d0621ec7934f298b3a167c792c5391e493c9e1558d8b05b602440884f259a16257c6b18bf7136a27ac56c82f7161e3c8e0888f2181323c7678584d0961f12dc58744cd863e037c6fa8f1d099a287c790831916722812790ca1f05560d3c7908a05012e0b6c445889317362e4c4b2877d0d4e3c8c258884f09a60f843068a9f0d0a18b2791ca831b722a7c4a88aa318ca3052790ca1f1dfe2a7c74dc9491c9b2e6c4b28d0a97e716a45f94c3d8b5230f461844cd870a0e0c1c3834f1a16257c4ac89631ac6223c5ae8911099a3934451c99f12fa26fc2a68cb715b2228c787831c9c9b0aac72682da899b3c8418c8d0b12c624444ac8b5d12be223c6b18c61070a0e1c155834f17ee153459c89bb133a32dc56c88571cea281c0d382df013202440be8f110bc221442cc84cd1d362802790cd0b12c624444ac8b5d12be30ec4478d63070a0e1c155834f16ee362c74182db0122025c7908599096213dc68c801719ed3c867908ceb1352274c67b4f219376267467b4f1d944e3c745524f1f844e0cd278ec38507060e1c1be8779063e342c4ac896316ba24447828319136a27ac52a8a0d1dde11be2f0879b0bba05d423783c9079a32dc12a885706f604840be4eef8b1a16647778a8a9e0b342c4b1891112b22d744af888f1ac60e141c382ab069e362c7418b7705b602444da89eb19ef0f8c2a6c59d19ed0f8e65b83e315b1037e06f854d1e093c6e70d85dc9e3328f436f8a3a9e2f19d40164f059e0a290278ac095011a0f8e64583e30fd13c4e11e83348fd73c443f5861e9e2318043f44f05938a25e26bfc5991db5153606f854d1afe2a9a760c6810e8535fe4ee89788a9b35fc2a68a29158e3c147608a0e9e1f2b6c785c4b5096e1fa2760c09705560c645618ec105b6222c5ae8f0a9e1b05540bd8111096e3a92063c07f018d3c2e3ba87630eca147433c868b151a2ae455f8f098b3233f2760cec10632025c15582dd1126210c4458b5d11220cac1a487751e121fbc6168a8c9e130df41c18a570ec60f1c1e4865f051605d40ff8d8d01cd3c1e0cc86549c9f0e1c7274f0596722b0a781c88b17c62d743f7879f151a163426385210a0e3bdc0668a569d83069c7604ef7913225ac17f879f175f02bc5d7454d81be15343ba8ef68a9b153477b4f018d8618ba77fc5351d653bf62588a8e9df723ac6524ef9909e246430e4ef793ea25e2779c0cd1de915362a68ef29deb147c20385089de727b44bc4ef180ce01ac1034eef898e3b92776c32f1dd7088434f426784ce09c40ff4ee9996e322c1f484d69dcb0334762c51f0a0d0f8e25a83e3099d380615589b513d638044458aeb16fe0bfc714807f066138061558d8b05b602444da89eb1c52380444c4e2985fe376c71480c29c0322ac1988e03065d354626783e10c6533de5fc85dc8a9b1534700831912f22ce44de4c5b87ba))) (q (q (ReplayFast.packedGroup 6 0x25546938a3c9ecf27e43bf835306a21dec7a589c312fe33ac519859909621fbc4b689711ac630ec4888ca909ee178422787f710b6052c0be4f4b938626845098779063e0df41c38383070a3af44af896112b2258c4b28c611ac620fc4378d2f16ba2444237854d103a32dc43388dd1e9617843cd85dd02ea0f341458f671ee639d451c4f73806e069424d86670dbe0e4a7b3c5e102f617744d089c312fe386c51e8f658d161d8a7a5c9a1070a0e1c4e1881d106e0e0c2c685990f3228cc2638f411e2a3d1e1a9809502f604bc06380e69e831da4799cdb914711da60d286b50a3a14143b484070cbe2d1451d4f159342270c56c897f15f608147828a390ec6197c33f8edf14793c1656c8cb71e2a3ba2237c9c3134227e46758a330b3211ba75ec385070e0df44e189a112fe1dfc3bd834906a20d4c35383c902ea081457d8ad90b3a17844848b5d0f3630c436e86e5147628f433987cf9e0e1a7a102c6b30d5e28e47a88a3c8293037c0a482050f9d2f2e21a853c8f9f28ac3e78a7f1eca28ac685895f111e25245598e7515891f3e685896312222564458895f1ac62a7455482ab063e37d43e784b3063221445628a111796236629e853f020e042c1ef85dd08d22362102c149063e037c6fa8779040a3af450f89bf133e28742c98f5f1a160df41c3838512be25644b18d6318762d744888f051432289c60389f70eca144c2f08a1b01c238aa782c59309662b6c2374ebd840a052418f80df1bea0c6475e8f33154a3c145024f33863e37d47af8a9914063c165e58f349d7b081418c814905560c7c06f8df5070e0e1478289ad1316276c5488aa5140a301c5e58a730966342c4af895910a222c45ae853d0a7e1e6c23a810d15b23c4475e8a9e9e0b081418c831302920c7c06f8df51e0a132c7a38f331e82342c4b1891112b22d741c2838706fa1de418f8d1908dd3cce10283130632037c0a48f051e8e0e141c3837d063e37d43bc89b513d63d2a782c385070e0df418f8df50ef21114685895f12b2258c4588b5d12223c142c9879b1e66273c4d3846e9e67164c6b18387055612cc428853d0a7e11d41ef810711b3133c2f085dd08962362782c9ab13ae280c2378bcb99d63892222c385070e0aac53d8a99136a27ac25985931a16257c4ac896310a222c45ae89110a7a14fc3cd847507be041c3fc881311b6216c21b817d088a178a102c1490556037c1a7831f1bea2f2c50f89bf12fa267c50e85931ebe342c1c3838512be25644b1888f187622c45ae891105b61e6c51382051432301c3b289f70a26178450d80db1c550816259809110a2081429e4bcb81be2f2c5528f051a1e29ca782c2ab069e342c4af888f05b6252404b8a9f1dfe28125e5c149063e037c6fa8bcb1ebe2a647af89d713563b547828c071406380c79a4bcb9c9a3c147b38385070e0aac1a78b771d060b6c79985931a16257c4ac8963187622c45ae89111ee63d7404585931a3217847b480db003613ec5e589a89ee7342c4b1891112b22d742658f411ee334642a685e11c6732dc0948e329e6726ac4eb8f3b180e3ccc5014f67870a0e1c1be82ab069e1de418f8a991a16257c4ac8963111e22c45ae891116ee3a0c16d89b513d63d9c7b7cf5d1edb022c7b44f6b898613927b4c5930a9a177456c8afb0fd2111425f853c9ecf27ac4da859308dd3c16155834f1e0a3d7c4d589d714e2342c4ac8b7f16ba0cbc3ce879f181609b42cf8f229ebf164c79a4f059e0a3d7c53885931a16257c4ac888f16ba25243cd8a750ec619b433f8a770dbe29e27afc2ab069e342c4af895912c6223c4588b5d12222ddc6c58e8305b602447af859309661e6c29e885108ea0f7c7b38999886e236c01c899900153d9e22285dc9ebf02446858963122225645ae895f1ac60e141c389ab13ae33da782cf0514f5081623a83df15b905260a48205145629fc7af8f6586322b146038a109ec7054403f81109ebf05241028a7f098a28ac15580df069e2b14685895f111e0b6c4a48ab3011229fc2948f5b87e6139279fc15b0b2e2b62686c5ff0cc6187a135c26b044d08160a482051e7d2b564ed89ad05560d3c5528d0b12be25644478b7f16ba0b6c198879d0f3e302c09280791a1a055456a4f3f94e6343c55242058292037c1028f5b063e37d479f8f5f06260c6479a8f478b323d1c761ca551d8628327afcb5b1dab0aac1a78ed496b714e4155834f1a16257c4ac888f16fe2d7474182db06620cbc3ce879f00f209b42cf8b5a9e7f29ec7af83191e7d3b566ee895f12b2223c5bf8ed49ec33cd44d389cf0a720aac2cc8d0b1c0629bc59b89ff098e148477b4f5f934e273c29c82ab1e7e3d74701879f12da223c4a48e7514e93d766ee89771bad380e2ce859f05560d3c685895f12b2223c5bf8b5d05b60cc4197879d0116380a79fcf3f1e521fba79fcf3f13fd08160a482051eb728646878a269eaf258c48885e0818308ec113408389f613cc04180c09e9b16342cc8e8f143508160a4831f01be37d47a68d0f040a0c644ff8ceb1eae29ba7accad70ef93d5e2cc89cf1e820e141c3837d0ef20c7c7a54f5580ee12f427b4f5395f6153456c4f518cfe1d8a7a7c2a10e953d3606f831f1bea05241028a7b0706295418c8a0d1d8627ac4da8385070e0df43bc8f4b9a1625644b18b5d122211ba7a4c1a305bd) (ReplayFast.packedGroup 6 0x24344858c3b117e14fc27b810d1c9d07de18f87751c1a037c3eb8a271dd22a647758319157a27ac1558a8b097207dc62d8e8283ef2a2c25c80d90eea1e7c4f5879b157a1b7c1c283871c3a243461d81f710a13bae2618ce29dd313146714ee582d6157275ec99d1d52268a757c1a70bfe3a42752c1e70cb938de0f08308992304cc0534c67818e1dd406f858d0b32289c5618a8b10861e743eb8abd0dbe344c55b48938b262a642628599151616347618a0d0626145471b887197c63bda421c58d0b262a642b586d30202166454589eb136a16742cf877507061e640718ec306321f5c55e8c6710860aac1a5828f1d0622444458d2f16fe3c4c391484398ce0c642b584c513d626d44f689931d4a22444498d2f10863244049817b01ce02bc4384c9195f63b7c2218c9098cf319c2888b849d4b0c64155831f1d1b144471b4e3d8e421ca412182909c6f13142b584e30da60224099811b05b6015c1a48ae90f2132465cb8c909c5f294c7478a88818f031c5524e298cde00b2700c37d07062934622c0cd188a3a32063c0df018e31645138e0114f61dd43cf8ea71531380653d87750f3e0e141c3879b05562b0c54c89b513d61f5c55e86e501c6348646a84b31c5e24344858d6310a222fc267853d07ae3482687c6c30f2133de0be8e1b0bc9316e3ba879b0dbe1e7c1c3888b17ce213c0fbcc5b09e5031e3ba80df063e031c7068a2703ee29ec18c859d0b3e025c4108ac3132626d452a838319ee2b8a0fbca7b13d616642ce859f0a721dd41558ac3132626d452a838306262b8c700834d06961f5c55e86e703e732dc70d885702fa179c4868d63199e2c3c71440c781be343c0638a2714f60c643ba879f070a1e6c155809710422b0c4c989b50fae2af437280e303ee26d44c980d91c3a07cc48640c7944e031c53d4c8d85560d3464640c7863216742cf8775012e2084063879d1586264c4da8cf78fae2af43738cf71ac6223c5878e831b160f8a67bc7750632025c410899313da26d4456859f0b3a2b6471b86dd05561b7c67b8121069a2ba47764cf7936a0c6404b882115b20bdc48688ad132614e41558e1b0bce33dc16e8f0d11260cdc5c982211dd21a7c3618aae99ef21dc17b82ab034e089c7858f0f066e238c088884f00121812410c06d00d2019c2f380ed107e2432063c59d1586264c4da80e30fae2af406381f39ac63c3a063c59d0b3e0e144da881d106e025c18c859905e207cc1a6817b1b16208444980c71086039a0f9c58d0b3e16741c28993136a038c2cc8a8b1c6e24f4486879906320aac67b883d124a07ca71bc2ab03ef068c7858ea483e7131c4da8993012e0c6457d8e1b1c6e02bc07481f31c7a1ca476f81f7089e3aba71ec65f0cca328455b41f387f2319c2038729156e07cc3254e37936a264c283850d081e105c6338edf1d8e1a9c3168aae99ef1dd45c18be3161e3a0c67b4d0f81be0c6c53d89eb0eea1e6c36e879f070a0e1c1be82f1158627b44da8a0d0fae2af437286df196e2adc42b8d0f1ac630ec5878e4f1c6e3b6c5454e37819a3602687c2ab115a24342f0817d02420d340918ae91dd60cd2452c4c71d190c6e2cc8a8b098e16347728a0c82930d443be823d065d038e1c3838515b1037e0a480df063e37d4521831b01c6343c51847698d6a244a237c2af1cc90c6e0a48a3e840b1e7c1c283870efe1dec2ee854d06a2113457e40e3938625fc51b831f01c628d42c984b3147e08144b6896b12e22cdc45f891116e61dfc29f853d049211241a983250072214446d83df086e11a42ee4205946a12cc51b8593138626844bf831f0f3e1e6c1c383851ef628e418d8b730efe0924102835306462bec29f8ad9116224242a6431b92be2564458853f0a7a043419484751c6e2142071ca3714263d1c51f831b062e28b4071896b12e22cdc488877f0ef63dcc1a4835106a63de2071ca3f14263d1c18d8a37138626844bf846f12be25844b18c611ac624442a680e30fde1e743cf8a331ef616342cf84c71c7a28e43b48ad9114a3c12071c54d1a5e358c4e189a112fe0e1c1c28ad91d7a17840718f1c9d7b26841c389c3070a2b646b18c6112fe16342cc87991466131c7a08f15114b025478e446f946e28fc75e8f730f3d0c6e51f8f47146e270c4bf89f9063628b4237896d12d625c46b18c3b166e24443bf877b06a20d4c6758a330b3212c465484f70bc2113c05f8e5a88df3d1c51b831b145a0e0c4fc8a3f0fde33ac519431b93f228fc4e1897f05e211bc7a5896b166e1dfc3bd835106a60c6c1028afb11493d2e3f7879f14661634796446f8ef20c7c1be8387070a3af44ac896316ba24442374f47946e28fc7a58f6712be25644b28b3718c2358c41f8b5d0fde1e743cf8c0b146616342638f7513f23d1c51682af0a3a3bda7a3ca371466131c2cf858d1386268450982f11c7a207441b8f7b14721da47a38f049ef71d8c33f866d1e313c1651b859f138626844bf8e3d1e0a3cca71ec6eb0dce28ec71e8a3c9eeb131c7968521145a0abc77b4f67946e28fc7a589c3134225fc3bf877b06920d441a98f671eea1e7c4b689711ac6333c48885e10bba11346458f79145a0abc17f80db1d3a13427bcc97f138617742268afb11be17840ba83c9073a0e7c7bb84671cea255424d4f77938a018a7baca3f1ee728dc2cc8a331b72)) (q (ReplayFast.packedGroup 6 0x14140d383f9080e0b7455c8891125223ea725c7dd157e1dd46ff879b14ae1b7436f8ab91c3b19e46b9c1e50ca934863ba82ab0f3e1e6c1c383851d4e1b946908ad8998f23341ff4c598a6a24d25bec51d15c115d65be896f1a5e25b46658c6112d6031c2ba8c5901be2a6c6b98a0f0a5a1f7455f85930eea0aac70e89451572199448b8ab1034e17fc42886df1c96331a70eca9b0eea0df41c18a571d52251448b8a8d157238745584b7d818e15d462c80df16fa2a6a706c8b1121135ce5be896d12d61dd41558529180a251448b8d7315722ac42578e0c96fb1f7455f85930eea2df43cd4e2d863232347418afa9c3b12e4706c5ff10a1331e2578e90998710c4316842d08ba307e23f84ac8aeb031c15580df0aea3164661896d12d625bc6308ccf199634bc3ee8e0d141e307c52b831305fa072c7164c1f957e1dd41558c051626331c70e8c1f1c9726544db84cb128a245c55c8ab10bfe3504763883b11ee187c1e881f107d61ca4460849511961f9c25e83fe9c3b2df455f4cc78a5a301426282ab198d383626282ab180a14a46b9c319198f251448b8ab91d5e2ac2661c7750fde2a343cf858d0f3a330c3ee8abe99871b7c7644c59818e1f4c06f4b138b1a1664589434b85560d2c7a4457581be15d40634c1f834e245c5584b7d8dbe38b25adc52911712c4e7968a8c8aeb0e0c2ba48d98a262e143b388d90ada029c5be48d9998e32443694575898a1f4c6718a56888b3b942ab431b8fa6295a063c775018e289c552831b06320c4c52a857514f6236454c84451ebd23665528d0b12c624444ac8b5d16fe257c6b1834f0eea0aac46c879f0f3a0cc41978c0b0b3e09b479248d9941a27ac4da8993154a1dd41c383851dde3dc42a684d11e16038a406c6bb0c5915d60638f29144e031c18d8313154a0c64761834f1a16257c4ac8963111e2dfc48887750f3e0e141c389eb136a0aac7b8854d0bc20b7c0718cb7034621dc42b817d0247048c78f431b93d626d44c98aa5144e0d3c3ba82ab06362a642c98f5f1a160e1c1c2895f12b2258c44788b116ba244416d8e831ede3dc218dc7751e6e3b543ba8f3716b5031e55280c701be15d45138ac306360c4c18c8a55141a1f5c4068eef18b1203655e8a7b101a25c4488896b117e25b46b1877505562c4c54c84b311b223da589cab7136a264c4b58923151612c447b85ff1c89224e3198859832a1a8a406c7751019210e0ca862e901b18dc5068c5b151629ec4b68d63101a0264652480d94f627ac4da8993144e25c4488896b12da30ec44782ab151612c42798edb11ee0f7442c8d490696068c58982de863715d40638a7b13d626d44c98a2712e224444b588bf12da223c3ba82ab1b160c6c62c8a9909663a8c47b853d183e14fa18dc0df018e15d41558a27158629ec4b68843101a27ac4da899311260c6c52a4c5b819a35ca449c59d0b3e223c6c58e83199e358c155838305fa071c58783e29087289c3ba8a7b0fae2af44218ab71ce6295449188931515248e2638ce291270aac4b6888f1b16224c74189eb132625c44888c3b1a923b6a449c9eb136a264c4b8891112da223c6b1809705ba2b6c75a84970bb9210e5138a7b0556203453d8a27141a1dd44b689eb136a264c667896b0556210c54584b11c963912421c4c71c1920364b6888f1ac6025c16e81a1034e2abc26b83e11ce115d6063896d111e1dd415580df063e15d42c685930b32289c5618a991516210c44983191d1915d6063896f1a5e25b444787750556037c62d8a27158627b454c8923141a330c55b8e7314aa1f5c55e85750cca1b7c11c834b03460a3c6bb82df0e4602243568aaf0a562dea2baca0d13d626d44c9896d19962af433286df0aea1d4c25c864515160fe45e1457592e224444b588bf12da1dd447b82210a7e2034301810d021615d42f14cc381be1f5c4918a0d144e25b466782ab157a330c54584c31c1a130c51383131de62952706cef51de6394a661ca99097227ac4c9896d187613dc0578cc3062629546b9cce30eb63002661c96d187612e427b89711222223c7418cc31a91216642c88cd080225c4488896d187601446b94d498bc217740a5817d092e3962491ca99144e037c3eb8d49156e0aac3ba896d111e0c647418abd0dbe199406c89eb132625c4488896b117e332c70e85dd0392248c4064d49944e25b418c8a99199e1dd415586371a922dc47068e53815e399452a4e0d96e2101c689816f0baa123c6514d4992da223c18c8e83136a264c61d896b05562a2c25c84f711ee13cc05983dd1a92014c7294d4981b225c44888e1c98b72b0c26280c712da223c155856b144e316c5068ee914aa0c4c29584e3117202246a48aae998725c4488896d111e0aac1a68cc305b5316e0638a2712da333c3ba82ab0632316c7748a55070639cc17f8ab718cf02bc5b84c5b818e289c18c896d199e0aac5458ee914aa240e1c18b26818f031c5524221820e14fa0fbc3dd0801031e06384cb0eea037c18f8c670f3e1e6c1be86dd144e2b0c4c989ed136a27ac70687d7157a07dc5068ee915323aa454584b904421dd43cf879b0dca12e407188d5105a37fc1558eed18b600dc1a581a305be0274004810d1eaa10dc47888bf0a8908861558121069a041c574853f0d3e240c110888906693bb625c8387070a204c42d877519ee) (ReplayFast.packedGroup 6 0x164c2cc8871143a236450d4821944a1dd4091cd0b12b22d743cd86df128a288a061c1f3018e037c06181230eea3d7c1a782ab104231ac2c6859f0b3a16645688d0b12be256459b8ccf16ba1e744d18c7f13ae26ec4e98bdb098e14841898ef69347005c00c89ab133a26a41828f2d134531fe155895916fe0cbc1368055102621f44268f3095a3208463585990b1a1dd47af8a7115a20c4c76a8f6098d71dd479a4c058d0a18ba410c775069e0aac794879f10422d36726834a90430c64410877505563d747af89a71c050d2e18c8c7e82470e0c3ee81230b1a164c2cc834b15a22f6c5a689ab133a268c79689a897b7275c4dd89c71e5a274a5a6c2ab069e342c4af888f1c36358c2ce8385070e1dd4071881d169a024478587ed10a20f5c2674b4d9c363c72568cf3d14e10d2e1a782ab063220841a589a7012e342c4bbc97705b520864e7809710410d2e3ba82ab06323d742c9834f1a16257c4ac888f16fe0b6c7418f3882472b443ba8d0b12b22d743cd8c051a16258c488877512b22d744af888f070a0e1c0918f710695048e6858963122234643ba895916ba0aac1a7895f111e386c5bf8c6102462d3401a809905be069c5ed854d01c52f6e6b188c31e16214475b84d4969b1dd41c283870a9a345c2f041238eea1e6c1558e1b070a0e1c53c89ff0dca038c40988771186216c67b80350246178c29a87190e2a304c53a81a71b112c4e76880e295a30e141c3834f0eea0aac18c8f5d1a16257c4ac8963111e2dfc4588b5d1222386c16d8e830f36025c04589cf134e29e437280e31ed23b42438c4c3098a38922bac4bb09e5030e06381f3069e1de43ba82ab01be1f742ba858d0b26030c7128a970986144c5688a030ece3a3c6358a4b01120e0c189887105b52b462c989d7135626242ce859f0eea0aac18c8f5d1c061e6468580e312be25844478d2f1a0638b474186af1dbd030e2cc859f0b261f741a78775055613145688e6516262d341898d0b1daa257c4ac888f199e2dfc16d82ff066201e40618bdb1ec52d362cc859d0b3e164c2c6834f0eea0aac5a68d8d1a16257c4ac888f16fe2d74198832f0f3a1b9c02a881310fa213473981110066089a739c0790696089a0fac1f50e512c4e2cc8f450b1a1dd41558a8916260c4c6858b371ded39962cc858d07062c4c685895f18c239cc3548e8d1cca245c5274e65967603347324e8d898a338c5244e738b323d142c68e651ce63a3c4a28db914a230fc5274e73928a304c5438c3f150939967a28a01170a25146dc83f9141235645034e2f851e1ac43914e1b801e004416f4d8d933a268c74789a8969b26ec4e38e8f13a52c4e7178a0a95a3167c2c987dd069e1dd415583191eba2b445898d0b12be25644478b7f05b63a0c198832f011604444268b4d16ba1e74373822696270c644a8877505563d741a78d0b12be25844ac888f1a5e2dfc5bb82db1d0636343cc83850b32167c2c987751a423ce403589d30e52144c6814ad181b213142cc858d11b22a222bac1f3018e2b442ba896b166e245c4aa457581be031c0f9857516261dd43cf8dff06fa386c00d801713563af44d48d0b0972257c61d84fc9c372b443ba879b0dca1e7c1c28387018e07cc2ba80df16260d3c685895912c62dfc4888d1901c621dc2f081231a2d0cb63ba879f070e37fc1968e4f09f92b4606f80c703e615d458987dd0eea26cc5058a971ebe342c1be838312b2294c5ae8ea915a22a22589c7dd16263ca418c89510eea1e7c6c68385070e1dd415583191eba3cec41f888f1e863a0c6908d419a1633cc2ee4b138eea0aac18c8f5d069e26cc4c889e7152e3d7c6858387070a257c4ac8963111e22c45ae891105b63a0c7b64575818e037c0f985751e522c4a690c06d1c3524c649886b696271f743ba879b162630164ce89b30dbe31644d8412380660aac0914b138eea1f74589879f0f361b9436f8c0481070fe40414c058a720e141c384cb069e1dd41558529128a263c4f180e31826230c6028aab034e1aa4685895f12b231844478b7f1b120b7c01b80351da12c4e3ba879f06fa37fc5298a0b16263aa45444b1394162b463ba852d0ece197c4f3879f09960aac62c8c13156a2ab461881a70bfe038c4618d0b12be31844288c3f0c3e12ec35983ea8aeb07cc79480c703e6037c3ee87750f361e7c15583191eba14a44a28c1315a226cc2ba4ad192a21b7c5554575869e1dd4155899113ce2ad45568c311202038c35986b515f507ce06380df03e61f4c51441f3818e037c2ba87d314fa26544db8775055607cc54d859309662b444b6896b12e22c4c42888bf12223a82568c5930fba2afc4f789b71a4107ce3ee8abf03e625b46658ad10b1a166454684c70fba2afc28e850507f2101c55c88fb1b722ac2568c96b12da2c4c5078775055614d47328c59157239cc52b8c13156235042ff83f911ee12bc2588ad11519399629a8ccb0eea0df41c18a5718b22ae47468e6515193a366dc80cd15620c3c0e2883a9ccb12c442885ff18262ac2729c3f91c9712c42794b1392da223c6b182ab0632025c16e81a1034e135c43d8ab083e71f7455f899513de26dc3ba82ab1c96167c2ce8599151a131c7298a0f1626295c1c1831315c63c0c3738e831b1607ca72cc6790059394e04b83190b322a342c687dd157e0aac6dc851d1562))))) (q (q (q (ReplayFast.packedGroup 6 0x176c5578deb034e18042ff88fd13460c4c57b8e0115f6322c404886511be1f9c00f809118ee0b7c145834904020f240e9837d00a612646984e0184720a3c3568d750e56124c2fe4af785560d3479749a385563a0c6c582dd15ee322a47ec3e90d563afa448c0df031e27ac4da89930eea0aac3cf879b06fa0e1c1c286dd0dbe1b9456c8ab707922cec1a489a3155d1fae5b4837511f90e4e3ba82ab06320e4c3f5879e87270c643ba82ab07261e6c3f5c96d111e38fc53d809706960b741a481a716d22aba1c9c383070a0e1c4f589b513260c643ba82ab0dba1b7c3728e3f156e038c40e8a7b167621dc4338097155e37ac0d382dd1122222c594832b16fe0e4c3f58a8b080e19740e281ff0e2e3afc30e83e91e22390c1138105069a0cd23f5cbe71db602cc3f547138e26037a681c52315c3158426288b88fff145c57047138fb22b0a06fc0df1a061f7468187ff148628dc51e87130b1a164c2cc8a351466131c7004d318dce0a346984e3799ca38b67018c8b1c3b1abc3bd4e0386a61dfa700c7750a3a141428383f9080e100c51d86df1c021e744b68ccb11f63cca700c37d070628b40678f771b1b0afc71b47139b1a1ffc51e8d03148628dc3898a1299cb0d444ecc6b10ef91c4e38989d90eea1e7c4b68c3b1c0225c4488896f1a5e25ac59b8ccb1ac631847018a3b19ca28e448b8123146227e42f08e1b1b7228ca70dcc3b1ac63b6c06d8ca499cb20ec3548ce51689380e33c894514621dec4aa86a71b7218b451983e119511c4e3ba87129c031b7436f8a3b0cf239643298a3307f225147258a3093b31dd44e189a112fe0e1c1c18385145a1c4c4ec879b12d625bc4b88b371a5e2444717877f06a63c6a4ecc6dd0dbe387451d47138cca199c51d8a39128a048c6dc8a3113f228cc389879b126f25b44b887199ac630ec4888ca513b23b6a389c7190e261774679877a8ddb24dc3764d8d8ffe037c52087d31a0534c6698879c9a071ffc51f4c698396388a1c9c28f034a0e4a59dc6c30cde210c34f487b8ab2324427347ff81be0c7c15580c3132e26e44f98a2b167637d41a78ac510f60c643ee8ac118d22acc0d386670d521df44af896118c221bc4478d2f187e3afc30e82df157618044a28a7f07d2268c04c809110121fb433c801f102238bc14786dd0ffe0802634ca2b158a21ec18c81231421236667985e290f728ac562887b15662544681487b9c9a21ea451c4c516b521ee5628aa918d229fc68589631222257c155834f14560d2c6c58b4b034227cc4dc8997114621ec46c8d038fba2b0243dcd6310f6133a451ca2b1a16257c6b18d8b1d060d3c1558963122230ec667834b13e6265c3ee8ac11146352476d8a8e99ef3d5c6854c6b9222178a634cac51696068434283f30c612cee06180df158e1f4c59d4bdb9016204259dc0c315892b562ee814f0bcd2b4624b844f0e41236675a8e9d092e215c2f3814f02f9228e50889f31372265c6a485e10bba05d424b851f0fee216c0be814d05fe296406680f901120b7475a84d08223130c28884de818f144427140c381be031c3ee80c301be031c3e98aa7069e287c4ed898b135a1dd41558aa3022223645398f290f3e302c3ce86e712fa2814568895f12b2223c5bf833102aa2b6463f85390966389442885211346228c54f4ad18dba0d3c3ba877d0d4e1aa454f869f1d76210a46cc34f13b6262c4d68775055631ac2c688d906320c4c5028a4d0a5a2b4474787671a062a0c2d58d0b12be2564630888f16fe2d74198832f0f3a1b9c75d8ad9153e21dc0d386a91ce63c4430e48d998d61dd44a88ad5153e14e471285131a1625645ae879d11473aec3b3411181be031c06187d315462a9c50f8383149a044453988d90b1a25f45028d0b12be2b4459d888f11462a0a59dc5211c01228e4d6898b13b629cc071834f0eea0aac25888511346228a568c58d0b4a16a45488f2d150525f61a782ab1699236606180c707060e141c380df0fa62a9c1a78a1f13b626b43ba82ab1c9a23644af895916ba1e6c36e86e50dbe038c40e8aa1106e25f472c8a8292fb30ec539834b131626b4258885112fa2a7c4d1c1a71e563c424bec0830b9d2366155834f143e29cc726834b140a1dd43be86a911472a7c091c5351825044606f80c701861f4c5518aa7069e287c155811110e2342c4af8c61111e048c502852d1a06245c54f81a70d523afc63482de901f1abc39041f3870a0e1c3ba8b1282470c644a881228223031c06f80c30fa62a8c553834f0eea04444b58b370efa1aa4091c917153d04463ba879b0dbe251455040c3818e1dd415580df03e61de41a780c3137e267c0918a191a16257c4ac89631ac6223c61d8b7f16ba24444078f5f06620cbc3cf87ef18161e740aa826d0b1a286c56c82f7143a131c0808a190ab2157c22a858b02422c3c088480f8eea0aac1c38383070a28543ee8a25101e16342c98599143a286c79689f7012e228c16d480f8f361b7436f8a231cb219e450d8e530ca5048e06181f3018e037c091880f0fba2892407c7751ebe2874262899f12fa26fc1558f290f3e1fbc605879d0b1a167c50d86e70dbe2cec40e80af10ce1d7415f81d1142a0c144078821966e2262091c0c7018607cc3ba80df070628543ee8a25104227dc7a681229043030c06380df0fba07cc06c88210b1a) (q (ReplayFast.packedGroup 6 0x6c3ce826502b619842ff86a91a621c8465b87f911ba23445f78c458c362ca44b0877a97df11dc1e8844b07fe166424c48058eda1aa441942658dbe1984354826f04ca20ec4028722969b2bac42782ff05fa180c05880b515bd2c4e1a78c8305b525f63e68dde9293059c06848af82b62b6241bc2ff04de0c023eac1df043518163ee8f50886b0fbc08841fb8faa037c21a88af069e0aac5a681fa886b0cb406f831f0faa1de421a87e106fa252441b832d01be0c7c3ea8779086a1f841be860512932c4c50646058faa0d3c1558b4d065a037c3f0833901b200943028a7a886b0df419680df086a1f846224435886a25f43ea443581be07ec19680df0fc20df421a8c45106f1f5479d8319111e25245574435865a037c3f0837d17de10d441b4c458792063c50644358d0212ac3f083390c0a009421a818f0e9617f41508c278aee15cc0234bef8faa39345f74c15894631325f7c32d06321f545a581a117dd10d63f083390da215dc21a4bef8d0230223eac32d01be1f545bbc52f0fb630525b7c6750e812d962d18a848fab0cb406f8ac30faa27b41b94b13831e0f3412a837b028612ac2fe4931895217f221ac7e10da2063421a48a5896614fa39fc2a10e8d18162558b6e886b0f2c39f85fc865b037c0298bf5144d014e06f8bf500a503a604b80e883f31f7c60341f5801e00340008b771cd625ea0f9c60310a1014e02980df065a2af40fa81f9126207ca0fcc34f0556168c6858a8b12be146c287888f141a0d2c53d41f383e627ac4da8d0b12b207e40fd41f3886a24c40f944358b4610d20f9c9eb136a0d3c1558d0b12be25644478b7f05b63a0c2918a7b0696362c506851b151616a40f944358a2e2a2a0fdc52314f507d64f6858d03ea07ec18c8313141a295421a85a315163114066839f073a142c2018062886b0c4c52a8319141a27ac4da858d069e1dd41558a99114a2a2c2d585a91a1625645bf8b5d06621e740808c7f173e29ea0fdc1f5157a27ac4da834f0eea0aac0fd85a50b4e342c4af8959111e2dfc5ae8e83065e31b45b241fb957a27ac4da834f05562a64685895f12b2223c0fc82db14f6022441141f9869e1dd41558b7f16ba0cc46368c0b02aa3c8a0fac58d06fa0e0c52a843506322834685895f188a223c54585a3157a0c645068d0b12b22dfc4b08d2f12be063c1c18a550f3227ac4da89930b1a0d3c54c88a5151616a43028b1303f61abc3588e4315ee07e40fa4b13896226d44f580e31532358c1c2838713261dd424985f50ace158c61382391626038c7908e4296270aac01a844b1da213520fdc72103f61c9a302ca7b0ac217d42498605155e37ac570c6a90e4110d655e831f17de393421a460595c229ea21ac38314aa0d3c15582db0112342c4ac84350b462a2c5898a7b06961812589c4c31eb510d65bf82ab05b60224741838314aa0e141c389eb136a1dd454c882314f60d2c6c58a0d031e3a6454585a916250cb6029877501be0cb455e8f35086a24c618c88af8a62283221ace4d0a460d3c1558a7b086a0d2c545851b141920b640a89308c0b28341eec18f1d310cb60298775157a0cb479a837d07060f7418c8a8b1d5629521eecf290eea1e6c36f86dd063e2fbc5458e29156d0cb606f8053157a1dd44168319141a063c79a8e4d105a0c644f589b5062622bc53d8f2909621dd4155879b0dbe1b9430280911c9e342c4af8c3b10a213f41ee832c8c0b038c1a7877505560b7c0d38d0b12be358c42884d507ae1812457c82d063228344f589b5115e2a6479484b90eea1e6c36f86e51bae022407c80af09ee3c9c4784dd781c60d3c3ba82ab05be069c685895f12b22144458860507be14f2457c3131dd22952416c7751c9a20b479a8435936a22bc25c89eb1e521dd43cd86e51d060aac1a782db16ee038c53d8d8b0122390c3f48d0b086a2f2e4ac88b10a7922be79489b513d61dd43cd86e5070a0e1c74182ab069e0b6c0718a7b1b163b44685888991122592416c34f0eea0aac16d808910463cd479483851d060aac1a782db099625443ba879b0dbe1b945e58a99097220b44f589b501c520b64168877044e375c19a88ad115e214443f860507be15126ebc10d020e02725e5c7750f361b941c283871d060aac1a782db16ee375c0458a990972342c4ac88b1136a27ac40e8e4317961fb2746c4d31ce72e4c4294e65831e17da411c4c50ac2138a2d6c8230b59014e0298e5997ea037a729c7df0ec938fe3ef852f1d65014e0298a2901be1f644e083739cd215ec1b94015802a00644d78e01834e080a698c06d00d61ca2636c775070a1b5e373879c8ca31b5c32849a39de2069c4ef483793fe063c1e44083906e020a19cc9a300e201d419c85fc8e27130c27140538e26037c029858d13da2b0c6988c6d151534c64f685a312f22a62636c51718da0dce7348de506e635d24d1c07100ea17ea448ccb7100e007a1c9c2070406098c14940538e262af456187750556037c1c989ed141a063c29889a312da25ac4b78c6110de223c4488d2f151638fc53d8c77153212cc029885098ef15942d785f6934727b43cf879b06fa1b741e483cd06ea2c2413b89569123037c15587751c7e29ec2588a0d0a6227b448d8be311ee22444b6896f10de34bc029c7eb00a5074e01c88e080a728340c789eb136a27b44c987750556) (ReplayFast.packedGroup 6 0x1944fa89ed19b6275401f89d10632069c65d82a91a691f3e15483008ec322fc29e403f93da181c03289f5007a00fc33c87fd0a521d843dd86db0e021f3a3fec7c30ff940a61d083088843071421089ec9c6712bc3ae4d3f87f2101c27c89d499cf0c5c4e08be113d9108603289f50cf210824cdc8c907d524be1b0879080cb01944f64075855224ba032c06513a214a403a89e5133627a41328b9113e1338666687a293371f746938ce080eb01944a289d080cb0ce44ee899b00ca01d44f28ce713e21db469f8cd512be25644b18d6316ba244466d89d50b321fbc64d8ca50bc2153442e82731c3638ca673c07513ca339c03a89e50fa62f7c02d805900ae2d647bb879500e601c41e78361065a273203ad0290f2a016c02c805700ea27c45ac8f770fa601cc03883cf06c227343b18691065940a603a89f1204f1f4c7b2407580ea09944f487dd0eda01cc03883cd079e0df41a4902599fe1e7203ac07500e61b7436f89e90fba1a2c3a4502399e63352810c599096213cc6dd8cd4a03f17fc323501d856e0c2269fc6a913d219cc69f501b8d5a322a80cc0b912da30ec76d501780e601bc6df50158f3e404e0ab84f6a02301c4037803b201f02b407f500d8a7a1dec21986a70d391ff603a80730dee1ff2699c60d07d90ce66998338a01702bc5d65009816e16ac27b4bf397ce2d745f9500792da1e6a802c96d12d6358c59b8c37099d11ee6148f2288db11b423d872086730ce44f650038ce22b3a19cc52f067140065ae8aeb0f3e1d445934fff82f217820e9c1d309353ff646f849a988b1aa46224ffb999619127fcc7d313e13fde666879c95db01d40398aec99132734039807119113fd648d88f09fe70aac18c89009fe323dc44c8b269fdf12e472e8f8e9fdb0e2437387a284eb0e24373828d038e09d215ac7f105693fae1f0862c9fd3071432c4fe781ae03f261bc3e1186e1dea7f2c0a309c53f8e30f875505b93f8615187429f8319c47e04dad86ce36b24a6c75712993f7e11b86a29fb30bac173813f1fb13f7615c82e706c70d8c1b280469fb70aec17582e70c5e18c409f84611fb309740234fd78e121ee27eac35f022e05127e9c87f12e13f46261851309bd3f3e2318143008d3a5e25f8e969f9b0ae47554fcb917e1dcc29e88a50f3e11d40a9807904e62b727e4c4ab0a4617ca45ac1dd0ca90e361a78355071a22d46454fc7874a1eca7e2c70d1e093f0e3eb82a30e953f0633b86da9f7f12ac3f085fc9f7b004c0088622986b0e0c57182fd0dba30d2799c2a91e653eee24b8fa69f731d6c7ca4ea388623a8c2164fb7838a08544e0457587a215d27dac143026e0d0a1c8c31307213ece3b985a30f353ec622984409f5f1aa45a24fad86e204f43c74fab82720f2a7d4c13d032122be23688ae9f4f16642ee4fa387d20f9c57742678bfe3e8c489814f04cd3e9627c847709ed244e4898af084cf39dc56c81ff04862bea0a7c1c904ce191a073c0b709ee053c07343738fb20dca7d1c1a515e13e861ca8d86861f0e841874cc98a5e3322346c68d0ed52fa63ef8be89c9b39345a54f9f8e0a3c5a7cec16701a53e6e39885f89f330d5c04982e09f2f16a46184f9389723e4a7cac309061a0e7c0694f938b4613da7c8c0af06fa0c2a7c7c7730b461e7a7c6c4b90b1e13da3eac67b0fa93e2e25884f89f13155c7c3c48f0d393e1638385c70f713e0e0a6814f0f3d3e060668bc49eff1f1c6d04f7d8f963dd27bdc4c30eb93de60c485f49eeb0e843d84f73856212dc47b4f718bce11b424d4f6f81723b6a7b6c36705d93dae3b7877e9ed314547b54f678a0610a27b0c4770c893d7e43381d09ebb068c5784f518cf61d9a7a6c3e70fd916b63cf8c0b0b593d2e2c78cb291d7025c4758b8c995b12cc5c685a319593d262cc8b209e8f1aa43bd4f4592ee1df20acc38b05fe05643cf4f418d661dea79ec079021d27661aa89d89e770e2c05a82fe998b1f5c6624f39898a139a79bc5930ee61e7c29f837d1e6b04041a04f338bfe312a589c4b3162521762cd885c916702fc27b43598fee22cc1ac4f31874a1f342df87b29c6f1dc471b4b13812e2c4a797c361067d3cb61ad833e9e5709f41524f258b1a1ee25a1c775070e2d0a791c4b309a13c860968ca49e3f14c42fb4de18f9a378278ec1db073a0c3a78dc69906853c5e11a869e8c1b2cdc306877a9e2b1bbc78b460d970623dc30684ce9e27063c1e64f0d82e205ac1a14f0587461ec2781c7c71859146628c8e529de718043f34ef191d6135a777c76d0dbe364a776c68b1da93b963ef8ed58a5e1d82735ce6b05b93b463ef8ba09d9319e45ba4c1f885a307c2184ebd87d23aee1f38af09d6f213c4ac4b2189622c8275ac7090f611c4e28787129d671b1c36280469d5f072c3018301017a1fb2755c0a305d13a9e27c8d450c913a8e23f840a9d430fec1fe8adc9d070ddc1bc8046923f1e343c5862f0286247a38ec8a10eb10dae38e856b0f1e1e2c1b4836b08c2011a727c4b315b5377e09b8344962b2c5444c424f8682093c1a34391855219842ff8c3f039624645a38aeb0c8e0c0417e81570721375e0df862e9ab3246c49d4c8398c2223c30e875505b131fe22383ea96032c043bb8a60989b1dc45808a6097df0d5435a877c84cb35643b686a904ca1fec49d42658eda1b7c402879b08ee))) (q (ReplayFast.packedGroup 6 0x22e4316863112d2118c12d8046a08f3d4451d8d6514861a3451e87651b6a1f4c823468d8fba1a3240fc4850881041601d843d008e159c08a8558811f2bec3f4808f020a207a2d0c67d0b4138460d98e10a0a71c343dc505182ce046a827c55f067a1a8a826c28905021a7a825c11706894126201850499631a3c65850479472099452050458fc23f82821c18f0bf53cf62a1853d02aa3cf237ec6fd0f5d1d2e347874aa0830e941d18f7683a71664258876d12da25ac4b88d6318762cdc4888ca9194a13cc66a877f1f4e0fa409683fd0d6a074a811c7490e86124c35390230bb934a61c182af1a5140fe1c182af060933ee3b68cfaa07b099451e45ed807617b40c68de70e8d40ee042810ea073386c2f05037824a266281ac1d9043540ce1c1903191ee25ac3d2502f8fbe28da816c5ab0f3e055c27e502b945e0abc51650178b1e17727fcc5ff1f5f1aa47d1c4b11ea73adc3bd4ea18abe155c09b811a9d2b01042c54e7794ce1aa45314e038bfe380a736c5ff1ab5380e32286630cc228926ffc47d08a212b26cec1db0611360e0b78c809a930ec475a4b9d8b962e7258acb15164d345e2058cf1885a10bc22c83f699cf05b42464ce5834e2e2210fc023043d32c6011821c99030a1c02d4c7f819e141a3dbc03b0f6d30d61578c34989f1d4c6ce41fb858607ea029c1eb00a50cb63ca832c81870b0c0614585807604cc02345818b02010c2c24c1d8eda3d4a5b6cd191a910e361ab838c83f707ac0fd40538f2a014a5acc0111f452c6e00d8ea0865b0b0c19641498ee20522061c79501852c4e00c8e7693eb0aac58949f180d2345a4f6c98f1d2927863b88e0291fb199c47e49dd8ee23392110c777044127561ef8e6c93a31dc467347698cc61da2457c06d115d27363ba8dfe93931dd46c149bd8e02197223fc3d318fd0ce61f0842680e310b423f843080c7313c02dc03b00c5016651381df156d015e01d8c1c807f29f45638d7f151900ee01f89e113da1a143b18ff913da016c02c805716b23ddc01d89f1137a0c544e48c8113ea00fc4f08db913aa2db44e886850672277467888e31ac62f9c4af8d0b00e227324f8c03f13c2048c4f649c186c21e3a01dcfaf007e27844f68685138200ec5ba89f08077016c02c805716b23ddc4e482a9007e27846dc89d516da2744342803b19e21a9c476862f1736068466b8b1b137927064f6803f13c236e44e0805b00b2015c5ac8f770c0a32044fa8053024627346588bc4a0231d343cd4fb783420f8431a4faf807e2784344901696b327b401f89e10d0a2d644f8803b0d4e3c960dc862e9c6b0abc1804e33856e40a26b7c3831c4533c601d86a7007e27843168cf107e62742678c03f13c200ec3538feb195133be0dc8d6a970f164c2ee4b11970632a238cc4fb16ae1fba290c2b7019a0c32122c2b71ad5086628f843081eb065434f403b93da00ec4ea824513a20ce44ee803f13c2048c34289bd0ec61f1c4fa8cd50b3201be4af871912c500ee12289d100de00ec07a895f1ac61d7401f89e1095e13440dc8b1081eb00ec02c805700b6190c6a78e3480e32f140578d7e80df27b403787791ac601c2037c9ed0ef201bc038c95f19aa33c44fa406f93da016c02c80571eee09144e88c3b043227545c68ca5137a02244ea89d106722774038806f163603d40578d7f1add0c1e264875c8433016c02c80571eee00ec12289d1043238cc56d421993da09144de8521202100ee01d89ec80e71dc41a78f44807b025c18a82da80770aec12289d1007e278402c805700b63ddc0cb803b137a025c01e863107c22e1c10c89c1007626f412289d100b6016402b8f77054e0d2c1a782c1139900f601f8cee807709143bc803b015a01cc038806f007a03d458d8307057a0dec1e24b1b80762c6a10cc03f13c21a1c10c4cf18f8e33c258dc0ad00e201bc02b9011163603d2122c03f048a278210cc03f13c201cc03781b3033608626e7c59d1861339e1a7877c991314b43b3424596da27b2120c245048207fa639c66f0ca925364a68cb2974f07145d340658f8e301a01fc06513ea27b46b2803f137a14d44f64b1b8a42035a576c0af1f1927a640d842893cb14ac27148e7846e1a7a210cb83123610822ecc52b0146259a01fcce7007e27c447385d9165225844f2877b0692339c01f89f100ca27d43b88c8893cb339c01f89f111ce176459489610f05239e03289f50d522bb44f443918d520e4201fc9ed00ca27d467388e70f161e3c58d83490d4e00fc4f2805900ae016c1b8836119023ddc68e890118e534fe79285e09a6b1bc4688c7cb19b70e6c3d845d999b627a403289f513da1f0c34580650bb227d266dccdb19cf019468889f499b727b401f89e519ce27c4354805900ae016c66d803f13ca339c4f886a90cc23ebc03289f5034201cc038806f19022f543b283cd13920f3c4e6851d06fa0abc1a4877113aa1df405c895f199e0bfc18281ef1f6d339e03289f511ce27b43dd878b138a1a9c01f89e500b2015c02d8cdb9eee30fc639cba113812c6e02c805700b632041b889c9062a3dda4e2c371163500fe01f89ec8843373c267403f80ca27d4380803f0842271433c82bb0caa03643fec1931ad5108601f89d1084201944fa870113da336c33c89d50ca612c43fe89c118e6272467380b905520c0444f8d3e8ffb) (q (ReplayFast.packedGroup 6 0x29fc1968a309de329a451f834f14f629a45138a0d147e025c18c82ab1de145668ab877f1585455e4ac8b5d0f3a2b128aac14102860bb28a2c05f2289454652e80b913f931a66348ac2a21b0adc886514d8f82317a821c7cd208531a63bf8c6912bd446e88d823118c613148a6915119c615842b5906f098a455402f805d1dba1b74387867d0ba6037c5358a5d14c229b473b859919f5455682683b4a2a73b741448941845a250402d51518ac21314345868f0ba644a28a7cedd20dd45361188c6320de0e941d18edd22971c1c02d51498ee2451e2ff8c4498d3333c5348a27156e31a452a511b8462441c0b885470b82446a860c2892181451603083b486771c3c34f833b0eb9450e1b182eca28343dc560513f8e7e011a89ec4c50ab2442489dc41f09c544ae5578ac5158644ac55b51398556433288fca69158a447c5134453a21a114c89991090ab544de5358ac71452014c5205135a13e0bb27a1cf4312f544ce15b82eaa2630adc628512f8fae1d1a896c949221203fa895c26515794476630861aa20306d412f4231a20208c4728904d00b539460b881690da508c68808e51223a18a48918231046e1a7c33786810e1d08c616082850462067a891c3ad075e016a728d101083a107c88e86290d120fc4342904d00b639440b8904d00b605a42ac875b22464434894c0df14d1449e6fa877514d544963cf879d21ea1b7c87c5123a09a44861d2805aa23f014c51f511da20231ec88b911b80b60a2434e51198fc21d1a88bc17102d2156a880d101098a10fc34e90bf0aad445688980df14d5444e06f8a6d14c629941328a66a2230afc88680a5036a011a884c13302353e1e2438f86a20310fc880510589622a2a881ca7909622a22880d1010c5230148789101220644147c39108a21f2e5c3c8510da13e0b9a885ca5d0962296a884c06100be156c08d8041026a04c420f841d0d1217d415287910fc60f3a883c4c7083e104428251058d024402881c5c7082210743838490a20343c402f8c7b07ee010c08d8f870ab543fe2e3855aa1fb1e7c4b68d63099e29ea87dcac7151a166455350eba1d62a1287ccaa10b322a1a87bc9f3137228ac5598abb14860e4452c50f595822a242cc8aa2a1e72a3c6548a7ea1e310fc7ef50ef9516166455250ed853e097a875c599153d39462da81630be92d365a6884f07123942874c16d02ce0d1a873c16701ad4396021804506f5438e3f09042a1c30dfc1c08ad8a1bf06fc17749318fc224c286ec29921b70e741e650d9854619dc10e4f6d85723db24a6c8f11132253286bc047213e428286ac1b12069434e22f909e98a712ac62950d18a2a3f92867c1bb05dd403659b88bf20193da60518f689eeb19c432a4e3b820e38ea3dbc5cd0b96016a386c70d0b9624fc3d587a70f6e0afc0f383110a06383a49fc7011ee91c3649f87b90e1a360249fc3b1076624fa866c34f13a22224198484982022122865cb6b0f1e0dd432850498a224122864c29904291c36067870ca18f1bec32e50c5872a0d02673cce71b09430e06790b8a18309ec3a350bf891e05c4144805aa17b0e7c85dc39d00b542e6382870300b51bee37c86fb00b521864308810a16f0adc6c2493f83ca016c385893ea16b172c859c7070f7142c602383f509bd42be59b8642a15b094c15250ab83720baa386c70b0e1a016a082c5b50209177e2ef85e2a15312c4625427984f20a92853c7d3078e118c12b80471f6a09dc35e82a4a14b0f1c1e4829f027a011a851c3a50f61428604f82e8988714c415b8521019a3a146b48c4300ad427e1b7836d008d426e84d8558a13b1314369909b8aae045c21e8046a13306643524d278fba349a289c5131709378e1b48de2a12f1a446014b4183ae3ee2567c5290d16359a187c1df061e03245678b4116f142560d98630a12715dc6f3509183620b9a847c6a919a942363e98a16a11706e431950898466016a841c7c1142d384e841837706f2384a841c75b05da420c26d86510f21421e1a2908582d20472841c75b014a0bb2840c35f06ba011a83fc66f00c5384e02386511c2541f611b819ea0f70e541844fcd86b63f3283ccae90f2141de29c8e6792ba1dfa01dc03b1ccd3f3e01d8fce9fb300ec7ec4fdd80763f727edc03b1fb50dce01d837286d700ec1b54e8380763a0a328c03b0ca13ace01d8eb29bcb00ec6f24a178076285a3f5c03b0fd5247e01d891e9afb00ec6be4979807625e2734c03b1cd1382e01d8e0a9c3f00ec70f4e09807638226bbc03b1aed1b4601d86d09aeb00ec6ba4c33807630ca6f3c03b1bcd089601d822498bf00ec62f4b9780762e5a36ac03b0da92c0e01d8b02968300ec5a0402580760092246c03b0919011e01d8046961300ec5844ae980762ba2582c03b160941d61248358a0e712d425b8adea0e3092416c506f807615b42b48046962f00ec58b506d807606fc6eb863108c23f621b1c03b06c541ae12e825b05dd372e04f8dcaa0d300ec574869e9f371cbc7cd4ce780760c3432c8ce70ca936466c88720984f00ec61350678f464196666901ea0c71b7c670883aa0c34184563876f153941863b687731535417e55f876d1581416e15c905a9e0b1c24782505d86e200ec4398de50282372a82dc03b06ce37943c7814105d1416601d87d312f1415e01d86cd1b1e247a82ac03b07e6) (ReplayFast.packedGroup 6 0x42046d8424f8a9e093a8d3d0810685093e160824ea34b0ae41ad91a3867e09dc1e351a1853a0f2a8cfca31034e28628cec363067d466e48685e0a32f12042478746a2db28f45448a7914a62c84505428381ee08c414185539fbe154c45b4db1858236c245bc2c1116d0a0e07b8283213608bc118916d22df0b0419f516d81ee0a0c1ae909a868f0b0411b805b02320d1a8a7c48b091e19726fdc1e300b518a68b78a28850703dc1188282845708ac02342839fbe1d6c2aa88b683031a74141870e81ef03dc14a818122da1f4c3c5418181ee19e407b868b030109fe0308dfa830309fc14a862901ee1a440c091149bfb099453141818302114e26285d287ef079c184427f81ee2fa40c0c2950c5203dc34586910cf206048cd9114830303dc14a86790d16108c20f83f718c618a4118919b008631ec229827f03022164173418183021a8c2638195232e35aa229cc7b175a0adc1848ef10326114c8a78dfd0d39466e07b841f1ca534161c18cd315c5060614181811a09465e3b283c11fce3bc407e4de18a66394a314c0f7083e359214ac68501ed09fe3ad855d088a046a07bc27f0c5203dc20f8de1082219bc3448681232e447c55e8ac5156e1b7c2b58a7b144e29a4581845f07c20ddc8868a5503960e0c1578ae3052a25b42a38d63199e0c140578ca90a162a2a8cbc27f229a378613f86811bc146566fa877e9bc3378407b845f04fe18a4344911f2327427c883c2bb05cd378607b827f1bc20fcc22f862907c2162c8838ac314f62a2c6548d6312be459415d91549bc308c46f051638192016a07bc27f01ee1e441f88b96a29f0adc74282449f1343e48c64ef182de3bc277ed0ef15893bc60b3855a9dbb3bf453f4941a31e1e6a07bc27f0d0209fc33780f6883b16d42ad815f0bf10cd605084e2830310fc7c440f7846209fc31480f7229e1a2419a87e307e2060420e9162852b08a414a825e883b1d6c7788061087e3e1c4a0869d0d46464c2ad82a5232d060602f805d0e1e255c1e581811db90cd613f868901ee458c20e841f066a09fc314875b1de210fc2d891950ab53bc68448ef084ab09541bd514f81ee09fc34483f1213e447a7bcc43f0b62155a778c69f1902067a34dc75b03c10cd62da8f7886632a1c6598a0881ef09fc8a68231229e17246db80f70eb6131434d87b884d70cd413583308d37017413f862907c21a241f8869b033e07a48868d691de11a6e34d822d0ab6045402351878ee2461a8cccd0b14b903de8a785c90ab2045413f816702be174c1f983e1015a107c211868901ee3bc67788ac2903304d440c519782620f2a8cac11b0262107c20e85f4a29f08c47c2805b0e12460a7d5c13f1f5544a668c89da977f1ee439ac70900b509fe39a827f22da2efc262879107ee107463d8043083e465402f805d229e1a748cb870f06e219f4894519784fe45b45b541ab90c206aa8cacbbf098a0fdc0218c7b04fe45b434e91930d4545e61578a549c1f383c02d50fd887a443a5dfc27f22da2efc1f7910e977f45b463d8bbf0aad09fe39a823107c209fc2628c6307ee107463d8043083e1a743518199232643f48a7c5b5229d43f632f9149098e1314257870122f22b148938a6921de29541c190fca327046c844848f0ab50a0e34e82830d4546465318ae3149d463e8c686df14a62734533518d94ca27345284bbf98c60fdc63d8043177d46260d7819ea3030174387427f8e6a09fc33e83e10cbe45228bdc7830efe1dc473b517194ce342c51e514994d22abc5618ab722922af28b4c6a913a109fe39a82310d2610448b18db7110e32d42e487a7137a1a7c13f805aa29f156c2fa815f0235440656b89d09bef06ec1734737949e0994529473584621cd43ad84c518c631ec347869d0d4637dc37887370de6065484491010b6a45c2880d129079a06146b54735a2f644048b4868f2252117c84f8c6320de0a84118914f0e6a0f1a8a7d14f18c544068bd9181088a10f463d868f083e462439b869b231644a488084e2a31706247df5101814a427c8808046a3134604222841f087a1a3c63d917b22fe1b4c27185b52252029476e5187869e0cd28c0d181230b1bd4379805aa303107c8c084e322fa10fc8c1d0890d3d460663d869ca2ff045476ecedd008d45f62ab91750ab945ee37882310f961ec2815cd1d205545e63ad830883c30c240f0805aa2ef0e0c523517582d644228b9ca6b0706295a8b8c41f083a17ca8b7c1a7148145b62b58c62a2d70a743a351698ac2318a3d6c55f026e162a19dc22f0d4508c6118833b20de1eb41cb83991281459e4a4850aa2872a345208a5700ea283a88dc6f10d3d226e2e1889aa09f0ae48a1433b84621eb4631866f0d02446c19d454b808e4134117869f0d4610fc387433b8676152c7ef433ba09a151c19d843f209d0cee826833aa2a705b402d511b87361eb2883c5c3220d1eb688d86850f5a446c82686290462117c8b3854b0d3a19bc34486810e1e454c8a245478a8e1a74247870ea2cf1eb488d86890d02458e2e9911ea2a7443488f47ad8462454c2a387ad0d39454e118845f22c6159c02383a522a545965348d0b147d458e88d83f32236413411891630a961a743839120a2c7413422f83a5229a162c09b855f087e016a62fc7d318bd458606f8a6ca2bf159c023515d94fa12c4546515b94b6)))) (q (q (ReplayFast.packedGroup 6 0x2abc55b89eb13261c4432f86c11bce1afc09083330d322a9406f855302ea3aec89d8a7a9d771db42ff8cd523ee47d44ac896315f62d7448888df0bc630c424d469994d2289c55b8ced031a3efc2988a0d0aa628fc1a78ff28aa70dbc1e74333824229a4513858d066644ec8f780de866716345348ac30bfe27ac4da89930cbe29ec2a98aa51dfa16742cf91f723ea131c72183328aa716348ea44e1849e1ce438886c11bce1afc270906f0d3113863878ab7155e289c56184e102421db435385ff13d626d44c9865f14f6154c5528cd523ee47d44af895912c62bec6658b5d1222237c8eb8c3122b124760a685e28aa733b434c44e1822e048435385ff13d626d44c9865f0b1a46c453d84e1154a16742cf8cd523ee47d44af8afb1996475c56c44e1822e33b48d0813b2135093e36a8ac30eda1c3c07b8a27155e3fdc51f81a71d76131448e824f14d2037c1a782ab0a4615842a984e112da022444782de849f1c3c7fb8a27155e28fc75d891d23e2132c561876d156e17fc4f58993210247cc4b6896b18c22cdc12787691bba3d0401c88c907d60f5442882a7055247741ca8a54923b47c42c691ef01be3bf4534891d23f943c68fc8db09d773fdc75d80df14d243c48ff4e1f8582387a8accad909363e0c2f14ebb9fee1c3c55b915914f628fc561876d155e17fc513865f23662a2c258855312da31843b484ed1d75154e3cf855303f629a275dca3f155e2adc2ff89eb136a264c4b6896b18c2214459b824f055a377475d45538956473c3cd879f0dba0df42a991d4a3671f8425585af0a2e46cc48e85fb0dea48060c4805aa2b316348ac80df1dfa29a448e91f923ff3f7c6d8843d210145662c68a3f15861db451384ab239e475436e86f323fa29a41a781fb22b147f68fc91a89fef114c7fb51fb8dd20ff4322516b856e44441744ff795861db43878aaf156e17fc51389eb136a264c388865f14f645ac55291f723f629a48fa8ff723fa47fc54581d30fde30c43cd8273240147fe2e285c100b61bd48c151fd954a47d43b689eb13261c448fe8a8b03a630c490151fda3ea17fc8fb876d0e2224748ff91fd0dd230c44b68ccb195e407c52a81c5203947f68fa85ff23ee27ac4c9920312d625c459b891113c200e447091fca40717fc55291f70eda27ac4da89930f361e7c3759201a3ca257c4b18c61122247aa8ffc76d13d6264c1be879f12da25ac4b88ccb166e24444f0803911c247f43748caf217a29528fecaa5093617727fbcab70e1e2abc5138ac314f617fc8b58aa523ea47ec534865f23ee27ac4da89930b1a3bf42ce859f098e3fdc1998043087a157c82891be9fef16744f589b513260df43cc91e50706257c52a8ccb056e407c0e2830886671db419986eb1fee475a199c33315b147d63b486b523e90cce43b8afb024227841a9858b12b215645bf8101044e0cca8fdd1fb21e343c48fc51fba09a477a8fcc3970732016a48ec6f30942100c48e516b89561f848fc85b50b62016c37a916aa3f312ac8e7909f0fc247448ea82a10de61bd402d8189079d47de35984ed23eb2b5c66a4699822e1a6289dd06f098a46ac052913aa3e71e7c1be91a923e31afc21e84a707de15a423251ef8ac21f847e451ed88d619128f5c5e10bba3e0c65b88dd09360fa4226861aa3d33a0c3c851e78c8213ca8f2c9e11c85478e46e849aa3c31bd414e83970bda0f2a8efc363057247761a0833f022e08aa8e7c6bf01ee473a8edc2b70806476685e81e0a3af0724375901ea3ab12ac3f091d123a71b0439f51d1808e06348d051cf8d7e10f42b18464a39b006c00c8648a39710f42324293898a148c1494cdf8cbe0f8466f80f6a3933c843bf44ed87d21acc30d43db88ee13b41ed83fea38f1f84629c18f18a5471625585170be546ce3f084ab0a2e16bc39f8ced0be52c1e85e830a8e1f2c1c312870f0d8618cc0d98a6906e6037c1b881c11606343a387cb070d861c3a583cac50d122c1c34091b314d20cb451f8e2d856e1894313908a960f1a2452a8ab70d022af436f865f236629a4571896d199625bc697896b166e333c1c18ac313d626d44c99127144e072c717903f0c8e388c32580af0c060c5c1fc8a0d160e2a2c05e87e71c592c1e2638b06a38714ac56546278c4e1b147ec51c18c061912565c4c5159546fe28684170a0d46f64b48eb2a357131405291aaa3770d3c155832e8c4b189407b51b9869e31e28dbd081218946ce3878eb3022e048436386c523661a9c32f8689132626d44f58ab7157a2b145618a270dbe1a646768cd519f62a944b0859f1a5e38bc76f4699a10246dc34c8b0aa36f15743ad91b5846e0d1284dd09b0ab61d6c34c834484a30d74128833ea3671aec38750c5857a43128d8d06f0da51bf62e386fca09b10f47ef470f8d020b047ef8237235e10f421f869f036e011c3878117209a22da8d7cfdf046e067c21f869f050e1c3a8d6c8330f3946ae83784e6a34333b48afc5f9084a17da74ac6f51e2d33b62b1915e910310fc379869c852b0e5c8d042938ac2137a141ccb711020a4a118c0451d2903de07b823118c60a0a127cab7144e2abc6768a3e84630a54141845f0462093c023811702862ef2127c2830462093a8ceca190396291a827d04f057209348ce40f781ee0a0a8c4c1d5231103de837823101ee093e127833aa353) (q (ReplayFast.packedGroup 6 0xe940af90fe85272abc6918abd15861aa45348771082648348664291955e348c55e8ac30d5229a43b88ab70cbe1dec8a4895f18c22ffc0d08291163a464a148cac3155e2adc6918abd0ee21aa43bd895f07c217fc2098a3f05560a441498a7b110a19a463b48859db22a2a148cac3155e2adc6918abd0ee21aa43bd895f18c22ffc51f81a90556258469785ff0d2607ac4da89930826197c552826310a20f5458e91ab18ee2a2c88284bd0fda002c44288c905220fac24b872a8db31b640db8632a4630704319522f826a011a8afc4c722be2d02916ca47145a2b6c4fd49798f8225e2915ca390bfe28ea914c1bb192d489e3e68c549f8f1f347e352259d661a542b39224a3a318cc0ca81c10d4610f48e844178e0e10fc9018ced082d249e3838926a44b04542ad52218c060fb229bc3b319c61d6c6b4840b0a6e009421484ad0d8a18cc0c98308a43b131c8df875d00b6059c2af81970d2a18ca90cd19914653cfe30187e916363cfc279520d86fa1ee26d4c56d20de3acc766824d0d3d31de63b8da8a40710fc48a51cb87421ee28ddc511113546ae21f894aa2bf016c0648baca27b058c0b680fca2772ad45558a650d521dc43bd4b1d887a2c7289cc2bf061144261d19120a1ff0a7c1e24c77874631dc02d4417893e017c24890ff23fa105c09885f48cd3131c2018668a1bb1dc489c509d94fa2a345c68a408dff1bfc1d187b4a1371dc48dd50519d3e1a7a7fdcffb12bd3c6e1d283a30dfa016a691c4130f963c6c6918b1708261f2c7eac6ff0f613c6e20983a50746016c3e586fc85f3192417c884e98ef170c0b691be97b306342fc4b59875a387a598d13d098a156488484e695df01048d54ad5a276011a4f4c3a50b921ed24f2c0a113c9098e4948d2f0dc6407c13187228e1f2db476d44238dc61c5456a8ad88827021c562424f81222d62043c70f155e2adc1278abd0dbe17fc5988a0d243228fc4f589b51326483432f8c77154a104c3538ae90d9604842b8803b010e29ec78d8a690eea108c8778a8b243e1e6c25e84bb12da25bc6308d2f168a3b1c5774423898a1b7c288811109c6108c64889e917b21b4a78dc4c50ae242741609202810f048435386df0bfe27ac4da808714d21dd478d84b5096e109448c8b5d0f3612bc7ea44258bfe10927eac9eb136a264c2c6859d0b3e155c2ac843f022a016c1308adc9e370aac3ba8bc1909e238c56d4087812e048435385ff13d626d44c98539022e426c862858d14aa2f0454584b115ea32cc04388f09783131c5e0855d23f23c6a209d20d01ee104c262856b1e7224bc887843d22f9104e63b8ab7049e2af436f85ff243228fc9068a7b20a224bc53484131fa910965a28b590c35104e828920d125e104c021910e8827131c07b920d21ba2e5c21e91cb0aba104c212915ea0a3093c906870f243a1a4a7ead0ef15163d9e258921e98ef0dcc9064b31956e093c55e86df0bfe486451f89eb136a264c3878693241a31dc552865f0a723d9c8778a8b20a21a9c3648ae9024215c40c592210a5629ec2588d47243e0fec1fe8a69022e3f548db808914aa2bd404388f1124a3b6c598883a810f0fa415485ff0962487c48d8b4503522d643fb80bd010e21346bf81131876054c911c96d0f4548869069219147e2adc2ff8f6720a22ba40c585710d9600ec3538a8b0e1e093c3498c7721de2af436f80230cbe27a407f80fd0f36022405081330e9e1dd453d8d4714d22bd41fc909b07c210a4240816f0bad4146545870f049e1a4c9068c7721de2adc55e86df0046197c07b90510a5629ec258921f14d224bc1b092131605414654590ef156e2af436f90510e7229ec258892f14d2487e3ba8e311ca9414654590ef157a1b7c552856b0ade2c0c53d84b11a8e0fe421484931bfe12b47d3848312161a84718822f14d13d9e387824f0d26483463b8023098e147c7b3870f049e147c2638693241a008c828921d8ade2c0c5cb92129ecf1b245748571031603fc07e80a102662f047b350518f220d845cb8375087a15748be905101f5457e82885089ecf12b42ae855918f63d9a86ec791241938c63ba8e3098ef008c2b287d9031e14c48af8c770b6216d47f390dd00b527a632f89e8a43714ac26f49e992da25bc6308ccb1a5e27a24f2c4c513c9337e050882293d31c84249865f0bfe1b7c66f89e8a4334834387824f0d2648560d89214a42f131c5a0521586e2441a909c29f035d41ae835906ea42332cc52c5205898a481c05191c3240a41ba167c2cf0c3d432615d90c8a1a7099455150c99ed2481c8698eaa83ab0754864520f832a0852906c24f0e1e44aa905c13902760ba2904ca7904ca29f204eca8904ca2a3203ec07d0139481e2958fe4a40b41ac07b424f849e2b12901c1170aba121c9014ed782e23b5a901d1f906810a0614083408bdb0a7437a85eca3fb046c2ad51f3811232928f7c4b1148d3ab648d8be31d5a23da8f2ca61055628da8eac06d00d2179a8e7c8d107b5366e15f8d9aa36742048ee51b1859e134a8d0c69923c9456615187e1213e0f1a7fbc6b319a93fce80f826f0f393aee26b84cf0132323a39cc4c509bd1a6635a83511b5d093e347824e8aa70aec848425f8fc22eaa0d7c1af045a097a270c18f079d0cce0a08046849f093c35e84e114d22b0c387824f0e5a1cec39c86a7144e) (ReplayFast.packedGroup 6 0x30ec4ac8b5d12c624441488c8f147629941558f671576278c4d8898f168631b48e88a090a9a3c3c56c4f679576263c54390f909623e8c279854d1cbd323e6fa8b81157646ec7c44955993e3ee488a895514d626544db89ef14fa2ac45638abf230229042ff8661224e0aac5a791d1141e3d9c52b831515c625b44b5896f111e21447568d2f191a06a47638c8e9ecf29f45358fc7169f2b1c54690fb1ecd255664f8fb9222a0a446d48b4f23a225545088a7f15822acc52180970d520aac0398fc7062a29624aacc9f1b52464485d91710dbe255413282f5220945c68158a3d14a6282c8b8834f062a025c4bb51d18522031285dcc9f222a3f1e263851d0a0e14146cd80cf080642ea5a7cda91bea2d3c53f8ac115662a3c52186a90bfe0aac7d14b4f969e46446d4921d013a09942cc8a3d141645c467b8e1b12bd3ee664f8fc723a229ac53e8ab1158e2a3487d8abf230217fc89384b10f3625b461d8ccb10a200fc41d82af1f71474664f8da91db246448e8921d24122cc290ed177150a281c875920d926e326a904c2450ba547461488b4ea323482453a4fc785222e02054c133015137f61538757165a0ba264fc291119d317653e8a5b14fe31e452345658ade2c0c741825b0f1910762b2878b193e159462e8b97166a117420e91fc98ef037c5324bc99ce6133a148c29120b22f2203ac37d00e92f267e38bc923260a425e4cc771bfa2aec53282911792474451d4bc988a63f1a3e2c7c517913f1e8c88dfd1f8e28ec6fe8abb1bfa299463b829123a31a441964fc79f8e47428ecc1b11ad5474614886851bfa299455d91d114a20e0c63b8ab90ee244ec4ac8b5d20a244928e8cc771bfa38b48288fc7237f2ae453b8a650ee244ec4af895918762d748ddcaa115762a1c8928d7f20170df480551ab86260c644fd4dfd85221a146fe51938a5235926fecdfd23233cfc1484dfd85221a446fe5181957e1b7c5635177955a1b7c559515f80be460284ed09d141d452623186da9bfb0a445fa8dfd18ee4452766c1c11d9944168c88ab29bfb114c6fe50cd85ea33526fec2910d0a37f2677c2bb19dd37f66fe9051898e174a7e3cbf5052136466c8877a9bfb0a445fa8dfc9b5336a45364dfd85221a446fe8ab118ee0a4432f8a291e7e17fc5538abf158e43ec89386df0f3625b461d8ccb007e20ec6578fb9815e07145aa8a569db33b645594dfd9bfa0a447dc8f3f14d93ee66fe82911f723cfc5594fb998ee37f41488ed91e7f1f1c3d6c7b30f5a1eba76cc5ff0ee22b0453f8edd151e1aa47d1877b055e257c52c8c611ac62ffc26881a1011244ca6fecc7715e636a66fe8a6695e72bcc598898d155a29d454f90eb150a293c36f84b1139a33ec63c896d12e21ac41a98c3b122232cc3874b318f2a027490482651322279c55190f51662294a579c5d315e6091612281931f712bce15b80d91ad22bcc21f8da9131a2ab453a8a9f21d62a1436f8c9b12da25ac4b88c3b166e24446bf89dd13c22db26d4c2b70f2a449c04e920904ca26444f38aa303a6449464d837d0dba35f684c830898ef1a2c1484c6990aa214a598c1d313992bce15b91d892fb257c6d74957a2ee296a3d6c707221119a61298259079514de262856b1af9105e1898a3e852702e418b830085230a44209914d052218946918abd0826197c56182930eb613142638a7b12fa289c20b86dd0e0e1c2402d8fc7154a14dc57981e9211606e434b819e882f25f45138293098e2a2c2628a7b0eb62b0c14886251a462af455b84130cbe1ebc3dc87cd07424144552862715e61b8c3d6429385221894209841715ce15642ab843d05261c2402d81150cd10a4e20984170aae10f42ac8ae705220a4c759811515aa016a20bcac3052218945348d230826197c20b87070e12016c4be8a271662255c3e69227244a29548e88633147e06841898e4c92af29a456187070e12016c1d28a2712ae29ec36e8abd154a174c579ca8b14d21dc455b89eb136a264c51f91650556257c4b08d63110a34bc6548b0f194a180c7178ad115e52cc638487070c4a48724abd06f1d9a068412c8253038228fc7268319078a06145064417852218946918413163a36a44be841715aa016c4ab83a513d21f342c58143027a0f1256ac3a30f711eb65348a55055e12c45138ac30ee22adc4f589b5132628fc8b2834f0626257c77d8c691876214404883811e7d105e21f84170f5925f6344829090370e943dc4669808e06de0db8ecc85230a4455b8aaf0bfe348c3498a69157a104c383870900b60e944bc8ac30cd21dc435484c5098e29ec5458fa3055e0aac52a915f147d19a65578ac314d20a4420987070e12016c36e86690ba628fa334c65f1a462af435487710ef625846978ab712be1c846658ccf1ac6104c1d281470bfe27ac4da89930556206c4be91bf019619a455280af019e283453d849514aa0c5478790e105fd206e354877b12be332c4b08ab70bfe27ac4c98a8b1ea6098c32284bd163519a6209865f103646ea127c099049d0a46209897905210a4e8bf918285232adc55785ff1a4629a455e841315861dc43548291098a131c3dc8a7b15160e8452a82af1f450a465578d23157a2b0c3548a690ee22adc2ff869308260a4457385590aae040421e91cb14aa0abc63b8a8b052628fc3348fa314f519a684f8b3115aa))) (q (q (ReplayFast.packedGroup 6 0x3ede29a8d64989717242e387c71e0a016a581c6d50b1a312c52e8a6b2216296c5308b0314da37d47c88f6513f93e4656d8b2111c629145ae8be7109e1fbc76d82a71f213d9629a8d5e98970b0c5818c4a9e3f1f747b24d9f971a28426b3c2f5139934ae258920c98a748445084c4b8fba350c06f4b038b8e172402d892787461f0c7ea465b8a6a008c3488e210bae05bc0b2865a914f1a2c29a8d668cd31174256441d89760fec625431d92aa0a4455b8b03083a314c55e8a690bfe2abc3f58ac3069e180c3a682ab151629ec4da89eb13260b0c3348ac5223e1b7c029918f124e036469586a713a2257c4ac888f16ba3e5c636879d070e038c40e87e9114e024418e82da9a570d3c695918f14aa063c29880230bea30e424f80c900b6460c15f8e109a5712c42b38ced0efe3acc0de895f0c6a358c695492794d2367c545466994d21f347db818f1e3e1f342b38ced1d66249c88486690c5d3ede5458a7b1b3f20045064c538bfe2abc3f58ac30586314c447895f22c9314e2ff8aaf0d761f8453487eb15860d3c1558a8b14f6367c7db8c531419367e6b1895f1b3d10765818955083a2abc3f5895514d20aac5458a7b09622b0c3b8884f12b2367a90ec29f037a087a7dbc09715fe3edc16f4d9f8586459220ecb0312aa29a46cf87d90839367e1558a8b14f612c45618771069e213c4ac921d1b3e2af290eca7b151612c442788e30fc2314c5c68a0c830f14c40c385f6a3470fc402346398e5618e4393510f89561d02581c95514f629a455b8a8b05220b0c8d185ff155e179c8a686c31e02037c31683f1037a2c0c88745e7954a26d44c98ac3069e180c2ff874d09621dfc4af89631ac624446549237161e1f9c42b88c10bce112c1f651a392aa29ec8d18a68982f129c60b51a3954a2a2c2588ab713d6264c9068ac3246a246447191a30e2248cc4929241229a2b24557923d243949065628efd247f1b7c90f523d9c8e48ec57d923781321342919ce312465487625889b513d623c44b5921d16c648dc56c523b8d5a06a45a2523798da1b8c56286471a2a073452a51a3951612c49068ac30daa2af27e5c4b31f95244e3318912a25b1e5488a51258f2a44927f7c7731fdd2c561548b14848b131c12245ef8bde341a82bc68120ad372e1b78dca9a3312cc91b42678cc6099a102cd1904093f2e0078fca811f3c2c04749139f7a244a76fcd311dbd313e00d8c4e9b133ef46c441fb8f2a07ea61ec3fd1879098e3308262850701ac14150a7872e468a3c4c167225917be3c490a680a70b0c02945ed8bde17b2912c5b5244948e61cf9138a34b0e5c8d251d78cc6475a827c045209d48de3b7854280e70aac0394cdf8a4e337a4f2c56d13c9432626190c896b31c245ac51878556461a824c4c320910f7628d83dc9f5b0eec7d646ff8f961bfa39cc56b0e7142ae15d90aa8fd71f643f551278f2a449a280c5011be53f3e12e8fcea46b0aac4278775246725e4562521d92d623c42cd8b431db62b1405f8d1514a9483615587711d6e342a2f3c4b115b617742f3859b02f9482656883eca2071b8456c48818d7622026e3c6c31e4920ae8818a89141643d44154331866229424aad05912a92d066e38a6e92ab2d046dc895496830a444aa8fdb168147460918a0ea377048c6e04f89978e3e2453f5105877242ee0df8c969f1329bc8698f88992712f46494fdb83723f6a815c9dd0b322fdc4f0870e9b8312c46fa902b14ca29845338a4513fa166436f8dc10f3540ae258902b1542294487c833116ae2602815cdf520561b7c85d9104a2e3166481c50bb89624012815cdf522e22a8a7c4ca5b14ee26144e78a73148e29e44c0859912da25ac61d8b371c6e048c4d3898513fe385c65983fb097a1f9a19cc3f906713c3e5c18b3711ee329471b8603011a1f9a62ec2bb20d92d064aa8607052218143b187c70fbe2d045358ab9132a26dc53e8aa7151a290456390fb23020aac8938c0d9c8a1e6a5a0c29112aa1d8c3e387df0c0a37d45a08a5d13a626a45418a3323322a3c4af895912c6358c5ae8911224a153407181231352261c5378f0f14012d064aa81231681262e15584b11a1640144af912519363e5c6b18851131626b44ed80e3161e180c3f44b41852225543b187c70fbe18145a08a31146e290c4fc8f190b3248325a0c29112aa1d8c3e38df50fbe18145a08a6514b629848858a6d14ce27f42cc8adb0dbe30325a0c29118ba1d8c3e387df01be2d046714c9f941220064008d0a98bb42ec62e4b15812e0c5458a4c5da05625543038c5d14d626544db8a7d154e2a345208a571e7e2b1c87d8981224e391262ec9550522327c7c48df518ba296c5308a5d22e229b262ecc9f1f1231745438a89149228cc8c78a8e98bb255464f8f891bea0a4462e8a77154245c455d4c5d92aa327c7c48df5052244ec62e9171149a2a8c51b918f8dbe46e28b8c4b10b3240148c78c9a98bb28c453c834f0dbe317289dc0df14fe290c685895f1ac643cc5c68ca507c22844044862d1d66062c29a8966a20b326c5718a4ca1a7048c90445338fbe14cc3b5495592aa42ee3ef82911da93f1e1fc8493084d3ee653a8a3114f2254450c495592aa3e263e38f8892ab327c4aa8c8e9f130a443b14c8f954e2a7c55090d3155125564aa8c9f157229dc5558df5156a1aa489d895f1ac6) (ReplayFast.packedGroup 6 0x48f491b8d7f23ae204456c80bb0fd92bce0bd85e095bf246c5c1923c93bb006c00b80191d4d0ebe1d78927823222da460c43f0e0e2cfa37ec2a91d6d08c611891488d371e7c3cd837d0dba387a32dc7ef0b3212c461e85ff05523ccc428884f0c760e24486891923d5190604e8a848acb1cdc52b4245a32229fa043c7710eea2b1a018c27f0cb629ec5458ab714d228fc2588031158a021c77e8775048a17fc55789271586179c80288f123ce1e6a122c65b00622b14534827f147e3bf40438fdb0eea2a2c53d84b1156e2abc0478a55048a2b0c36a9131157a022436f879b18ee25b2122ca8b09621dd461e8aa5136a27ac4c9826503a61e6c5a1879f0dd632dc46e824511e2242c2798fa70c7647dc24d424597062cdc72391a0811f1dd41578e608063196c13f8a3f151600c452a83a1056e33047c2869b1ad20912018ca690aca453455b80310dfa2af45618a7b154a2b7c04745e797062cdc61b8ca8811f181c4da89eb1326023c4f48a26811f1d542f386030ee219940e5864111e223e461d8b371142243409589dd0ef617745b686af092a0c1404790e08c83180c25884f709e602f432087e7118238dc4af89611ac634bc9048ca88bcf1dc425885e693d31a247ed46fd8f961bc444089e9181a016a018ca7b14d215948a68ac30ee212c437e8a55006202bc2a388f109ee2b7e2c682911fb51bf653d8aa514d215948a68ac30ee212c455b89b513d6264c15788f7109e2f24478890b124a238c4ac83e109a2022437e8abd1f461dfc4ee89e10d4e1abc1a4862d15f6437c32f8a2716c6108c657456594f612c455b8aaf0bfe2b7c52a83a1056e00c437e8309015e2b240e28ea715e61f044e283710aca0b9a579cabd0bfe12c455289eb13262b0c3b886a915e61dec159895f12c230ec13184f70b362c6a56fcab712f20abc55785ff14f62b0c3b88af30dfb1f2c56f86fd162e44247ea4af395863ebc55e4adf8f963c6c3d949278d8606e46e386258c4a18ca32dc27f12aa163432d874d0ea61d5482c892715be2a8453b8a871572312c55d8af317062cdc3068ca919aa2aac1f086a721152bce478896b1afe4634805879e95bf09fc493865b20b217fc56f898b15612b7e13f865b124e3c7c2ff8adf1316298a56fcbb120b22b7c4c5c6851fb5260e0e58317017237ba493c65b20b21d4c3a68955145e28cc5188a372456249c5208685200a262c5218f191935196e4aa858d0cb629dc5438a65147612c482c8ab90ee2312c55d89831e3e434c8df498394ca29445b0918c8cb72d3c82c8bb11e3e196c52e8a5b14d63e445368da921a61a146e0465ba0b22ec478f89550b1a196c5798aa7158e2afc8c087750f3625b461d8ccb007e02bc5d68b5506fa07148318647156219944c1910514512bce869905915bf2bcc76c465ba0b22ec478f89550b1a2cc45468a7d154e26544f78ac7157e460452b84b10eea1e6c61e896d1876332c01f8cb309e602fc05e8a0f07f62b7c32d86470cca28a2598cbb112aa3c7c2c687711662274c5478987135229bc5448a490dbe31e467d82af139a0d441a986af12da322c74e885096632ec44aa8f1f20b216345988cbd0d0a46ec25887710246327a65ec6851f112cc63b88c8f1db22cc48c88a4f09620abc72e8980993f296418e8a1098ef358c2684bbb863a28125d8cc4b12a92d3e4aa858d145e28cc51b8927147a2d3c52187750dbe1e6c4b6896b12e22cdc48890591876358c5188a41207240aa5a7c9551317171c2e487c720823ad47bb4927a24e171c2e489271eed260e71687628bcf32cc78788f08a8f2e0c59b88f7197a37f218ec2af18d232ca13fc31d0b1a260c53d8a8b156e29a4258827f0b6a16c42d9805b158a021c3ba85470bfe2abc3f58ac30bce2af436f918f065a1e6c52a8f1d12da02bc5dd45e78fc20a7435d86f50e85151e2d98ac5010e2a2c55b85b3158a16d42d8805b096216342a3923f1579151e14e898a84ff260c5348ab7151629ec18e8bb10bfe2abc5a7827f0bce1b0c36a8f870302151c87e4b4f955e2a942588a6913261634161914d158645946a08b4f12bd303638487cb053a1aec7604bb1930629a453d8a8b09622adc6068bb10daa490455e4c0d92f22a2c2588bb1a41a2b0a581cbb10659260e5fa898293171bd46ca4983863a2c0c82c8983150e29dc53282c31572312c63b865b193d260e3aa874d0b1a17fc62590591316269452e898314b629845368a631c8a1e6c36f860514cd262e62592190e9a16344c58a8f15122a3436f8cf92331262e3a68c4b0bfe486416180df24661d542c6865b0586037c695868713162aa45538dc1242e338a4c5c2c301be34ac343898b132a26dc56391811819262e161913b1002262c36f8a0aa4330b0c893c68b01be1f7415188f30bae05c46e44d2b956220045034b4f9ac630ec62784f296070c742c68b0313622a8453b898f150e299425882ab18962aec3ba8e3110a2214c485896b12be2e4c91b9059040a2ae2581c31d0b1a0b0c5818c4b169e29745478a890eea1b7c3cd896b166e486482c8a8c969f312c581858d246a2d3c69590591f2329ac0918da89a5729b44fe905914c212c48938f90969f48d46258b0320b234ac8c08b4ea46b312c581923394fe163453c86df14b61dd43cd896b166e416452d8a7d069e4652908cc290ef5)) (q (ReplayFast.packedGroup 6 0x29a45578ac3156e28348b28a550ee20d3c2ff86a912be258418a8c451b22364c131888f191a112c57c4c3795922abc5618ab722ca17fc7fd481b84522b5457784c512a6206c02d4aef84522b54213c8c1186d0d1e114887b1fba15a4262834712a612b4213495380be10fc75044278522131429584e5084e10c40778507081521ee26285d310f5251e02e8b59023521ee43d822984522c5c38489468453412c2e184c512a63e249038aef1e7245f421e8dff1c0a011c76685c90b8e464c812805b04520aec8c450538086010436d91829f133e2458b504d8d1242527c4c7092096131479c808909be14ac8c990830b92171c8c18ce30d4e28fc5348ac314aa3e2450649538e02131426f875d0336254a825cb59162d4106337895490f7131490d887aa07b05e4690502b88961772812c693004a10aa3dac3a30e121ed2805c31314a9401e2ab8559087a04546f3917e90f7131443d4ad58e122b5220ec603083939962938e649957124c65545378f8214da7f2c0a305dd3f763808db720de480c89083a320a53f563df85369f8b1f2c7e24faf830a0f127c8c1dd1ee93e2618a807287630ec43dc4e1798c22ffa565c667188903de29684c51fca028c835852d159603dc3b3473992be2cdc61d894d1c2d0dae1b5873896cf1a145b348b58e0a22d2673c1df19cd3e1e38286a49f0b1f1c1cd8cb499ff1db467f879a9eef122c24786529b3f29fc6cf8a8e9dab1f6c3398ed49ecf08bc360869e9e9b10342fa4927924e39d421f8703167d121624484851945249e4938e7507323bec33c8e749df73ad402b848d0ca9249e73a8efb124d3b0656d8a32924f39d44938ec09e370d746d84f0f8fa6270277dc7031c3d3b667cf805a9d83387c382805a9d6f29d45428ab321d6392a75ac6591902194a031c70300c53a560548344993f327c5074e7597ea00026adc5ff1716356a730c76d0f3e397617a8dae9c5b1db48124d45845e3acc3514d43a3de2922695c76d235919063208a86807b0aa401e4c9f9412282c1328a0692ab18c412d862c913729642b28a508003000449085c312aa147444d8403193d33e61cd87b29243000449084c720b2349c6dc8b950ba64452672ca3b1486290481e8a3899a7025c16f4c5f80b60e746c64c478086010436d4977931a26bc4ef8afc924300042638cdc91030c5466b45ef8fa617bc4e0429b8536076c10e428185020d122a5c0cf00b51526217842d08b212b21d3c2bd074e3672109c259038502760668c46800300c41a38f1f0002084c5428a8f150e416404e42138c0a000401882131b56286c5478c5f151a1db467c8d2b1492477c5b1837d14020c5c2a44213800200c4519854b04251e0e669879c8e9b25dc3bf454b8cfe220435d8e950c5e016c0ca8c0d073204648d34213951e317c546876d19f234ac52482c123661d341be8a1b06261522000cf1f000102ee3ee8d42800300c405d8bd506b600043e3839b178e46941e382132159000605d803105720d6c17480890a9641644908783000124861228aab156a2aec55c86a9194a30a466a40018a9602ec82c8245191e00c415c835b05d202245ea81a105860c7c4908ca511c623a45c18d6316ba2f9c594890b12be33945ff905f0ef61acc87a895f0efe1dec76d9129000204ac83a4ce5956645dc64d4921817641642a5824500620ae41ad82e917aa2ac456390fb157e295c8c08661124222340ca8a29067e072c1be9066924312c40548a0f15ca32cc1be8c3b24451e0e1ad8737872a36c232dd0a50bdd081e5158ce5142102ee01883470a9641646478245017612c4018831f040e196c5218abb156645044cb89b913e62b0452c82a90bfe1984354888d1422025c18a8b21171a2bd477d85970b3623a41f4835706aa098c57e465b89621db432d8a3b15562ad452882a90d52183466a88f1121625ac4af8d631ecd196e3b687370f062ab451e89e7136626440e9865b19351e0e2cc876d0dbe099464d898d135e28e41548e44840f416464784b1063e0bc41ca82bd178a2d3c8d980af038a110c1038a4315762acc4cb89b913e62b042ff86610d523a9c1fd838d145630fc4908b291726258491b8b0f0f060d54578438d872a366a103c76d0b3235fc4788c3b17062cdc486896d02562f9466a877f2252178464d87ef20ea3e0c139838c8177152c1228c8f00622ae45208ab1132a2b1c87d89ef136e2afc8c08d450aca2c8450780bb111a28a205dc0bb040e401a6a2cac7072a2f145a780af038a00fc6a2883a9bdf1f1c73a4dc183722f522a5c6050a9535066b18b8c8a9700c42a5834787360d1a3a6c237036634ac3a691ae8a9700c416082371a5642048ee8345022e3acc2a54d2b8d8a41323a6ceb32102412a103c74d09620c4c0e586651be2191c6a380b9017e2494495892d12520ff45c18911100625bc91b8fbb1fda32dc103828f191533e61ca82bd061208448ff8cc186be3aca65ecd6310a2133c1588f4c8a932a1c0e58a89224a1b7c332896d199e332c2a482fc983712c460d4c9f96b230de02d9123124d09161228a76981b1b3c6c74bb1857206e483e4b6385720d8c7ee82e90382027c0234b618c6603dc317434796b23e141a34b4f857a0c22598c3fb2381081e4038c8b003e068c10340bb8cc216642ff84b11a8e0fec1fe8c611ac630ec665923b11fa) (ReplayFast.packedGroup 6 0x44aa22cc1bb0a3e14ac29a8031186e2b0c55e8a7b15322abc3548c6f1852190a0eac023173d06ee06b802312b606140ea845901ae31040dd92150046035c07d80a3108230e42a980311242104c2e888e5053e011c24e843107e244aa472c1bb01ae008c61c80fb014600c44908413173d06ee42080230cfa1014217849d008e06ec14f821e8aa72ecc06b895b02ea008c07d80a3011230e42a945d7856e41b22e8c02305462e7a2a9caa514f62a645458c6f0b1e239222cd21500461164710848b0902197c344868f0cfa1a44209842907c22adc55e8a9915862abc3b7914688b3035c4ad8185004607521dac5d10062175a06bd21501ad03c6231858281af154c06b80cb15ae1164348841301e2210408e80cd00462b341da8299050a06c410a43b5876a0d6c15c91b4959b0e8c02d8b9d05760ee48484841813e17ae0c5896683ab016c0d881d48bb30aec566455381ae1164344869115ae032c34780230362075402d90b52255035e90a80d715ae1164348868f0d1244ac079c3a11b35035e07985d9030a035a079cad708b21a4420980f1015e008c0798fe702ea063c5528a991516163c4208f8c882700c420940f388b22b5c078802300be06144b3809f081605b42f5816f0d221a2434780af189203cc21484931bfe116c7788553154931be62584d08aa72a645458f8d1a12405a079d215015e31ec6318ef10aa60d241ad80f2989712cc2588a80989312942148c630be92cce1b882e688b32b5c078802308b2017c06581851fb6176468b445981e2008c62484591896016c2018b3298970a640d8821e989303c401180a303623f6c624805b1666100c6784ad780460b8a2f5d09f21fe011a078c02301e20b8e33e90d483bb077414c821c841b101424e842a81e72b0c8bd895f18762a645458f8d154903c662585350a6203c428f80f313d208342f587c105c60bbc0d08031015e2b0c55e8a99156e2abc5458aa517fe3fd47c645eb87920e941d080d685c71f2c5d5420d989600c44f480f30a3e14ac29a834906e20d6c2f581a105c6083456b82a30f96315c6588bed074a015a56bcab7157a2a645618aaf17fe2b5c7b5420d806208343479029156e2af453d8a99158629a452a8aaf15161aa463745eb81e217aa637c76f055e17fc7d14c4b81e227a429a8c3703620bbc1b8912a986f0a8c459c68f116632c2612c06100ba0a6410e8057078911660118967085e10b40c58459213e433c0234b9f916608725acc641151d2cce06b81b103ae086a58bc52516652bbe337862c95cf120c24785fa95ab12cc54e497986e21f4c3c649538fa21e343c585791d051eb63488c5c888b066c3ad8d7b0caa1c1434a844500b51ea625c8f4a8f4f29a40398a3e8caf1e9c3d481728b67071432b414d829a052c17f403192a600c42d987ac88371b0420d4955838218ba4a9c7cd00611dc63388dd68b870eac3d9422983722d820f3c185079900c6114803103ce358473a44279f72296a1d9c85509f100c601881e7084e0ecc2638952876700c42e1805b0ee2033c1d98bd08ee329542138a69055e170c02d822914f625e456187710062131c0f38955141a174c51f834f062a025c3a64955898e23060658ec4806308a421380310e02230421f86a50332101432e48c1884e079c11480310b8623024a3c089041118961578b31192618943f381cd06fe02f418248c1a24236da43dc6e310f5109e2e184269167064c10f46f78dee354a2cbc3fd0b2d21ee0e6901e9037077c7ba46ff8036005c7c589a88c4b32dc3f380bd1f49165e2cb8e4a8b932af42e3cdeb144d170e0f38ad48b37166c45943b18e120ec20f3c5c70b92016c62581e6875f005c41c42618cf622d20f3cb590b8608a4018822912f20e8c2e1870916b209842c68fc5136a27ac5528a8b14f62af4561862505e2079c75283f90dfe257c4b18d631876244465283af0bba178403b814b01b6125441c46ffa03a4592312cb5914d21dc41148a7b0b862a2c25889b504c2163452a862511e2242c76d8cb30bba178405f849513e204ac0948c768c4b2d645348a55055e170c3b8822914f62a2c25887090c1a078c557456d8d86189478044f5878e0f34840909f04ba04ec1bd43af896213d20f1c1e318e50a5e46583fe845308a43789193075e0a5c2b6906f1bce1f2c20d42978dfe0a5c11486f1098a2b9c803805a8dff0a5c37f8228852f464c11483af052e2c5a20dc2a10e850a5e11487cb23e21bc4262829d07460a5c3a4856d1f563ce420d84e2852f379c02382970e850ebe33a8d228537008c14d4229845216cc5cf8d031faa13142b08ae7075e016c11485b30ac2148c5cf815f0f9a17da1d7c05d0e12414c4a3422988a6206c1d782288a6f2ac46868a28875f131446089528453464c11483f3103625541f0853715de0ebc55e8aaf15861aa443d4aef90362b5402d4537903614da4aac4c51fba36dc3808ae71ca23bec2088e0e9037464c11483e107e6206c841904b0b92171c58b870923061a9c43dcabd147e29a45578ac3156e4404736481b8b92171c3808e0f162e1044637422988a608a22f5c2bb05d5112e5588c2515710d1e2f58c22845308a443d8fdd20de2bbc148895510f615a42628229068e2bbc4a984ad23263f742b5906f04722b2440d86dd186e0fe481281eb19c6264c4f58abd147e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14743428cd9080e38a42418548a22f3f4c29f493392661e42711c5bd1c4542962648cdca08f02a41744f9b891e0ed2602c7d31b4109ee1e483cf04f60a920a1c6c316d21e2c0a1804704b23012364c6c91cdf1e2c59a845f1aa1388e2df805a974b122c0b7805a87670ecc4294b538a4a2d4a5ccc52920a9193e0c9864f0c5d2d260e281cb14b2225e0668ba48e43198437091ed0e411e962ff81d08e5f0c4c39747338fd20f9457d472f855230fc44b8b248e5b0ae41a243658de21bbc35e8de70d761a5437a86f300b60d94396471d855e1c74711472d82c61ccc39783ce86cb058c0b8872f0e5a1b743538fcf222e3e6c1cf834906fa39bc1b2836f0ed614a48308b4886cb41845638a9b154e2ac455c8a570b261e942ff896b173223dc15782a914d60d945204b99897212cc5468b9914f939be830834906fa455c3be8ac2969338b45598a431576296454e8a7f0bfe0aa48294b238d3e12243514b1f898e2c6634f86a508ae1102356c5ff07ce0fa40098ccb09661dcc36f88fb10a247343cd896b117e229429e80851cdd06ae330923b0d5a06aa580c6df1f651e8e58c8f0c8f4328dc5918a828b03249c2c0901b01aa0d8468387d308c642941ca839b0f4228d452587a3172a2d245408b2114051e864938581203603543e98bdf1a0e118c1b090a506fa0e6c1ca8583027a0f3c151918309661e845548aa3160228dc52686df05521e8c3d2896d10a217fc5b48a9e8f43249c2c087d31a0e118c1b090a507361e843d1cb951c491e8606a87a101b2249c2c0901b0fa62f7c683846306c242941be839b072a160c09e83cf0546460c823896d0f46290c5ca8b1ea08f03642598d631876393c9168cb3208e147451947a181aa12cc493858120361f4c5ef8d0708c60d84852837d07360e542c1813d079e0a8c8c19189141627e44fd8a110dbe0aa43b985930f4225b44288b690bfe281a8c4c9270b021f4c5a4518395422a5451d8abb0b261dcc3cf896d1ac6393c5a48a088cb742043e9865aa2ff164c67d42518682094409b80468bdf0d847878d070fa617bc36490a491030aa44404d239a462ae223dc47b19a945f69058190a2f708dc5854bcb9796190a5ecc7e117b13a2e3018e8aa2ab0fcc8264ea58a123a9428250b1984e42c28a7cd7510e5453685c869d1f3e10ec02d51478cde3ad67bb8eb49ad71d6c6b549bd8e0242644de50fd88ae207c87e4d678b26359a8a0c59314e544ee5598a9f0b262a4a893c16f1fcd448e1cc833ea243389c3cd5105857607640d8819f0d2e19f432a4cf19c32427c678510199aa168c6b350fd8d2a194a3a2c6ef0d7e1d14228869ca1bf1afc2548740a1b319dc3778d3ca1ab42041cc83caa1a7063c298895a963f35845478d9f163e314a867c4ab0bf142d62d18a9aa12b1f2c68f8487229e066459e508780622a02836cac319fe2b1212ac3c9079a206412a506b9526199c50e505b84960a9282cc52311712ebe5d7846e9f1714c40118f8aa0a712cc7a94b579f1e2d5c7c944599036116469942738f3609cc3cf504b8d1230aa814c6c30f1618b448fc45f123d40965058b49144915ee3c7857b1bc9401e23084de8f471e8c803879e9d2b0ba40ca8e94a0371f4c82d50078ee61b7c54b4ffb845e35da6d6c2b906ce421c6d64fa99c42152270acb5d11623cda4e2c7bb12f20dc46b289c51f5214bc70a4fa98f762ce270acfa907921ecc09e8e149f530e941d18fa9079e095c1524ff58d52190a7eec3770f193f5681584ce9f9730c437484770c953f165d680de9aa31b0c4494c49970635425dbcc49176d3ee64f885e09f5712cc5c44f8b89561a3c2174f8985461a3c6ca4c49960a312264acc950c9539e67c985a31cf13d5e6b18e4e9e9714a46af4f39894a37b276ec4ab08513b1628b84070a1530662b98c189d4b140c0b78eb49bf33ddc6fc8eb49d4302542684e8383ca4072708c7731f961e6a6c0c025086134ce0ef86711af6206c15f8d811c22152a499c45f05da455426e85828d6f275c01889f280132cdc5c1876f09663dac3bd84cf049204b42278c8b0fee00e441888c91266002404d82cd0d6e23da004c00900f634ca239c76f001201e468c88a508e610da728c5990b1e29640188a4a92fb320c4be48238a4a208a707c34919fd37de3d48a069baf2b1c2c98a9a96232c444784ce7856e339a6cbc96d199e11ba6c9ca83096229ca6c7c5990fde2d5c7254d619dba00c4625cd61189629ba181ce2322a20c0a6b0cc4b1b2d354e33988ce9a47418456391810f35345e3b68cd50efe1124093907499e337dc0234cb18f1a1e3c3658d76991b1aac80d4c498f1e1b2c6ba4c418382011a5a2c1df0b4107b60d386670d52320a0d5cb450e4608fc0f681aa98732a8c5508a91160233f45544bb78f1a1e2c1b48d748d6f3bcc35b4307856e0c1c7558c0701462e7e17581931ae10c1e15b84eb0a720c1a56bc53517212b3633d8ce6908305bc1da48398ff223442588edb09e620e400484008aa748748d1448d96f21166801839f09190b8e02386511b1d06ee01181d921b1035e01182e3242a035c22c8089041205d44f481bb0a6a147c29885530d1e104c42048e5951a2edc54d4841954a2af454c8ac3155e2a2c354858f1eae190a2a9c459011206c406b820905de0ef410f445993d206ec29a8459186e) (q (ReplayFast.packedGroup 6 0x338a181c0310156095406f4073a26e01cc18180df148901ce5368a7f142228ac5218319012e01ca181c0df22b610345178cd5012e257c130cd63111e135c73f888084ab1b0c01880ab03c63d446d6866d04aa1a9c02c841904c2016c2a8851d081e1a540e283028d2b021c56390fb22e61e7c668914286070c0c5368a7f1422290c4008a8e8607021c3bd895f199e1a5469485991ca229745008383062a0c0a34ac77b12c624444ac8b5d12be208c66f90391c0d103e0f1866d0cb2103c826455183be48e220cca61146e2a9c8f28a0514e627441a7809712be01cc4478319062a334c5e78a1f149a068480184190fa901660f186bb1b5a016462c8031223d095621f855080b3078c3618059111a2b0a02cc03100b2223456240598d4e1b0c6d68031010e02ac3bd895916ba1b143638fc103d618dc4468a6904aa273452a805900c722d491c806284ab00c42c68efd098e230445a806283c700c436186bb015636b404386a703c62afc5608abd14ce28f449089d1018613144ac86870e362d7487a8ce31281078e0f18254882b45cc8a1425580621b0c35d8dad1cea2b0c5628a69156e447c51f86df069e38b463c837d1b3629520f1c0310d861aec0558dad010e1b1c75986a720de228c3f18ac3158a29a455b8a3f0dbe27444ac8b5d0f361e742c6837d0da604c412a40ab9a0602aa0c1c0af12b502ae0f180ab0306104c6d6827f1fb628fa119cc6d051a2252043c0871bea29aa0f1c6c719da36b475984c70b5e15640988923098e16bc2ac81e31292146c28285f5082a1e220f1c5170a0d060e119843f0d2a060c0f1440da36a27e20c1c2330d2a1b1c6768eb3030616d463981930cde18c4329840d081e17d2119c2331dfe1a940cc8c729dff1c0c912805a846708cc7c341e383c6016a411ca5b146229fc4ab882299bf28cc5478a4914ba0e0c411c34f1cc1173e3ef8cc881571b142e780ab057606e47ec45cf8d8e33b475986c50b0a04544118e750cda11143ae8555020a154638190991af502ae3638ced1d6602ac2628e750cda15442ad843f0d2a34dc2e781e30a5e064c02d863103063d322a8c5b50b621544082c05b21123e1a055c6c719da3acc2ae8f79020a1a5402d81e31cea337c41186c719da2d6c0554e939c02249a729c6c3158538062628cdc9b5b3acc08b86c5210245ea675c18f22ad018e031805a849b05046bb856b049a36b2658c46307920f1c09e8257008d1dae27585db0b1e1dac87a49e5815e1f3a3b5c031152d0c1e051913285d7316429a82eb152e00c473a84c5122e03dc1838a5317d2425c5c88d3922290c1e1758a9718b239d448b8aad01ee28f455a84c50a6a0c1c3b58891855217fc18986631d250c1e1758a9718b239d407b8a3d055200c44f2830715821dd482f8a6715d2341a183cc5905d62a5c73a8917155a00c45608ab501b2279c4d983070ed72234512430792d6249444c886d03960c4c33188a923ae3f2c0ac889085d714d462c8ab501b226cc1838a5305d60aa46b28ac10ee632c48128eff0ed633ac1898aad0cbe2a242ff81a709721d6447b8ef9173641c41414cb19962048c5564cb18fa62afc175853518b22ad41838a531aca2b043b982a913ce26cc4c885ff111a289418981a717f60d541ab8283166e23dc7a08f6c8507198c0e5886d113224944b581ff02b2475c7e582829153072c18986631c010bae29a8d65158228f41838a5318b22ad46098b911ca62ab455f8aa30bfe164c6588da90572372c29c82eb032a22a2658c2af0706023c7f784b31512432453c48a986b61cb4891811c85d72f541758a670146023c2598a78860f14d46b28cb1147a1d9415b8307151214844548e849963048c62c888d058614d45c88abf0ede2b046588a890972168c6f09113072a0af418481990d36460c4b54cb1972203345e28e5322291e2e9028e7486d332c41b48b051aee1e2a7dcc59911c62e0c6b18b5d17e6242c0958d7904e63ee277cc2a9034e3be25fdcbfb05b1477e0b88efaa3bb14a43464e51949a394452451c18a5a3d425becb7d005946fe2f28d091965196e3dd89c11a0e0e6c231865a850b0a140f451bb85522e2264fcc9f142146d619689fc963f422458f47358e0e1cd28d9c2a91f5539ce72784b31ce546be5048adb147516860ec85a081d720fc07551a58556214a6f9cdf3061515e62bc8b96966b2cd434e51a380b603241cf8bd0a28345045385199952a12cc53b518f952612cc53a518d951e12e454e495792ae29fa897c3bd030a46148974f6d9d2e20422d9c3f90b653a9653682ab1485081e1038a4295ab2b5453f4b6596ca2a4a48fc91f0f152df628e8679080e2df42478ea499b71f1c66d436785720d9c7b68345026636b28c4c18f0fc20f3a606c68118190e8e1d183cca3071dbc59b88bf0efe14fc1a48101068509462318fcf04a1455e29885f484970af41e2914f04960cfa8a7c2bd054a09dc19f50db8a62063c7df4e71853a436a62ace2318a909f61d08d151e621ec42de827d00b524ce0c785310bf915b63618e710ada24ca81ec3171f53072c3c14e418bc240f42ee40f18f1e03c43c649538fa641722bdc7d112a6453c12e857a99732e746a48cb900b534a65198e410b3200c452146c981720c5c6948cb282871b240a14cd9999a32ba068cfa90a92142c02f80d08907) (ReplayFast.packedGroup 6 0x121c02d437782322caa176cb01199a20ea172c2e51aee0ddc26e42e5963e0b9432880a506f2139c31582ec85cb38fc2bf863305ca1e4271fcb1f09ce15fe1fa91e889bb35dc0e082ed1aee07042bf865109ba18ca3d7cef50a3e032c8a38504875b1ebc3d883ad0f6d28f654b84131c9e28f25dbc7d1176d384e37191029b5b0a248a94da98b1a3cfa1b6d1ab13f20c5c51642a587920f341b682a49a671e5406f4d238b9e1e5472c48c18f6e4124460805a98ff16ec63f42718c9209c4322474b8fc20a8c255874a8e7f1cfc6134cd1984e399262ace230f5d2fc61a48f34960f21ec566ccd1130129861508c2694bb16ac80a4a5b856e2c1a410d0bd104128be3f0909f07920f1c0c682a1008d059e0b3811c93fb143c2048504934b30c43748f6092bb44243db87b28b9f28bc33c85cf178e29b45668bf114d625744d28c551cee1dec4b1891112be28bc62c89fd14b6298449a851d22e229725f8cec9145d26964d287d3134a28bc33c9028934b28bc33c89a5178e29b256fc5e7121526964ae8a6b15be048c4fe8a2f0cf22b3452d89cb134a173c53089350a3a297488585e70b324014478890b0fde09cc804854d18412b7e51786790ec62fc4691915114ba31545668a5b0fa61f1c3ef8a6b12ba29b45308d7f11e22cdc2f38ade9a472fc41788c55145e33b628e8ee7080e1f7c0688f510049337e353917e98ab354c5174c39838a0ea25f8cc59145d2df615b81e506122d540b680d2959b25145174a678cf2131c5be4a65857e2b322e7c5cf145d298e2d48bf094bf2e345868b00945f28bc71f8a6314b630e44fe8a6114ce28bc3428e7514be29945e38db914da29747128937160130e60918a2e94cf299c3028a2e979f1a146154a63922e28be5319193145d298e5318f4b145d2d6e08187f894c729946d48a6b211a28be73a8a5f145e2fd45308a5b14ca29b45318b5b0a3a29745e78c038b2612cc3308b0112da358c35684ce96b72e446af8b5a945f39d452f8a63145e359429a851d180614bc5304c0394ba27f45358a5b17322f3e78f8a669733163c0378ff4945f0dcc5308953145e3c0c79f8a5d0b1a2e6456b89fc9733296c73a8a5f171a2c844718a4517ce0e847c680af17a12576535808700622572176c2bb05d92dee28e893496b736a4535447389661dbc29f853d08e6043c0288436963f06e47094af18b76032c7624adf9bea39dc3bd417d9f0605f24abc59f1ffd1236338848d1b0900265c180091e45248e156809105b91cce78887330c35248661384de91132744444909a840b473457841ab8eda081201bc0370355240e3308ade83a709940e948a38eaa3aba44acbe51cbd1c862ff87208e33166438c487b855e240a04ec2bf013920ce330923a833f0aec0cf48238cc221ea410c2b71d091406380869c85af3acc59141e18eb60b5c06780cd0a021d6c1d087b90e0e07823eac1b30d12085a284c50b0a1217342e58b1e8da7388c91343b180c201741da83b08d2b1f346a48c54881b02842bb8b7a8607016436186bb0d4e103405584191b723b44181455195362a9c2c78a8c86073dfc830830323a2104c3bd812312b228245018a0114222d7458043039c4a418462580d90aa21dec4ac8b5d060629e453f8cfd14ed154684e8b0d1a450c0e712895f0606358c70d8ec0888b375c6914419a2aa02aa09dca35065a297a098c13b026245ea055c41901561b0c6f7840d0d8e3acc36286bb088a44dc1ca91b7210204c48a783c4888b078c36180591bde418420686c50d761a9c2228a3d146a28ec78c8a1319aa46b4332896112b20df46978b5d0e461e6c1458593205e13d2222c1e3015637bc02c86bb0d4e048c22286d30aa2282c34a8a968da72a5434a8a088aa3016436186bb065a154425784b31a72297a2a8c6df0aa11a5604b847a8aa31a148308db91c7e3894802879a888b02ac0918def081a1b1435d915b236e2f146dc8f9c88270bac50541e39bde103452180590d864184353868518062b1c0918db92422367a055c6c300b237bc830840d0d761a9c0f18413088a1a9c35d8059081a1b0c6f7906103c6104c71f8db90155111655d8a431456296415483130ef620845924413958e290455c8a5714524604209430392b2258c5ae89110bc230e20f1c123081a0df43428303083237bc02c86c30d761a9c609852f0a3a078a181c6c52351078e8b0906103c60c0a20cc6850a520fcc5cc812309860094751441385520c4c7d4419f8372067a206c2bb0819103e5028593140510363138fda86072b1c5358ab91452283c8b98a57055e460481e4255958e29ac52b8a8d14521b2450741e39c4a312c83080ab128240144ab40ab9066449202cc031015601640f1825508a6248212ac1e300b219b47ed41e380b2078c15b8255037207940cf869718e509562098fdb00b1078e729803100b202ac6d686a720a22b145348a5521de43344e64073966e335202cc07300b21314363906f16b501ce0188dad0d76447c363805920de13140f186c50d863f04222875c80b3078c01886c31b5a021c36386c50d4e01640398ac314d228fc53d8a0d069e0aac04b88011e8a2a2c18c8315144e29547e0848d1a6501ce01886c30d7636b412a91370d4e1aec36180311b5a02ac02c81e30cda095403980870606296c51789fd0ef6257c6b18adb095e))) (q (ReplayFast.packedGroup 6 0x14fc3548cd512b22d744af8d630f361e7c13986e502a62b6446a844b088e0f9c21b444b9596135403c8f1080f726545148ab1157e2a6c55c8b1f088a12cc2ff896d12d625bc6308d631996214435688bf1a5e14dc22584d50a7e14f476381a507b211c403d90368f17323c89d878b0b26375c1328a94917705744a9891317021d9c29a88bb1cea327c62588d7056e3cd43fe901c91af38945ac80e7113632cc61d896d0d36250245dc7670a6a2e040ae895301ce0aec46b896d12d630ec59b88fd0dba1c0c515882b117643ac84790fa917725b461d882b01ce265c49385cf0eba1ff4257865904aa0fe475b84f30d5222ea515d0bd1d05265e625896d1876039c415894d01120ba41a4835b19fe09524a6cc4b12d62cdc4b68d6309a229f45388ff514e923f615d87670a6a23f246bc2bb0ece14d44a989131702235c36e88fd8ffa195246bc8fd11ad244e8308927010d23f60738e25124e173c5be8ae31ca1235e3cd80e691772924435c3831a551e2e54b859315451b8e2098a79152e294c6568a8882bb262c0ae8e75124e1e2c2e7415d93161a1438b8c5910d61d8c37187df1dfe2f140ae8f9d0d8a46da435cc590d0a33b43c590a50b9d1e2e06f8eaf19911c5e34280ab81560572371c407194108a602c822887a312941f8843082bb0574317420799520f842ee8fc71c95078e4b8891112da30ec6b18ca917ca3eec2ba8b0f1cc5057631683f1032a3a12073c0e70d0a05743e9902882bb039c342815d0c5e068431683f1122e28ac56381e3148606541038a11063239342e789271d09081e48b86850c5a0fc472c8e8483c7039c3428f2502bb078c073c0e702ba4234563415d82ba290c07385291abe2b041e88abb14562acc0d386a917fe0e3c5948a9d12c227442e7857f21ed039e1e88e7515aa2fd453f8ab31456057452180e7158e1c5c3718751040d1c5e18c8ad714211b8e5158bf51566057452183d101ce2b1c8138ac11cea2b5453f86e30e2e3a942f7c3950bdd1c5e5158ab302ba290c1e88a7f1cea2b545fa80e7158e081e56b82068dc72aec2ff8663034e296472f82a903963ab477c886b03fe249438b8cae81cf39d454e8abb034e0e3c0738ac0871f0e3c7fa40e79372265c4f98abb0cc629fc5548e750ef2399456a8a9d0bfe069c7b28d5f1422147418c8b89012e393c3af8a8f1c4a0ab460d88e311d223b46b183e907ce04ac1fe8b4717ce2ca4195884501ce099a1e8cb7b0cf228ac559815d1486069c5fa899713722a3c1e88f6515ae32245608ac714fe358473286670d521dec4af895918c2358c45888fd0c3a48dc5878ca501be458430089270fda2a74712884b11ae11ca1e8ca8f14562acc0ae8a43034e2fd45548a1106320f447a58a7f1ac22e2456d8ea50552238c4938a5917ce2a745768bc487a3284433c8b75158228ac0ae8a4306322acc5fa8aa9158e25442e7894514fe249c5cc8a9c82bb2acc51589f3132e26e40ae867918b2284415d8b7b151e3b244678ac7128a2b0473286a914fe199c3bd895f12c2358c6978ca521e6025404687fd1d7a195436e8e2e82bb057455d8a2b03960f4415b8a5882bb05745158bf51566244c28e8b911a4e1e2c0128ac11576414456386a90bfe198c54e90611fea2b2c7a9895f07c212bc56a8ccb09be25a4324858707f2116c6f6415d94562fd455989130a3a2e44693878b14222b0456386a915761d4415383d11aae05721e8c9130a3a2e445638d2715821d9455d8ab3145607140e58a591e8235c454e8c971fea06841c7ce1712bd057615384eb156617fc51586630c92407c23c86e31a9e1d4456385ff155227cc4cb89b9153a3fd4565896307a20ffc46688d10fd222ec3fc82b3010a0204158838f02f216540ae478b9a4e2b0428e8b91158e1aa43b384eb157617fc331899713722d24864878b1bea3a9c53f8ad50ef62d1c4278acb12be192480f83e718c211e45ff83ff034223345ea87e90566173a489cab315762fd45548a2b151e25347b28ac112a62b1c7538be7122607140e58a591e822d545768a9c92272fd45598abb0bfe25347b28953158e2b043548ea71bea3d343ab88b1168e2a3c515866313e626e4324901f07fa0fec3718f41153a38947fa8bcb0a7e2b2c4af8447010a318421b891316b6236a6facdf51f9a39927a6ca8f1f46213c53f80f723193a9e3548abb12322564736864307c22a748e18e74929b2fd45598a2b1576198c2ff8a111e9a296418b81cb129a14a47a58b9115822b1c2298a8f153a389439c8ff4929b2a3c05c8abb14fe358473a8ea71c4a25346f88b8311ee0c746fe835b0b9d3d365478bf515522acc15b8f35203a2eb40578f41153a3e344788c3b166e25b43fe8a9d155214a47a58b9115823fd42224f4188a639d279ac39f01a60adc18687fd032614a464b83b90ec939967328df49dff037c2e74ef581123572773c8911249397e72f8a589d83062486a4eaf8fbe037a742c69f0d4612242204e7f8b4633fa73bd17715550dae1b58e749ccb249c8304e5f8552213a72ccc591ce9394e05b80b315b906463e98371078e0f3c0b18fad03212c465888e4a9bf7194c32a84091bf538fe4718be71f252cae2cc8fa70bc21c5470d895f19a92c7e8c08ab88aff131469c44e7869e00f226ec66d0c590de6377869e86ef0ddc14085590aba) (q (ReplayFast.packedGroup 6 0x14cc4ed90170bbe243436e8c3b1b4a374a479c9eb0a3a27ac02c8f51137d18fe034806d091a18fc3f7483593e627ac02c8be1137d1ebe20387ae9033128c47985f28e4f15cc49841bf837e441a0f3c023031e434c7f3816f02da334414f81e68e4b17641e54667831e14c434490d30046259c90e80c907a2011c09f8141184a016c24f8e2119d512362c785990d6d120e341883484270afc24641c3857a41ea035c2b7166501664f581c313de120c4f987bb0062084c4ed8049009600a40268027005601644f6902713ce1994035806900da199c36e8c750b1a1c9448286a71cf51c960e189ef0906420c4f94667838627bc10989db0092012c014804d004e00ac02c89ed204e279c3328d31128624448ea4483838627bc81381eb0f2a120c4ef84dd922e0572241c049009600a40268027005601644f681c313de409c4f386df0cca34c449c8b5d127a332c63081eb0bfe20ec65781c5138e120c4e1832d187e272c3538d068907406c80e89cb06fa1dd43ce421383860dcc4f741c38092012c014804d004e00ac02c89ed03d63c7c4f386650426270c0e189d309061f144f984dd00f5120e4f38049009600a40268027005627b44ed848313ae1adc73a84dd84ca245c4ef448380d601a4036876f0b1e24142f186a70d52242c4ef8685179e179c4e741c38a323c7c4f38049009600a40268027005601644f681c313e6099424141c38f2a1adc78f89e70386242c59b8ff5090736e44ef42138426147429485350a5e070c4e989cf1376350448642139e3e279c1098c1313bd084e024804b00520134013802b00b227b4332806b00da069c3548bff1ab21caa0e1d1d513b5016656089ef153a01640e189eb00d601b45e38d531dca1d9c4f38201121e34bc39586a91316277a100c9db13e644a42cc851d13a5070e54e89eb1dca2b044f78059153a354c4f389db03d6199c4ef8c59004a120c4e98917139e08a44eb91d50ede2b7a02ccac113de01ac026804b009200ac013806d0052084c4f3805912ee1aa4333872b158227bc4e1821313ce00a4015804900960134013805912ee069c3338a9d00d6019c49e893b10de3c9c4d1820113960c4c0e289c71af642f45a7405989ba084c4f381c3158227bc54e806b00da1c9431786dd0d4e01644eb8727215e24ea392c1c3153a18bc02c90fd0d49137654e8f0703862a746f443799032059a109c213153a06641d442138dde270c56089ef153a013402580490056009c0148ad512ee1374109872518720de2392c86d1e4e272c1af8b0889bb00a40158049009601340138a9d15aa25dc56089ef07520714160837913963c9c4364213805200ac024804b009a009c54e8ad512ee1bbc4e18ac113de084c0e2837910da3c9c4e58345167a1a7c6f3811721f90de60d3806b00ce07f418c89eb1eca26ea109ca9d0751070e4e181eb009a012c024802b004e00a40ca84dd12ee070c10981970326096c392837913cd1c9656089ef153a01ac03686a90cce19546bd86dd0e0a1c9402d893b1e4e448c4e54ad58d760de226ec19513862a7456a84dd101a279a26ec9c3032a2b5456089ef153a01ac03689eb09ba3b4c0cb86a70caa35ec36e87010e0a039c02d872712762cdc7938daf13960d248914ad58c560de44f581eb18a600c45218ad5098a057256accdd15a9314e34f86a30e063ec256ac32d13952b0654e8b7513d5114637786bd0d3a1d042288ab3972e331254ec67913d529fe54d8dd31519290e0738ac49423062486748d7857633c22f8cf710bc117660c485f1230a4462073c0e71da2235c2ec876691af1a4407345d98a52039c5d18913158e14d4508851d1ac229fc46b8ab30bb2290c56d8d6312be2b547a38ac08bb32b540738ba312262b1c6b08a7f15821aa43bd895f1ac6134404485d891af039c5d18ac711ae1eb452148d78ef214a428e853514fe39946b08a8f142220046cf8a6d11c6358c4938be71162257c54e8e250a7e235c6298101069243126fac5231f7d375e353874a9b2f14c407c4d578f9a3c146cb47b58b721f343da8d5696cb1f343808b649b2f1f345b28f312295355e3e68b9d1e62016a6a7c5ff15092b764da899315b91f263e486f116c92186123886116b533b67bb91de99431ec45e9870710813156161836d142a0c544fb4bdf862a365c4e64b659e0a31525b0c6771fc12d6e30781ac96ab00c44d54b498fb2285a200c29d0fc2063c8c483cd1f9e43021ebc3d70a7a392c22389d508e20fb473e840095fb201c404884715f611242278f3d09a92bb65328e7495ab02ec0734acb8fbe2f7a55dc0010ee344143b84591892a16442ee49e38cfa018e0ef8062869b0d34135499797062cdc6ee874f246d264602c8b6088ef0ffc23884770a7923f63fb8811109a1fb41e98f3c91af41843bf8ac691770fdc8b1830a8a8f096409f80468a6f14d4103441396ca281c5278f6f150901ee5fa815d01ce22ec32f86791cea254c4898245191e0aec3c5807b0a6e26cc4c889e7144a2ab42098a97156a47d425985ff23ee151c485892512d6255c57991d71b9e2bf229bce75058614dc4ef8a93155628844d7898d231e1b7c67f879b069225b44b5896f05d2358c59b88bf1a5e022470e853f0a7a38bc26a8d1707a638ea29bce7504ca1aa48cc8a23152a263c4f189b1089733545e589591162) (ReplayFast.packedGroup 6 0x147794943800a009c5a641d3804e074a49cc02720e9243e0139072920b001474b4267804e001413348af800a22ba451c005114523ce0138b1a8723001401383909173001478548ad800a3a72454c0051e2121760028ede81c7001401380e290ab009c0028e42906b00140138c1c903b00144f843e3800a009c1f14815800a34820d5c00503551fd600287f48017001400547f1800a1fc23f4c0050fd1204e00280271c711fb600287ec8fcf00143f34811800a009c56c4803800a009c40e47f9804e001465b47f7800a009c3fc47e5800a009c4094055800a009c02a47d1804e1fda3a7c027102900e601380388e2b009c40846ff804e2bea36ac02719151ae60028e448d6f009c589463f800a1f922dcc317144628841328a248af72974684885c8a670d6c89142b5800a0ad2253cfdf08aa3a12246cc270e25114625c85a30d91112e0b58f9a889345e45344415958a29a455b8aaf14aa17fc04744138d4a121c58c44018eea25021b5cac9157a2adc5578a27158a295436f81cb0706419a100c18f0a3e08047df434ba142011a121c37104f6090c7ee427784ee416a1a3c3711b9641e2197c32f066e049c7b1427f85763aaa124c027000a12cc3b686a90895090e1e7825704f508f63e685b90bed080625590e30802055e2db85bb00b5001600289b480373b5c2fd40178c9e1962003c40715a5001600289ad00362f9c00380171351001600289b10cf22c5c003801b17ce1bfc4d3401b800a26c433c8ee5000a26c433c8bc7135a00144d8867913721d8c4a289a7000e26a42cc801b1c9630ec4b689090fba1f4c4d989b72042326c38a8fa6802f005c00d84fb1f1a16645aa89b8800f14740028935136100164da8007000a30b44d4404f8de22e7488487b080330d6c15c8cf9214e1eda00ac5111eb5001e4da8015003226e400389af04ca013a00cc007135e006400d80310f761f0c4d589b7136619841a38ff4809f1f4c4db40158fba26ca003c0051b7226a2002c9b5000a26e400a8bc6800b26d400d8157135612e400b85a309fa23d44948c3b12da23c445f8b370ee6013c003800512ea08044d99027136e14f429f823d0c861dfc35a86b3024e266211ec157135612e400b801b0b4613f461d896d11ea24a410089b3204e26dc47888bf166e25d4013876f0c861dfc29e853f04921124093882c82af26d401889b9002a18dc73a84c502ae14942b0823d136609fc4db8265048509fe73a85250fa20daa121c8b9135d08f65a98e7482af00c44dc8015135a16640ab88f5187624a44b68201119e26ca100c01900361b7c808864c82af00c44dc89ad0b32005c00d84fa802b26d400a868b136500560ab89af002a26844da8201135a1f144dc82650af626da100c01b0032197c0ab89af184624a44b785ff13ba1d3c25c89ab00623c244dc41578d0a26d200ac9b50cbe006400d89af18462494496891b10061a4434589b3135e197c4cf8015187e0c64354899d15ae26da075c66f080e3b4c32c406d9a5228da033c6bd204e1f5c5a88a3f0f1a2e5c3eb86bd204e129c82b8aaf00da2adc0338a270d1e3f0a033d02701d6019c56240eb972e1f5c35e86f11669019e0d380eb204e1f5c50b8a7b0e222e5c36a806709660d8453482ab08860d243ba81571516213c44582d920162e5c253902706c229a415583490fae285c53d86bd06960b7c50680890a3e44bc74c4157804e409c53487750cc6069c31b82ab14f6264c388877909d612c4442827f109e38c445680671232222c47889250b46080430e8af706960b7c8eb91fb0d72024411e8edb065e055c1d74201804e072c2d187730966198c1548313034e3be442988f7109e2e4c42a887f10da22644458f6f115207fc6b782d905ba007c121812d15f901b63eb806c81d71f5c81385ff156e01b633a845080d32c3c05e8e3e80cf2a5c8138a988097312c025922d213a0354154860d082501667fa84128097173c025896d12d6333c7938414809b42d4546404b95c639443cd404991b610da015cd0b069e257c4478cd280530efc0ec821c801b009c0068bdb0041009e014802700560124025804d13d6019c4f6863f13de01a44eb86b71cea01642928d0311e6080202cc9eb00ce01a44eb8e750c7e27bc35b80eb13a601240258029009a009c01589ed00b226fc4ed848d225224245ae8c9b0dbe47744f34069906a18fc4f780eb13a627ac02c89bf00d201b429c876f097214cc4ed848d237e178c4e3890d1216358c59b9097139e1dfc7278c6f06923bd44e148f393d6016434689be906b26ec4f58059111a26fa31fc9eb0fa601645d089be8a6727ac02c8ed1137d08064bb826513cd03ae02c89bf172a27aa033c8350f2a01644df89eb0cf62b044f7876d11e6274c03389c30ece03ac4ed8201091a18fc484837d16ba42dc3cd89c70dba0e0c70f89ca81d727ac02c8acb137d019e02c89bf13d63d4429789eb00b226fc03389c71ea223cc4e98835158227bc3b6879513b6080431f890b06fa3c9c6c389ca80cf23cc4e988350f2a01644df89eb0cf6019c034853323822c5c7a889bb040202e418a80eb121914ce47989d3158227bc41a8059137e27ac33d89cf120a275c49389cb1e4e0d3c1c1896b162a26044dd853313b5241647989d3158227bc41a876d00b226fc4f5867b00d201b42d18cad1376)))) (q (q (ReplayFast.packedGroup 6 0x643e3811f00ba0e940af82a480331f1c3e28bb919f200642258cda83ff090c54881ff17d2275a119c6e7046507fe1218a910fbe28d40ff8eed152d07fe0ff85cf01ce14bc388832c83ff07fc1a4852f143a03145498989146a069c3c78a9b04862a4407387df06ba1cbc54b906b0d5225f418c83131406292c0e1839504f23c4a397c24316ee2a42339c1a705520c4c16c890117c61ad414141ff931228d41218a910a5e28740628a9316a22f8452586730d4e07fc1be872f10e507fe5a8824315221f6c3398de7031a1b0410883cb05161cec0ff83a9152919ce60e87631e2e19ca3b1c24315222d443ed91850dde0e640c48a9507960a2c0ff467396a230741218a910fb6308414581ff152a19cc88741ff931228d42978a1d17c2292c18982a904862a445a88895018a2a4c0d387630bfe072c0ff886d12363ab447b8d0d14e212bc1f085251241308688c84a309523b0402d4c1d808a08bc7424be184862a445a887db06f32f141ca837921892d461218a910f1e2a6c0628a93152e1f7c073826519922a524c4c24315220ae41ad8bd51bc22fa474a48958a5e28740628a930cc621ce76a8a948f1f090c5db8a908ec7039c8308bb71c4d090e1218a9702763d2c538424381ce031454982431536099454a813b128a29c223cc6e51021090e09d908d14e104ee23c84cb0bb614bc09d80f1a04e1f4c1b8824310e604f4078413b81ce11e4297902702761f4c3c7447981ce1d8c52580c51526132c2ed852f143a2a6c7328b511502312c7128f1f152e2624354906b146a408477c8cfb164211e44db88949313132c297807a8ec71d8c4c48b519a4e2a6c07380c515262a5c28e82650ece19e454a49898ec614745c842079ac630ec103476381ce03145498763152a262454d82651e3e2a5a4c4c52f204e1f4c4a98b508ec7316433c84cb0ec62624057852f01ce1f745e28bdb80f6348a4c4ca0301ce2a042ed8e250996312c0628a93131235fc4788c3b17062cdc486896d1c8e2bcc5ba8a9b1cca335456d81ab12721dfa297c52f14e2329c5d9452f8a5e2234501452f8a5e2e8c54d4b67999630ec6b18c610cc217fc4c484b1195232947b78e4707ce02240468095149644cc10281a1190d14be3488bc717661474540852f1522031454980e71c4a2d9c54a8d53152e01be354806f19a92d9e07380c51526099405d8a96881f41943ce40c58c0e2d9c3e387d30fba1f7c073906115362a5c548891714e203142078dab146a048c5ca8a03150238945c681e30f361eb65c186d792162caa273c3890dad103e5b389170fba1f1c0ae40c5818a2d9c48b87c70fba1eb403d40c58b9e2d9c3e987df122e29c45488a9b0f8e41840738a351a163c9c4af895911e225ac6b180c5150238946258b8d1afe26041398bf314ba2c3c1d740c597b628d42e784e7018a103a273cb670f8e039c3ee813a818b2d9c3e98a9b122e342c4af888f14e2031422c8a0309ce292a207cbdb16ce1f4c54d85cf0fbe245c51a8d0b12be223c3e380e71e4e25ac155834f14e21f7454b8a9506061b7c317912103420314669840e97b72d9c3e380e70fba1a1c09d4b6b96d6347a5e7cf030f8a0e846504b6b99da32d25b3cdef16ce181454b4b679b421c445b3815c96a304ec3c7ca991e1e0d846f2813722f51e3615c8f2c8d2f1f043c7878d0d4e285c5b48de5155e048409e8b51147e2d545648b6b07363ed434b87b096d72adc2ff8031153229ec2598a690eee0f241d089ef1232238c587842496ab1f045a9cd1f196a4424243848b13792d463e0905c839f200c43381ce85f31d5c3a88b4717ce0be25a6c31716492cf645f88f0966b2e5c8764b338fa6301a58dc03911912c5e15f8f94962b0fcc7514b13832a1a9257ec58d0a2643d246ac8d5086d06463e98c070321172e2e590488323064443982571aed2bee15b8eaa95f3028c8554af78e061a9219ac785066a2ba23b5c76b15112b7e5498df7149d2b764bb853e8db313a436c8d7691ab23544084ad998824432565c0a52462011a560cb6b0f1a15f45cb4a9d8a5613a24f9c1b117a927c635c879e93df112442749ed954a2a2c77e858f00622a624f5c8671005105e513841714a90dde262837693cf0aa41578a41177229aa17cc2f909f1081e488820687b308b40234049917e2cdc3bd877f0a7e14f435886af024e0f6423880390091277e3f8884c939f409c3bc8ab50bfe273a463c8c714ed27766a78a8693b7092455549ab91fe257c4b6853f0a7a27344d549d79da22ddc03d49d38fce1b524e7caad204e2ac24e5c7f90da9271e51182651441270e84083c6804f009c56e4861804e2182416c027105923f60138e5a800b001401388fc83c700140f14009800a009c00449bf800a009c72945ad800a009c2d649bb800a009c7094733804e00143994283800a0a0a4dcc005004e30824dbc0051f7100de0138036936b009c64649b3800a39024d8c027000a3d724d7c005004e384241cc005004e20e24d6c005004e3af24d5c0271a2d240e01389028c4b001401386249353009c71b43af804e0eba4d3c0051925081601382049347001473149a1804e2be24cfc0051979267601380052341093e0138005049d108e002802708451096013800508490d6601383589333009c0028eba9317009c00290e092ef00140138e3a92eb) (q (ReplayFast.packedGroup 6 0x9542228a4d056e1f1c7198b390ff9111612a84cb03fe19e473a80c509662a7c55085ff1e3e1de46478c4d0f8e359400c8c2d167231942e780011775095626581ff0cf239d406284b3153e2a842ff8f1f0ef2323c3488a1f0cbe2a8c3548c4d146e095477c8a4c83ff3c7c3bc81ff178e323a12acf1f15461aa46268a37088a14644af8781069e095228cc51d146e318461f8bb3143d11162598f1f1546313454182fb171a3edc50242fb8bfe1aa447188e91ac6213c594895f17fe0b2c3c041ff9e3e2a8c54f86a9189a24d46328535140a07fc51b9211171909560fc85ce83ff3c7c5518a9f0d5224d428e8c650a6a07fc5be8a4c83ff28140008c4d1ede1fec47841f999b61f1c2e181c3178a123c6c14087810e37bc5544087940a2a842658e75018a1c443ca8eb102ba13740438c650002297c67f8a37069206fa043c4eb18ca36d202ec8e311163a02026c373007f3c7c0fc8a7d007e2ac402e8ac7157e013428e8087154e24d455c8e75088a1e2c12a866103fe25b4514807b0c5231843568d0c84ab2e5402640878a32013604381f9009a249c02e8ed100f644da043c1f9009a249c73a805d158e2a348ae8aa721f60bec52b8c59141e095405c808685f7249c5768bda809b01745638a8d03f2457455f891314fa00fc55881ff009a0bec3488ed1154e300c55c8a6514ae195453f8f6f07f2283c6d98535040e1e6a32ac8f118762e0c4b68ca909a20f9c4d742fb80ba2b1c0268abf03f2244c53e803f00f6290417d8a0f012e1d8c58f86548ec707e402e807b148229f417d8a0f012e2a3455f8ac7009a306c1fc86791b6607e402e8ac7009a244c01f8655929a1e6a103c96d040e25c217dc2fb00ba2afc01f8ac703fe2a345588c5905da2ae217dc1f900ba01ec0ff8ac7151a2afc4898a7d007e2ac40e28b390fbe44dc55381c31806295c55c86790cb219541fc86dd1b1e0bec73c41c78dce071c3c141f99e9607e2397cbf90ff2478a043ca570cf6017456385cf010e45cc4c0871912da0fe46678fe9207d114e566846e83f3251455f81f9141e00fc558805d158e265455c8b1f0bfe198422981ff20c2425c5148763151a2c04176896d0392332c397476397d20174563803f0a5207e484b80251452114c5588abf157219842ff8b1f154e11144b68ccb1c0632bc41d83f914ae07145af8b850eca070c06791150baa0adc2408d711bda45aa397d1fb166226fc73c45eb893200e447044538a522ecc02e803f0a5213145588abf1572198458f8a2908a6290489b85eb0afe295a2f5c5ff1dce32ba0fcc88d191219e40fc8be90a5a357c603803f00ba17ac88a82b701462e7c75545eb957214b46af8abf007e2ac402e8ac703863e040e28a8d05da15fc54d41f9945214b401f8ab100ba2b1c52b85eb1572072c0fc8c07154e1f7455f883b124a24a44b78445098a03dc4488a408bcb20742f245eb8cf2322201fc05d007e147426e452f8986415201fc52f1aa6017448b89130bd6295c5468685158e05740918a0f01723b94553803f11e230ec5c1896d0fde45cc6d5909c8bd7017429785518c0a084c4a2815c8a5f01745638a8d0d0a048c50786051dca245c58f8aa721f639d453e89130f3625b44b88e1b1222239226ecd5f1b6a137228ac7e9198d0eae01887010caa194c2028199163101765e387c500623c0c2a88a8d1aca00c406284b90d2228a433c8ab90452295c0e58685156217fc34585290a6a29f45078b211ede02e418b8a4111e237c402e89e711ed08a63e38bcf1e7d01b61d58e1e8003163479f8e2501ce000426285eb13223a4c3ae85cf057606cc06f40018b1a3cfc71280011aa6163479f80e71c4a249c114806d00021cec5328e510b1a3cfc71280010cf6039c49385cf1e4e25ac57186dd1a7908a628a858d1e7e389449385cf01ce1db411490eb0d5214bc1a4836f213e1df421e895916fe1cbc8fe855b00be3bc40808a5b13923942397c58d1e7e38943bc82bb0452039c297909f087a0d24000875d124e173c1188b1d110e216435186dd1ad6422463c8d691ca117ae87585eb128a1cba39dcd330b9d1cbe3ca8e250b1a43e41488265119e43d22f5c7951d263892297c0010062354c15d82e7036201ea28ac76b15450dde048809913a50dae50f8a1b06cf16642c780e70062031219ac36b14d109361b882b9066a0ddc4978d77045e0d9c1268c5086ef0ae470c8ae8866b15ac83c811705820dda116ca170986145419a852f045a24ba297c5150a5e4234534452f8a5e137c574822d20f210d45cb452fa1062d2406f44df814217aa24ecd13080e171475a444b8eaa0ab430f800b133508b62be8d770ad608b474242a5951a2a145448b591fea421a13cc405094210ba121c00b11910646011811f00b6076c0c8804707de10c422d84de843b03244ad411f8046047c02381d70323086c129821c823f0fbc24e843081e32a64062c1ff018a2a6c3dd852f01e228d48418f031e7e29c4540858d179e292c5908ad7140503c63e28979032203c2062cf1f152e07fc0628a930d523c0c79f8a810b1a090c538811f146a2f1c6b2801916e6257c29a867914062d9c54a411f83fe090c5388f031502047c2e788011f6e280a08fc1ff1e7e1f1c78f8a970a5e28740628a93063e047a121d19303fd047e66d8701152a2f3c1c88a4a80bb) (ReplayFast.packedGroup 6 0x2c6c1f642078ede12cc478890b040e13446b182fb92be04ac4ec870e840f242c47880990e1e0d541034095807a1114025888d0a3100f62008001009600c4062876f096611ec01e8a2d12fe28cc7b788f1170622fc26884cf0a7a02341e98447012a181c4d14095809600c4062876f000212cc23d8401007a28b45198f6f11e222fc29e84cb1706133c22384d1012a023459b891b12fe111451d922b14720c747fa916d000a02ec3b48a12807b11ec20084450002012c01880c50ede12cc02e80971c9e238c4768b4717ce22c44228b9b066214fc3e382fb18aa27d47a185cf19b633e436e8f9b028e00f47b78c1b0b2e133450a83fb0d6e14645278663203d00f6524803d06923b5c78686f104ed0bee0258031018a11ec02e8e4f11c62f9c2008f7f05f62b7c54242fb809600c4062847b1c9e238c5f38001099610043b787c70966111419885ff05f62f048b68d1d05462ea466d839b1b923e6a23dc401088a00040258031018a1dbc25984cb13f628244fc82a908f6170c50385ff0d2221444af8ff522da1f0c1518c57175244246e483b48b8711ec7bf804a88f727e44bd8a01088a282420089fb0002012c01880c50ede12cc23d805c8a6f00c406284b313f628244bd89f908f727dc62a82670a32281a133c2a9083a17fc79981a711ee20a43ac884f17920ff443688f1124a2ca45cd88e307d2166c491923704cd11160258679178d1006114804a84ab3fac26742078ede12cc7b5895f12b2258c6b188b11222133c29e859120560f4c72441ff9c962f94627901680973c7c025407996ba22c43cf80790f3507d62c98b5d11621e7c1398dcf0a7e054c4dc407984e614f429f815308ea26e2037c1012189012e025805d0ef2132c489806f000201e40fa8e75018a312c1038255080225ac0ff8b37117e0af43bf8bf10a7d100602e804b00de000403c81f5040e09542658e751896039c3bc89130f363c6420084cb1cea257c6b18a3d0dbe048c8d74255899639d462580c501ce0bc43bc891319ca2d6412a82730802257c4ac8d6318762fcc51e8e4f14ba2c0441c44018efe342c1a48db10b9d09562658e7501ce25b44b58d63166e28f484781e2840f039c03781f5099639d403c800100ba1de4489837d224a25b44b58d63166e28f4847820719ca078c5ac420781ce1de4265891300de07d41be912500960e540ffc4cb00de07d473a8c4b00f21de448985cf01be1a1c80241f583ea039c025807914ca0e5469141f5809601e453281e501ce2d3c39d4079809601e40fa867b19cd07d6265807a80f3132c03d804b00f21a1c2eb407980de000402e877916b2223464f893700ba1de45ac84cb1cea312c06280010096039c489912519360df45d680af1afe195473b406f899601bc5ca807a80df2dec037895916ba257c6b18b950096017407387790996244c73a80c5147a12cc2c9807919fa46ba037cb9500962dec03780799f023bfa037c05d01ce1de426589130efe0d240258e75018a12cc2c9815d19ca327c8968e4f11c643144588ce880b301e4092810e8097016402e804b1e3e01ba043c317034e46ea037c0e7099639d406285930ef2244c0ae807b11363394154806f01b20bac4e38313010e099436f81cb19f6263467f879b0f061ac4357835712e20e241c588fd102a31aa043c98f13b501be3bc889b0552164c2598c9f18aa025c56d8bc103ea3eac23d874d11c62e0c307824706ae2d744858087155901665bd804b01ce1de426589130002354c03d873b0d36132c02e80e700de012c6a9807b0e76249c06280010cf225ac02c8b370a6a0bac7fa8207150904ee32986590582066436e87031902383c891406f8096132c6a9815c80972e5402e80e7099604ec49380c50b2607fc3bc89130096223402c869a80972e5402e80e7099604ec49380c50b2601bc16181ff0d221de448982a30fba3d9481186dd0f3625b44b58d631876012a09dc06f00ba039c26585cf1e4e25ac12a84010b2604ec5338e748803147434682618a3a173c07389350801095602e806f01ce342c4af8d6309963c9c4b5890b11e20b0c3488001139a350c9168537149101be0ff87790996244c073805d111a095473a89270b9e299c00080bb04c212c403789fb1c0e281c157860d12d509865448a49150a20144e6406f84c2294c0378a4e84c340644e64255911a07fc348805d01ce1de42658913018a164c05d8b8100b21e7c1be826104aa45b44fc8a33173228e2130c0e70b261de426589130b9e381c4e68a53149e2e64524425595ca0d6c15c904680b3132c4b6896b18762cdc02c882a83ff02ec091869100ba039c3bc84cb1226137428e800104c239d462581ff200a09546d5894083ff132c73a80e70ef2244c0ff86e284c3132c3b8916d03fe09564fc8a33145a179c4788f6e83ff181c0ff89fb1492078c2f386d7193507fe30381ff012e026450081e30bce326c6ec827312161b9440e85e083ff07fc50084b1136e32920ffc2a916420c5413089870e9a24344b6812b06aa021e13989b280bb132c0ff868504aa28dc2228123140a2cbc0438a4d05520c5426e8db918ca00046c9805d17ce3dba043c1ff1e3e132c222815d0246021c551451980621c5a222cdef03fd09560ff8685178e07fc3428f1f0996317403d40878426021a0ffcf1f09961de40ff8679191e))) (q (q (ReplayFast.packedGroup 6 0x29dc7c280e72282057c336813b03861bbc0ae41c38cda34dc6d38199103e1a920afc079124e04f401f801914ee3e14073914114e603c43b78a7502be239c34d86a7215e25aa0afc6dd0dde45fc3548a78826701e449382b906b62f5417481950e5a0cfc0999084827b341c03c8ae90fa62704582813d0b021b2c813827a80f342340af807919ba22dc2628db102020d2426c80f1095e19040fc803f0ede000479f80e706d2070c7ef43698d4e397434d41c381ce00043b786dd08660da42a2415f80f2337445b84c51b6204d408e815f0386136429287df0bed0da67e9879a86cb0da43c38d77045e0d0a19ec22f22dd0c0e231900685af12e463484f683f3387c03cc1f9067a3374262908500863a1484691f900f20d943818303188d01e666e84c307361314846906101ce07e484291f9026e04c407884af067a040459f8413086611f403c8e250a8a22fc4b5869a83f308dc0fc8b2323f107e6700917b038608dc07886a7160a00fc8fc839b06be0ee484083b705ae039c5848de708ba1b7485f87030bf245fc64741c3846e3f3c25340798a4a17d202ec6ad0afe07e402e85ef007d017636c81c300ba18143568419046e0db202ec2bd00f21f7402e40798db21adc3bc80f101ce1ab43c580790c83130c66e4079872a1de4073877305e20c7c32084b900f225643bf83491b611b660f281c28daf130c69c46b797d21ab649386ad03f217bc01f801916f636e469382448d5b1324671468d8b9e29a2343cec70da919ee37f8ffc8cc31e447fd869e8cb70ab43f646578dba38a2314c37d057e3612307c7c11a3d170e1b087c1073633e43d887a31f35165e323864b0c060ffa2b2c7c10a932e74782895c8a8f117c44945358f821b0c5b48e6f172d14b63e090ca8a4f09bc4dc44238dc2108a28dc497101d136e1ad82b905d1013e3e5804e89b336c445b816b026a0472256c7f70dd9122615e88ba89070a8c2414475894a2e5a234c6af1395111635986fe82c30adc85e83c522fa058452d440b856e33c42b9893108160edc6cd440b856e4242143c18f0a4e1c9c84f827e843b31b43fc89a88323368c48340638a56137c10e82870046064408f84c30a92018c20542878a561a3c143421d830a0872218c0bd11e50eae7af8802825b04b41ac43798e462b444d042a5877a0bba0b4c67509561f843a04163858241f209cc66f07e618c40cb875d07e641043378631185645541bc84c50326065463986dd027205a436c84e9184e118c2c3870102c505a61f9866f0c62064c639865918561b0c29485230dba0fe41d584c3098a12bc8308871158a1e6c4b68c3b09e62a2a0b1c75b0d4e309c7e7813710e2037c1a28a6d19f629aa09cc66f185645541f98631032631cc26c813907e61b4439880a11b0104e626c91550cde0fcc615813902d2330a09cc4d902721f1426e413987e641048aa866f0c62064c6398f2b0eb630ac0b186c51d66151c09c83c482c7136426d915507e619bc3188379032631cc6e18c2b19da3bec0b1843102d30a94012416382c605a46d6819518e21cc425685470bee0d1432b911e86f30fcc0dc863086db1a8c34f915f0912320218dc1b30ce240d2138c2a30e8a235a0e7c5ff184609c40e74143828614a418d8d6514b10c6e18d8a57211a050a18dc31b02860de452887791e96159218dc143063614a426e431b82860de418d836d004a1f14342852907e62b3c58a8ee1183e116c7e84143888a291c00c8a570fa6050a222c37914a2293c523801914ae409c529804d149a0c6c73a8a4b088a29246018a590bfe12cc4a9865b145a48b45228b930eee4692222c51d148e00645c88a56880309dc1a14379928a291c00c8ec914ad02ce15680b3011639aa1b6d097148e00645d18a568637316418d836d0fba01942968b91122e226a1b6cc0706372ce45238019063506ae3b6890d12be25b409585dd0ef61dfc0d5844d127108f628d818f04790cc60c7835b072a0f243f0824a85f31c243db42b1855220da152c0a11d650a6e34083f30a4612ac8aa8d80850f047c14d805a850b12a425190bd145d081e1e2873d079107a62d1824882cf43347c7414b86da3154509401997ea0062062c1a7110102560f48285050e387a02ec39506f20c2c1af8167116d012e2ff8094807b11a423a8d908033052c0258d650a6a012c5e387c700ba00c4062876f080211141038001003200f42e78ba10d0a0a943b782f9056228245cc8aaa85f3293c5cc89fa85630abc7fc8a071442260c56f403d8b9e00c406284b3156a2a2452982eb14160c745e385ff0d0a2ab200cc03d0032012a152ca49150e261c54289dd0129081e025868b178d00f601e814b9e06012a04ac76f09663fd4354866112be25847a98c45199634bc13182b107ce0fa400587e90e42236c4088595086e2f2a01ec4450802012c01880c50ede12cc02e8779000200f406c809506621c44152814b145a28ec4bf922b14723fd43548ff90cc2257c4b08959179630ec4cf826305f211c42cd880282971dbc259820712be25644b18d63187622c44888bf709a232a45878f8d0a7a14fc2f0857508f6052c90689df00b111ee7258b0f13aa07fa103cff5131a081a152ca4914660a944ee86fc866300f417588a70095099e1898266840f1dbc259820717062cdc45f8997099e276470e853d07a6) (ReplayFast.packedGroup 6 0xede00089ec876b000434b4391800227ba19ac00106690e060008448804f0004013436d800210521b5c00120d90da600087a686cf00042e3431d80022212189c00122550bae000916485d3000488f41fb800207ea157c0011d850a460008dea84c30004513424580022a92114c001132507e60008a548387000455e415f80021f8a0aec0011515052e0008a7a8293000451f41438002283209ec001156d04ee0008aae82670004349412380022b2207bcf1d073a3f12073c0cf180102ee13983ae810314f42a181552075019671584b901021334429887f0a7d013e25c8f528063000403280e700ba1bc401880f115862abc7be804f01762a2c55b84b90bfe03dc3538d11000211247a940f79a6a000403280e7155e02ec55b85ff006203c40278a8b09721bc47be805d0f921124429887f00f610cc34e40e78de21ef435e8c0f193a2e5c06ac4550d3902ee02787cb0f921bc437b909521460ed2043c00114aa2a2c534831d1419019603286810d76210a03dc001006203c454584b913da017429e40658d76446a02ec00100ba03c43b78ac280bb00c4026876d148501360008ac280931dcc2a2403f8a562c5200cc41d0bfe0b5c47b8853179202fc492887f07d2208c46a853c80030134000822902850006032804d0f8e1f1402e8bc70d2219e434580e70092271459c803f0032000409d404980ba01343ca80e71ac201945e3868b0cf21a443e387c501aa01242e780f701762b5c0918da900f628cc4fc922b063901ee3e287951ac236a409d8087140a01ec50040879642021c542412380ba286c1b589f714262c8450c40f785e22ce40a540e79e06013205dc049007e0064213407b85e20354590853680cb37bc026c05d01ce0134032814300f618140ae407b8092173c1c186851dca048c6028db9007e00640008a6f13fe2d045ab8bdf01e22aec51840658d0a039c02485cf0aa218145ba8db91cea057401f80f1003229bc53b8a79160225ac2eb8f271461013602e8133017601ec02485cf009a3b9406f404d81ee01ec02485cf0d1601943bc804d01bd01ee05d8f1f00f502ee07b869101762dd403240f78cf203dc6a98ce700f503de764803f003219e47728a7301ee29bc07380d50092173c51880df1e4e077c15f896b17fa0c22099c05d01ee01240a181331d9200fc00c8a75027a3b4476a89d722b504f602e8019130a29bc07380490b9e0e0c157800114e626044b6896b18762cdc45589e102923fdc36a8c5913fe269c6594133828603dc0738e7501e2312c099806515ae0dcc712813b027a27744e7895324561e846568a071806282209ece751c4a312c07380490b9e023c0a1413b9cea312c06a80490b9e29bc4ff88c7063904ce07b8e751896039c02485cf204e2ddc01f8e250032231c04740f78a3a2e445bd8d5f00cb00fc00c824480bb0174294919300ca425c07b8be921920094099813d203a2eb406791db0a263ba409d413d856e425c86480250a521d9485e83b92092100c24082e91bda444209dc5d50902064c6f6910c826703dc7a58b7b0a522e4448b90c9193e00fc84b84c301ce035402485cf02860abc1c18133156a2aac51186a9062e1fec77b413381ce01242e7814307060abc7a58b7b0a5203dc5c889172192327c01f909701aa04cc4e386df207904ce07380490b9e050c1c182af1e962dec07b871b0cbe14a45c88be9122e432464f9097144a2ab40e58b4d113a333c494896d184609841fc8afc81ef425c7a58b7b0a52423426e8ce501ce03dc0248eaf0b9d03de0248b030b9d01964a291930a523d2c84684dd16b1017602e89450a523d2c6098d650eca2e443ef8c8e80bb13ac2ed80651e9614a46098945172235943b380e70cbe03dc078813300ba0baa099c4eb0bb603dc29480490b9e425c4a28d650eca037c15b8f4b162e064c0cc8c9707720c2c069805f22be2c6207bc5290092173c84b89451aca1d9406f82b70ece03dc1488df317d62c5a02ec03f06ce035402485cf0972017436f86e5131e2aac3548ff5215e25644b588b10fde14fc071810d065222a47a9405d81aa326c02e896d12d61aa435886af199622fc4c68aab16620d9c06a80490b9e12e456e40799e4e25ac64d406586ce035402485cf028601e403280e707061e7c4b58b37180e1f746448b33007e01942ed804918b21a44091911304fe03dc1a48e6680f3425c84685291e9600940a184eb128a01e46b2803f0092173c0738c9f017216e422940d58092173c3bb877501e200c452140b5806203c2055c2af02f202d41c0810b0602333c41240798a521a1458a405d8b2642bc72a4049815601e4024805d0f8a1f7c776815c81570124026801900f2035202ec0490fbe01e4024804d003201746648a7680bb01240268019176e1f14073807916ee4642024c079124e03c402e8143063e04f401f80190ede261406a8a190276012453a81331462467c1548313072229e469a80e70ce60d5c1aa828312362cdc7458d0d1fee00e44cd4049827604f401f801900f202ac07380490dbe181453c40ab827618dc09e803f003201e406a8518809304f401f801900f2035402e813b233a050c50c8985124e03c43b791410f3625b44b58ccb0156197c33f864b195e29e43a98048815704f401f801900f2035409d8637124e02aa09dc13d007e006403c80d5124e)) (q (ReplayFast.packedGroup 6 0x33043464115848a1e7c2c683b70b263acc26381150ab10516353837d23f21e7c3ce8c0b0d1a164c37387e510220d3c4e890dd11123acc426887712be0304090888f1d9e0b7a09ac24500ba0f3c1e68fcf04ba0df48fc879f06f616341db8593026a131c2ac40ef8d8601340c3805d0386290c0fc8149062a050c24986a70002063c077805b053205cc4b581d9078a0df40a241d98d4e0524361805d030e01340fc83150286063c24980ef00b6000414c817312d6070c5218cc10d1a0e0c0a24173966e3c9c3be868d06920e5c1e241458f3a1b7436f8f91027903be0fc8149062a050c0c786c3009a061c02e81c314860aa424986a7000207ac0a381d901de0d246d7895f12b2333c5ae86c51d66420409a868d0706105c6368eb918161634401817310ce02bc0e8830481df3acc0fc8149062a050c0c780010926061c52181c30d86017402681d90d4e01cc4b580cb02ba03bc5718fb30d1a159c35640ef8dbe04f4866815d01de0e0c3cc869b0d1903be3cf8f8f0b1a159c08a814502e603bc18d41d986fa47e43468f2712d61e7475c86dd03b204f2065c0cb0433147c4ad4187830e1b341ba418789264424000818705461b3c3e584f4830f124c88481f902920c540a186a70002061c12286690b7a0eb43db82990d12087c3158218875b0eb43538001092607e40a48315028644240c382450b7a19a42e4829f05320f0c02d80cb02e6161423082188b0b161410445c98d4e000424981f902920c540a19109030e09142de86c5177e06147d780cb04ba48bc0b9421980461a2410c43ad8d4e000424981f902920c540a19109030e09142de87b322121edc2e68299078e13d487283ad1902008c6a645bd809a02d432189631222257c61d8d6300ba07e40a4831502860aa4303800102ba12e47a9803f006e052a0c3c18f0f9a0f34289829900b6388c0c344938d4e07e435d871702920c540a18375092616f42e44651853e09742704493809a01740e1824503f2052418a8143055202d4030805f0c0e000401186890a5e052c249870b20fd124e25980230c86258c48889611a5e257c61d8d63027a07547a9828b006e18e40ae84930806147c21743758ca20dd41da47178d7607e40008a430e2e052418a81430d86176c353805d009a057c66a895916ba3acc0c5872d0f3e27341be868d06be0f22396c5db0b1a0edc2c9851f098e10fc4b3814108d517960ae859b0bc91c6e0118689093e14c44b38e211b991c5e759824503f2052418a8143031e1aec0e1805f0d4e00040218717004614c47f34717800209143f5804d03f2290c38b813d0dbe34ac1be838323521a3238bc67108122b4a246c047022e15620ecc1d91ee9028685880a109191bf61ae835f2161151621e846a81fb03f489385f685c70dd4171452f8a5614bc2a241838a56060a105c51f098e03fc10580f118f637fc21446f7887e1a7228ac5151845199633282608de315842629058807f1a2409c8023007d1bb61fb854b0615011602280410b051b8e0c986328dc3158c2b3804689071f8424146cba3f20f2235ec7e10b6a284235bc4a30b6217e2356c1190b6a0d043ad85588d2f12ac692462d862a050a1a2c53d1c1a17820cbc62f0c5a065448f845f0f0e157409b819706891a4e122822902ba0edc4f8429383960a4a33cc5710cf11a461f9908a802f19bc7148407002d02ee3ab875102ba0edc05d84f68d17164c0d5468591c6164c5ee467f8eae1d442c991170f3519e62b780468b8317042dc805a8ce70c640a1466d88d645d407846558a563042302c10b020f041c4e545ef87f60f9c58845d78cde101c6b645d58fd2233214dc29b081a1b4469645cf896640322e4c49f0a62410a226c723089a1ca22e3c8fb199a2c022e2c5b103ff10fc23540378b1e07fa019c5a3006d00be019802e81031d5c040424b872a092a2dbc7c1158114662db85188b0f01046a245398a72161a2c4c5390ba9160e29c85888abb14e42c1411d8a720472264c5390991110629c844081e3157407845598ab203c22b4c56901e115c62b880f08a9f153c0784115822a03c208bc11701e1046608c80f08aab1554078456b8ad603c22b7c56f01e117062e280f08b6b16d407845b18b6203c22d7c5af01e1159e2b380f08ac7158c07845618ac203c221fc43f01e116e62e080f0887310e4078443d887a03c2263c4c701e1131626280f08b031de402e8ddc8aff1de402e877e801f1c440914005801e001201bc4b90ca900be017803681031d4404041c78712071a0f3c52b03cd157e7de87328ab71dbc5e545579fee2672138c68f04e110c605f8430893b1274743411f8a56047a015c2ab0055154e26185d28aa3011459a4377801e0dda2a2c1391629000e00189be802300444d845438d12154a29bc7731cf1004e00989ac8a67004c4d1439d873a3672073c2bf01cd122685e848889bf14ac26f42798cea09e2294c01110c1149615c85328a3b130c4604519898627f2289cfcf19611036295840c84fb1efc13e44dd8a46306226cc6892439129e2918f38802b130c00a44818afa10d2123c24716b511f63638954884f1bec213446b8aae03c222ec55b01e111262af80f0884f19dc5bc4419948604f436f822902960db425a88b9110623341ff846b1c79105e3ba879e882b3ca44e640018002105a209c0010b91) (ReplayFast.packedGroup 6 0x70c3ca805d029200ec0fc816d0d5204ec09a9155027a457c0a586df23721e6c346896b0b9e11a20b6c019009a07e401d8208807f006402681c303b200040fc803b02da00fc09d86a90413335467d89590dba2d7447389cd0d1905b6122815d003201340e1805d0292076406c81f9029612c44db84d1246e0b4c67a877f05ea0eb200cc03b00322e5c0b68790835f12cc10c416d83b2000401181af1aee0a7c22d800103b206bc26f820d027600640b68185041217fc83490b90279082600081d900760c6c12281af0b6e290c2b585930ee607e40a482a9045a057425c8fef10a2023c1be88ff0d1a33a41b2416d9aee14ac5cb802321fe256c0b6822d1fcd06be00c8209035e290a104cb97076906be0a5820d0276006400081d900760c6c0e181f902920aa41048001003215c4023829f172e00ec0d74209848a1dcc2c984b30aba08640c58141027a08242d080af02ba00cc7c6420d80322e5c00081d900760c6c12280230386052406c81f90c0e1364344852f076a011c0a58a430242062c687857102821dcc2c989670412147c057815d1f1a078c61d83ad233500660ec820d00020efc33e80190086008c0149078877f083400c87c1148600040ec803b063609141df858d0b260edc235c4c70a890efe106801903b2000401d83bf0d121f04235815d08ea24bc1b64475895e12c432a814a88d7010c240842b07821e4222dc199241d10ae28f8023201d0efe00c820d0002076401d80231b7e0efc3c8420d80321f04521800103b200ec18d8245038607e40a482a90afa15bc22d845f029612cc3b98593041a04f410c8d99027508361228593029607640008023007619f42d08aef0856057409d83f90066392a00cc00103b200ec18d8245004607e4734857d08b6117c0a580190cfa16840ee842b041a05741db83f900b6306c0c28089041205b442083c90c1e0d84521868d07061dd46c740199cd215f40a5856f0966117c021800103b200ec18d81c303f20524154813d08d61a343bb84750a6a159409d815d076e3ccc1fe801888eb00040ec803b0636091452185931b320db2235c3611bc90c6e3ec831b0af211d44994105874a10f4078846b02d6041229dc22f067647e42a791a689fb10fc8fc44e1846a1c2434f44dd809a0524346834f20ee02d20f9c90503e61fb2249c383111111ee273879b115e1e7223cc29f06ba3752234c18f084247e4234835d21fd11a67ef843d08c342040a28046884310fc7ef43eb8dce11e21e1c4e71bb211e43cd43bb8776178c2ef890b12121b9c3728b3716ba276466a8dd908d10eee46c8580875b139c6ec879b0dca20721d2c7030ded0c6e3ec84e10f260a7c6ba43158d3a3d9c21e804685e73f9c0b7816d09ba011c0f3802921fd05560aa88110b5a043429d88a910a10b4638d80fe843f1e6c65585dc807707640008c370075082e1c4838b1069013e027815c83b307e43168148830f02fc05e802682e7168c25c804d00ba070c3bd8cfb1ea6156c4ac86dd0dce1b94300843316ba252c6bc844311a903be6ab8244815b12e476d84d1015e251a01dc00101de05cc0c380b503f2052415481c3027602b484187c115d200ec0a58b5303160f24259813d22120e6c2b284670d1a05741db8777003102b600080ef02e6061c12280b503f2052415481c3045204ec353805d009a311c7fa895f12b2258c6308d63187622c448881d9015a14ac28f814b040f057403d83b708f63e8a0ecc1490552017402680b5048a07647fa8963122205d40c283bb0e6a34fa056c0b50046259c4ad80ad02ba3f9c25c83a502de213c6db85ff027902b601181c30d4e1684056813d0b961474736866922120f8421485031fad076605a8b53027a17fc7a984b30972052c0ae8f050a39061e011818f0f9a14c432887b506e6452407e4173800203bc0c3837302e60c4a0c3c207000207e4077813b1486061c0e181490d4e2ba401d84df029607642b8820a83b30b4412282a904521a9c2598593043204f42d0815d03b201a42108033117e0f5c47b42198bfe1b7c72b420b89be062c01181c3028a087c28f84c70432082c3c485030ab1087e3468245045205741db84b113020db4047896d12de19f461d8d2f1b7e35fc2cd828b017a1cac39188a9092a1b9c4084207800207e4077813b1486061c0e1800f0b42081c10f82d18eea1dcc3468ae90076051210fc00101de003c2d0815d048a290c0fc8149055204ec0ec8b8311ee182457484df1952052a103c15d0962052c26f8ae883b323c44b587ef05e62ba46bf84df0295061e12281490552070c11486a700ba013418985a102ba0edc0c381d912d61e6c4c087ef0dba1a341be8e1e83b33e8c48d8b3711ee2fbc3be8ff70b0212ec01c82d111920fac3104187876e0574132824500e61d4c478896b14c637643f78fed10060bcc19381f709f905ce2d08023031e14c48698fe7227a05bc0b98fcf21fe45220b9c67d0bee17d401484a521fe1b6a0a2c11722f504d6011831a822b1b440c5835f040d03fe28f8023019603fc02d80ad027e3092077c6bb03f2052418a814301de062c75940ef8d86061c077815f009a01740a484930d4e04544b58b371e4e1df434683490d950456361818701de057c122804d00ba070c52181f902920aa424980011bb204d414c805b028a144c1e481150706))))) (q (q (q (ReplayFast.packedGroup 6 0x6f43428e4e89c705240d782451486029c0a58b45027a04ec2718551898e338a271c5ff03861b7c2c984b3033a487c33f868d020222f20d7c0a70296052400081f90b4206bc240c6c306171a2469d41af8386290c09e86df05520914114813b024617fc0ce85cd0d1a1dd475c896d12de318444788511a5e20cc6c588ad0d0d06763b98593035d029e52182450292070c1148a170d56130c116813b1dd600040fc82a9093a04f409186df0bfe1444053856b0f0a35dc3b9859304721e6c10c896b12de12fc4558e911a5e06847638551069a08bc34640a789022e5c288813b0986070c08884e30f220f8405386a71cda1a3448c8b5d1d71034e7988f1d1e26034a0b2c7c1074234543d8848f19721cd4734884102ca144c18583c9033a1a8c22a8b9686cb1f0433e8b6a82c30adc1b281608bbb15342ee85e10e5e00d440e456f8d8617ac33c856f0a7511062b58d0f172e0fd421e8d5085c71b0c3378b3b15de3c0438183f1032a110435141bd8d123c040de82e28adb19e40e082bb0ad914ee29d843f0b0d15c62f585710c550b8e33c82e31a1d1aae361904a8cdb19f403146699aee41e2290c1930a410d961b28661a17a22ea32ac371014a15ac83c43f7a26212048884161856e0d9485e816107ee42b21b2c19506c9039e07390b88a8b17042a24651872a3cba17dc2fb172e41e2282c58d0b26131c282462d872a0d846d8462b95d224bc1d2856f0a76011a308c3610289046626385c10231183e26385d280b31dcc6ec83c305ee0162304c4b31c2917de2b585ea8beb069c75f902b1b1116de75c85b6823307fc2ac811900b517362e685eb86c2051483c45cd86c215c42b785c995d2484c02345bf8902235a24ec67d093916f602985b783a235ba196c77305e2168c52e8f8f04e60df44dc8d850659166e05e8f928a1716540a685e08a1307144f242f98a120be4285445b8d560fa46ad845a8b1f3a2c3f6458588661d822bec19515a915162a285590ae2011a02cc4b3170622fc2688059114915162b785448af30eb42f0455d97ca261a2a7c91b170623dc8d886208a5f12cc91b44a5823216d42ac4465894a0fc423244718ee61694238853c8a3b248c4544515898e16bc282446987aa11a4382815689ab101c32e446987aa430c76240078cbe048c0038412881f052c0ae84b1081d1136226846888cb10f42324485898e1ffa23ac5b500b511a62f5872888b712cc723440fa012050a188c2bd21d20c421f7c3f91ba10d36155890512ee21e41a6871487ab101c65143c18f361b7433043bf887a03c4038c071023246121dccc911615029e648917b027e029a17dc57d098a0bec27143a388821a921b2c48515ed0ca67d9879b0b262a0a18dc5dd0b1e164c54742f381460bca063c4c3018d0bee21e866c85eb130c86842f387de2a72089c2f100020dc4089879085a7436c5308f1282b7056c809429f83ca2c5a14cc757065214fa0c1c1f90d1a0e048194019847a08942be8043142e41e4841822d07720f041b08a4302ba0ba43468d9b003207e40c18452847b0dc413f413189460b047058b3f046e04c41af84871bbe17e210bce0b167e010c22041d9828607e40ec91b3029108566fc85048413158c370909f05421b042ec83ce83cf1a3c10b4135887a1a8a089c1130eb6174a089d1051d56098418b8142815b0d6c1d28f9f23f2016c08c8d0080e3045c705403f8dba239a01dc3890dd60734207400f8d6a06a430e40018002003c15188b303b1003e0fc82290076076400081c300460064026803f148602d4007814b00e2091405685a1027a012c09d868901961cd434f8199032a086a065c185019502b600c800103b200fc521800f00e2091405a804d029601740e18149045203640ae83b701fa3c8c169877f19ea2cdc0ba88f1015903f64718b831ac62f9c48582fa80e302d4011818f0a621f344b3807101fa3f9c0a085830b7e129482140718a62063c4b380710479003e01f8a4303b200048aa800f031e1f340f3851d05320e8a007c03f148602d400c804d00ba07640008023038607e40a482a9045200ec09d86a91fea257c4b0895918c2332c69788b1022613ac2d0851d027a003c14c838f0bfe39b439081a11ea60f5410a84c1038a1452089c0b5009a0174027807b0bfe10cc280813c81ff14ac26f85a10cfa008c0c782f321a501c60a0842a807f00fc2c68019009a070c3ca805d029208a40ec81f9000207ac038813b06261aa42d08cd502ba0edc4ac85a30b5216ac0c7853121a62d744b380af21ce139c04488111006219c07f814b0ac213142ac40ff85ee33544af8ccf111e358c4ac82a909623d4c26a88a90f4a184440b903f05be049c0894071807e006401d81d903f200043448c2b029604d43448c2b09b2181c02681c30f2a01740118149045204f436f91b90d1a08243ce837d01fe09140af83b70b26147c106818b0a86011c038843d030108361e4835f085503fe3448c2b09b2008c0c7853107a211a40238b010e3603fc0ae4209855225b44b58b3713b2377470e877f0daa1c5416988c5041100fe00c804d03861e5402e81f902920aa41148001007e1684189813d0c0e455436f814b0f3625b44b58b3713b2377470e86d50e2a23141b582d3041322b40b6cd6310a2488426a403f83b200fc29880010046063c7f38019009a) (q (ReplayFast.packedGroup 6 0x19c1b883b501a61a3411481f900320984122813b0386104c5218161032e27344b689711ac630ec488820501b20d1c33c84d10bc208e4094870f02c9081613081f90286183c364815c832f12c40b2c60f02b905863ba84b30b26023c4e6896b12de22fc69782210a7e043408588a912ea0fac4da8723051e2172069c01d007e17ac33c81b517a900fe00e82b900ce0dc41da8a4302960914259860911c62cb426d401d807e420c01f82450032290c06980670d86110400e859302ba12e40b282e881a7290c01f84cb029201640fc801904c204ec03381c308260074174815d076e17dc25c80d302ca1a9c1db815d048a08a40b041658bee1dcc1b08791078235dc4b5858506750586300877302c20f0c46188a90b3623c461d891b121a17d20b0c96d12e2318461d89110b36090c2fa40d38bee1dcc1b082a91df22144353896d078100fe01f8535007e181c0a5814900b207e415482450452290c033801d038605741db80d30ee61ae458082e3027900fe0a58149048a0064130805903f208a409d803f016a1f042598b550a92170c09e815d076e1a343bb8266807f04ec0a58149048a0064130805903f208a45218067003a070c209815d076e0ba425881610c222ba4315803f027a072c831883b192a0e241c5892507fa240c408416189620aa401980690832374202cc06700b103167ab88fe80d7057425c84d10295016602c80c5037201aa02cc0c500b205240628019003a034c1748a430ee60edc0ae80c50d86181c122822906c20e5445e82bd1bc61e4447381011aee1b7433f814b0d720ca2069c0190ade0ba2062c01904c204ec06281130292069c68a87c107421ec42478795003209846a490830a92468c6b0814b0b86050c346831905562e22062ca43018a0adc00c806b032a1944346877522620dc409d8413048a070c0b0813d0dbe034c0ae83f70296065c2a840d38bfe02241b88245003209842cc879b12da358c61d8ccb23ae2cc48fd80d31d5619540a180031f25034e652814a818b006406240a792d60cb200cc22d003101662968375076a2e5c22a8546805f19c469d40198902029c02c801914861f040b283a104fa034c3694019840a070c00c813d0dbe0164091813b0452029c0f58b49048a0edc10c85f70d1a1dd43cd896d12de31846658d2f203e071413486a715d2098c09085ff005e0de430d4269857e15ac50b8d710f21086605382051692091409d80190246070c09e86df00b217fc0ae84b90ee62c0417685c712da25ac4b781c507f631846978ec711ee0a9c10c814906e248a470c86688433132c11482ab08961a340d08162840b029c0ae814b0962070c00c813d0dbe04ec2ff812304520dcc12283b71806351c2e683fb0d1a1dd490f879b043205244b6896f12e20acc06b8c611ac6332c69789110fda050c723901f005e2bcc38a411386e20ed202cc1f90276006409e85ff0246029c0ae82290386016452180b506e6420c2e184b9076e052c346838108b61ddc2f78087072223dc16b80d71232238c49280bd029220cc297820480b3029c09d801903f204f40ae81c30dbe01645a483b70226035c29584df02920aa4134856b0bee0bea134c4b90ee60862089c0a716920edc0fc815d028602e429b85f7242a1a345ef814880b31e5400c813d0276029c0ae81c3029612c41b98245076e300c2e6836c80531dcc1dc401993c619f40fc8373048a0d945218059142e044c011801909be00a42e44113848a029c0ae8143017209a42b585f70226114c3464269814e057429b8b570dba0df41c18e1f0d1901661b98365148607e405383b7048a18dc09d815d0452052c25880591afe3dbc27980bd0286035c0a48001055210642e6868d0eea26041c1808f12da25ac30088a9199e22ac3f688651ade212c2de8269065d106611481c30ee61064428808f11fe25b434682c106c23cda20cc77313aa22a429e8fd307850166053814b076e09140ae81c311e230ec4b689810d1a01642e643b98b460b5a053c22d014d08be154809717062f8c16e861709ad08b6151868f0fae305c559420383120e7c1e641bd85522f020ced1f90795029e0538371037e029c2df813b014e0dc41da8373048a290c0e184eb03d6052c2d0813d0246035c0cb84c70b9a067415b913124520e740548544833b290c3468775027604f42ff86df029608a40fc838115c600ec4b6896b12de332c4288f731a5e23ec25a800b239e10620cbc6df0ee6164c0ce879b161a37f2053c3730aca007605380c5003a1b0c053826109d6290c1228149038608a400081f9055206f40a582e90ade24bc3b985930966065c32f82e3027a1b7c0e5879b176a25b44b58603199e332c45f87cf0c96229423b807f0ba906f605382e9003a08b43618361125e35dc11783b90029039e07383d4803b007405380c58c5a0ba200ec149014e098409d81a70826290c12281c3045200040fc82e9055219040a5801d027a072c2ff883b124a24ac496891b17c63ab448888a11066031416e8b250f9e02643cb8b6c803b290c05382e90c82052c1b080010292098409d81a7048a15c43b985930966076428f801d035f1c0c878401d880e104c26a81c503321a942198dff18f614f421488ff003a21bc10140a7948609140a481c3014e06bc5a2813d0dbe138c316868d0eea02740a58a430286) (ReplayFast.packedGroup 6 0x1e7c139857b1371059600f80590001053e7c08142803f002c00f814a81873e04061868c803f00c400c8175027a01341228149027608a43888a43003e098434782a3029e07e40b2803f0552290c09d85ff048a08a404b81bd096e12d40c8822f1132242c4b58f3b0a9a243c17e8389004d064600c803f009a0aa43a68355045a04ec2ff82290449053e00c803f0e2208a4026813b029209140ba813d1486007c13085ff029e05840c88143013a05742588fa30c262f220c8c019007e013406c80970e9a0d241a7868d072a0644862416180320a8c347804d02921d5c155868d02c22b6c0b2c1d50285058601f82f111c6358c0fa895f02c21dfa0a7c019007e1c44114804d0276091409e8a43003e09842ff8165013a050c04b814f0e9a2f041a784af040b34e4346414f855600d61c6868c803f00fc2ff91f5034e198c8fb8035045a3ab438a86ff10da242c492896b1016220c46f814f0a9a0e4c2f8881102f2007a01ac757055a00d4009875e82eb00c40a4817504c2278c0fc81bb02863c540fec3b7164205720bac019007e013409d81a700b207e4154822d17f60d5478a8019007e0aa4521804d048a08a41db815d09623d244db860d1c8e242c4b5820b0f3d054635386ef11cd03ee15582a90d1a3e040fc40ed807e3d12074c7e1072a1d2c7c482a30612144c10188191901003e0188a42801700c4005813d0296052409d80e9000203b400784af096212cc0ae851718fe14542018c5e801f006401f80010bfe052c0a4804d109e246407d800f02e903ee00c803f0bfe213c445804d0cc6098407d81510c2e0b7c1a4834f0fc20a8c1e381cf872a1a3207dc03f0112025c0a1853100463e2c04e80fb07f2057405783b282eb00fc0a585ff109e238c48c814909a217fc04c809105aa004c30f40ed827a052c3ab82c9058a05d407641979f121af48c24175803204f43318261009a375c01f8c770fe503b600c803f058a0b2416382ad0eae17fc0a5804d171e03b400986b51eb21092076c019007e1d5c16481fd009903a600c803f0276052402680ed01d21ad41aa81a9129e0b62074c0ed001604ec0a58197027a198c13085ff029605240748175096616bc3f0874b238a1b0437041758032013401f874b0d4e3d4a074c019007e01341168a43027a17fc114815d063a12c461e896d11ee213c41e88f1124a238c52e8e470dfe003440886eb04e61e742c6826f238e19340a184f101d103b600c803f001604f409d814b032e198c130865f095617fc0a4804d01da1ad41aa81a917de257c630888f0c420b841f08097028614c46de40ed8292002c09e813b0296065c33180190452013409d814b01da00d601f8757006a377404c81cf040903b609d813d0bfe052c00c803f055a004c15481f905561a343ab82610fc21d2c15183950d4e3c4c27a83cd0a9e050c2218175107a025c00680ec832f290c09e8149027605940cb8222844b12dc45680130daa135c5c584ec844700640a4804d044600640268149044a08b601f835701321d32112c0190bfe01341148225096e12d48fb89d2844b006401f85ff009a08a447b884f107a24944b58919111626940ce84ed0dfe20244088f830402050c04b8cd701da069c01041cf807e0d5c0e784d0832f00645218149027601340cb82238d6a08661aa81a912f9065e09d813d0bfe05240cb8164840b30a44cc4197803200fc1568757009a08040a18097032e004c0fecc851bb9065e0cb84d2839f23b46b18b9b12be0b8430c878082cb006401f815d0962290c09e85ff009a08a461e816511e224944b58a5d033a1fe40e7831d109e257c48c8bef1bba13b436a41cf896217fc11482a9055a23cc01384f9039e0f9c1d781a70bd22bfa0cec03f0dd63fca0cbcaf511d21a9c594874b0c3e069c1304165807e246c5c18b3711ee2fbc6ee82ad00260b3c2694161869201c486241218a2e12ac8e285fd0bda055a03fc5af238d01a67c482032309002e018807f02c2052409d807f00b243640008261003207e40ae8a43029601341148019034e0aa425585310cea1bbc06c87e121b6471c0338d9521be1634034828b0b0604840b2860112ea002c3f8880711b6213400f819710da23c40fe85b31ba5065e2588b83117e3c9c72384731949059601f84b121520ce45e4416195e219d437d8dfa82a300fc746411380ba098203fcf1500fd034e2d7848480ff0164000813b0292052c0a1815d03f21bbc03f8f8904c1031e1af819c80ff0aa40d38cba80cf1f8437786750956365486f841b053a011c370818d17b21adc23a405d8fc20a8c101842680b319d40f283a8807f017400cc373003100768fc805b03120f2200cc01d007e019c1228a43047a050c00c83b70b2619542b580c68033007401f8067044a290c126868d00b207e44e6896d199e0b9400c8335070609841c08317164e11bc633815c80cf0894089403f803a0dc40698d0f0ada0074069816100ce070c521814b048a0064130805903f208a425987730b2600fc1c08dc70d1a197c3378383011e273409e860312da25ac4b8897303961b7c6678c3b199622fc4888b4d207e192c110853f00fe054423880270baa165c13a82230e1d05861b88d1b0225034e0a582450032098402c81f9045200741b8813b00ce070c20983b51486034c34681610c1e0edc02c801d0296))) (q (q (ReplayFast.packedGroup 6 0xca601f854c861f00fc35c43098032252a17dc03f10a50bb601f885085cb00fc42742e3807e23da095c03f02550b8601f8dd885b300fc6bc42d7807e1fba16ac03f18610b4e01f879a859b00fc3ce4281807e14fa137c03f0a7905de01f879e82bf00640af404d803201320a9c0190b15053e00c837a825f00fc19b4103807e1dea049c03f0032290c2ff8711048a052402684cb01820c7c0928593020642bc321917f121625ac4af895912ca1ba4375879f18c2075430d814f012604ba0a7c019007e013432189591162111c1f2855b0a8213040a98026825f00fc11487150dfe24144088dd904f1040e01f8019048a290c18f85ff0e22013411486b304de257c4ac896312ca332c5ae8911134a06740fa8093812600fc3978b868127006401f804d06ae05dc0818dd9025e07e4049814e83eb00fc2c98b5d0f3e22c435986b500720b2446d88111bb2054c14081f484df00fc00c804d0d661ad4122831f14861c4411485810efe0b24040c03f0fa2213438a85930bfe0204485892512d626940ce879f0cf624744084081807e23142ff8081120a23da040c8bf17c6246c04082cd059611fc7f14125898609f403891f90b7209ba060c019007e17fc0a4804d04521a341558f27069e24944b589a5033a2d0c4018055102220bc43e82cf05a61df41b4897d12be2564060885116fe461c092807c85a700fc1a782ab0d6a0b242c089590e9a2dfc092826a859f006401f804d02921a341a78229058e0b243be836912fa257c04581a918c2157a164c6b508890b1e01f834f0556024c3a642c1864e165a12ec74b21260972078c4c500e209f427e80f0855b15843f085af1f9109f613e807121022ef2153c27d00e246da145c9050e2903b6272808901d90a0601f84bf086e150213ec569077d09e601f81f484eb01c41a0828123f21704137c43f089109a62e0844884cf1f8409090930e9509762918f892316461212bc6dd1f11004e3f091850e821d0c2518012845f1f84117424f8fc213142b084a51f9237d42d885ed00b5093628784c318fe461411cc7e1047108f601f84b9097612f42b087e91f92038c5e6422f8242309c2b986c1054208bc2ec90d5230908e60909093045f12ac39f81208133471c86d82d3184e42f436082a1232d006e2918675095602640b08c2704ba095c3a486fb0312006a112cb710a121352111c8b50582055c02d8507046e43a2105caeb16ba0e0c5d7841683bb0e9476c411f807e0e0c6b78c0b075503fe00384df21a6008c07f81dd0192047c02d4207807e2f9c5ae84b90b463ecc5f98a5d04e612b2102c6770d4e1bbc82241758fc247840ab41618fc219d404c84ab1e9e309a073c4a3018f063406340998cea148c86d918b004a1bec13c8d9500270a7402d400b89562dba003c019001604ec00383130246070c00c803f009a052c09e85ff0d520524622877b12be31846b18bff049e02d4791814a800f006401f813b009a002c0e186a9029605241148637000e1dec4af895918c2358c61d88b10026000404c80b50966393c0a1820504c2104c0d38ebf01ce18741db815d161e0f5a04cc1610027006401f8007048a052c09d804d0016070c354877b12be358c0a48175016a393c4b1891112b222c461d8229013207e41548013082616841034013807e006402681f9055208b435482450ef6258c488895f187608a40ea801304c216841db870f02b9026601f8019029604ec026800b03861aa43bd895f1ac605240ba80b51c9e050c04c820504c2104c0ea8012840b19f41874175803200fc521813b009a002c0e186a9000e052c3bd8963122225645ae814902ea104c4f181f9055208b42d081bd807e052c12283b703fa15e20bac019007e290c09d804d0016070c3548007029609143bd895916ba2584697895f1ac631840a4822903aa06f40fc82a91bb205d20dec03f0032013409d81490016070c354814b0ef6257c0ea80990026278c1304013911e31840094007800e2d940b0c0010016278c00080738db20ba2003cb6500160584521814b029200fc09d81c3082601cc4b581bd12be223c44c8229000e034c0ae84b114c6278c0fc82a902b2139c42888110c161472003c019082604ec02681c30d52278c0fc82a9000e05cc0ae41bd8032423c026407380320134354807282eb139c11682050321058609d814b0016070c0b08899127625ac0ba409980320134354814906ae02640f683691f420982009c1a71d7e248c0094175803200fc521804d0d520524114817503f20aa40ac84e7045a06440de895f18c2358c0ea82058dfe157c25b8e4683ab0d540d48c82837b00fc5f78e1d0dfd064601f881107d62fe45704175803201340a486a902ea257c6b1888f03221a341b48b4b0112025c0a1824f07ba32a40ae4191803201347d0873704c20d240f64175803200fc02686a922d21df4346816586921cda0b0c0190276013400581c3007e352a015c03f0b1d007e1f58722801700c40b2813d0016290c00f800105e209140a58149027605d401580c3813a030a015c03f09d604ec09e85ff148600040a481430632098415181611ce62f042638205003200fc25a84b7028617fc02682291e4e00ac485892512d606844ab854d03ce22e401381c5119a1bac1ff864c82eb006401f85ff009a091411483b702ba12c40e98c3d241a) (ReplayFast.packedGroup 6 0x98474d82170d1907460038081009a04ec35481c3055a1acc35a813d0bfe08bc087c149009a08a434682eb0556257c4ac82ed16fe12fc1a640ed845e1a32049c46d007a156a040c00d0102070c049829101da048a059c44707a6234c23f4093800e04ec0a4800d0102070c049813d009a1aa405a8ff512be07544ac88b118c208a42658701016601ec2198309088603b40d381ed1b120d5c58d40ed8e02098433e8d3c816704f4380804d0276070c05a8ff512be333c386822503f1024e0268245016a3fd44af8c610d5239b42ff8959116208a4265809302ba01ec25c84e508fe0f4c17680850485024e05a804d0d523fd44af8c6112c234bc4ac85ff04c62ffc7368c3f19961c8413083e103aa258c4888b7f199e08a42e5910901260d5c1a782cb06f21a341b986dd0a0e130425f89050f7207e401387150b1a05347714093816a0134114808b0d1a130c02685cb0a22141c0fc82a901d9022e1558373120a204c43c826a810300c4006ca43029204ec0268093076e020400681c30626104c35480750d1a013409d81c30d520edc0bc8a4281070ce47fb807d8b021bfa03ac04d069e1054730862903f100360408093076e290c0a4804d000e054409d813d01061a3433182610bfe197c0ae83b71486013411484cb02f21ad43598615076625b44b58971111e333c59b88bf122216043e8800d1062022c0fc82a905c60b7425784b900fa01d413e408b84521b54423868d0e2205741db824500c604940a180510166043c27240838cc6098432f815d076e290c122804d05563c9c16388f112d607e4222827305a6018c31d814309f60f7400140818126052409d80810626020c02681c30d52057c0ae83b71486091411481df12be25644b18c61111e333c61d81d516ba24440bb827305a612141be86dd051607e415483bb05b207440d381ed0c3a0b741ab87531152205404585e483a3121416c880310ce0aa413286a903a20c0405e88a90fda12ec1b9428b838601347d082bd04c230cc0f6827706920f1a0efc04d211e070a041c1c302ba0edc52182450292013434682e91e4e1054478896b03f22d0c63682d3090a077c40888030dba197416780828103024c0ae83b71486091409d804d000e02040a8c28b0d1a05440bc428b94860524026841501be03064f181f88103052402684cb027a0304040817982f23352040c08102f325645ae83b28103013435986b50bfe08a42c086d5010207e4154803b02f225b44d382ec82f3111416c87f88103160416486b30d6a0c7c38884cb024a02042bf4125898a0a9a049c00701260c4c092849d0825049609d8093062605240038179009a290c0e186a904c2069c4be835706aa0d2412281250d1a057c1148cd512be25844ac8ccf1a5e2d740ed81f905c2217436e822483b70e5415e8f81218a0cfc6d18277079505e624e8312824b01340e18f2712a222644b58261168a290c026826503f22d0c636811e8127001c09d809309ea197c52182450cc609842e881430cc609840a4804d045205e40ed81250b26190c8bf90af12be1ba4375863d113225ac0bb837d1b3607e415481590602200c05881f283b7050c3318261054617fc0a4804d0d1a0da41558f2713a2022c4b5895f088a2d0c44782ed1696068416381f903ce076c1458593097e09cc013428b8b820a2a163cf27113246e431e8d6e8517366c82490bc83eb0134793896b082e10541be8d9b03f105e633182610e2201341148615058e1a34092817912be25644478b5d1f3207d20bcc593009a08a4163868d0d661ad42ff87110b020b2428481f512e224440bc84670a0e07e4154828b05d9141e15e8bc5073a152a0bcc2290e2219ec5c3405180a205e433d85e283eb0b242c986b30d6a1114139867b03ea204448485068a1324344b6844504e619ec4088507868e178a163c6b30d6a3c9c163896b059211145a1885510221bac1664093800e04ec04984f59e2a04f201fc03f1ce513c601f85dc81fb00fc07e416d807e05b223dc03f08f500ee01f803a89cf00fc2734299807e0a621e1c03f20a50eb601f83ac877700fc1e1434d807e0d320c1c03f0305055601f8154868b00fc1dd421f807e0d120f9c03f03e5011601f821e8033006402244e5807e30ba0b9c01902e5013e01f804e89c700fc34944dd8032137226fc03f0b9d134e00c8538896f00642c14065807e0192043c03f010d01ee00c807a895b00fc397403d807e00f20e3c03f038d128e01f8bb4890b00fc53144818032311a23bc03f13550e4601f839088e700fc67a446f807e11da002c03f00090f5e01f83d688b700fc8e44455807e3fc2229c03f0b59112e01f89a4888b00fc6e74441807e2972213c03f17f505f601f817c850700fc1414425807e3be220ec03f136d106e01f8e8a883300fc38e43ff807e40c21b5c01906d509ce01f827287ef00fc38c43e7807e38721f2c03f0e990f7601f841c8463006411843cd807e1e0a1e0c01922910ee601f8bc8876b00fc2f343b3807e1a6a1d5c03f1b210c7601f831c86270064189426b807e09aa1d4c03f0bbd0e4e01f894286f700fc8164375807e3cf21b9c03f1ea50dc601f8c4486cb00fc5f94361807e40120acc03f02b10d1e01f8f82868300fc4ec433b807e3e5a19cc03f17dd0cde01f88a4866b00fc306432f807e30f2196c03f1815)) (q (ReplayFast.packedGroup 6 0x155c4af82ed097a1fa2004c0630186091409e8a43029201340228001021e037c3468395022a34b40a586810e2203dc089800912d5043e06c83b7048a290c0268711071a1a341a7810f0dd60daa031c0c3027a0edc0ae813b000e0914521814904520134022800100c6037c041c68d0bfe0bc4388812502f212e413c86b30d6a25642c080830afe142416282ec80132e0c2ae800881ef074440640638d1e018a061c0c302920114000820102860c641308161008a08040a48143063209841338006818703dc0618045000205240a1831904c20a8c0a040c38292011400080c3148503de1228a4302920114000800701ee050c18c8261029e164c6cd81f5039d053e0a4804502860c641308001027e14445c285c1057e0e7207bc0cd1d1e2f0c24580f70b1205c45e840f79d1e17040668f8101ee1a320a0c1d70fa904fe20190bd1b35043e793896b121633dc1a384f0808b00c402240ed8fc2063c076805f073e032410183c91b2e0a8409f8489029d03b633586fb1ae5039e44782dd0291031e0d08426808b0504087804501ce031c076814b148605742d181490d0205ac0a18b8d11c6004c4588337020205ba0b5d1c703be05ac0b7c399116d031e0a0810f008a031c073400997060022063c1fb02de031c1008024818f075428b829b0d0212ac3f0842f07a2100c25b805b053a031a0f6c7e1238e063c14a815682df075428b829b0fc2120c1518f89096e063457380c6828307b4087804503121f84346804d02920d3c15580e7053607ec0a5815d11d6050c86d91c7003205bc0b88d97079205040a741fb83121f8425585bb1aa907b602280e703bf1a0400941d58a2e12ac3f08fbf0be606340ab86d1053a1a5a0e8c3f1037742048db806f033b045c115419185520a4a0b2c53b0dc105863f086830546080c009411f9e4e25ac44c82ab070646e40ac8ddb08a5043e02280e701e31f8434084ab0d76004c34b81890b6a0a8437085f881db011414d80e680271aec009404581ce0114062c57d1d95011607380ed008a037c0a48a430296013434682290c0e03144b6896b1ac62cdc4cb8cd50afe0d241aa811e818b1a3435d8245009a04f43038445022607e415482e1045a0314078810e818b12cc2c982d304e61b7434e8433043e09bc062881c81e3131c03880f106be420418a843d0dea09a2089c44505e2044c259859304f205dc139890913720d1c2f0404581da290c0a5814901ce05841518245009a08a434186070d760e340fc82a9008a0594087c4e306fa043a022c711008a25b44b58d630013393c00440458b260b4c02286dd09be242a0b2c6bb098e03c41a49081084e0efc0d0845f0c690586026814901ce1a0c3468e4d0342302208fc711105a113c26784b301e1044e1ca810f80e222da078c07122f503b674480e78062039a074c2a90d5245a47938493237210541c1895f113225ac13686e521ba21ec0aa40e781d2290c040800701e2039c4f181f901da16840ae40f18fc2006a074c04d0292290c029813d01d207e4163868d05520204003813b0cc609842ff874b0d4e01341278267009d03a6040800700a604ec09e85230cc6098432f8a43029203c434682bd0a4603a2078c4ab009a3c9c4b587e11f121d2c36e82d3059a16341be85130be5039e073868c81db01340a48f27113221ec0dd8142811737d40c68de7021d018603086f3184101be1ca8cbe80a7022c0ae8a43029204ec026800700de070c18986a900a60304076804d0276070c35480f104c2069c0b2897c81e3013409d81c30d523e84076c1f9055205ca060c4c519b9014e026813b0292290c045806f03860994189868d05d20aac7938053113225ac63680c102b2047a037c15d0102001c3f0806f01da168c07881130d1a006c073c6ef0fc20a8c33b8b610e92039c6f34113829201341a784151cc207e40fd811281e31a9c102816081db019c040406f81021f840ae814902760134003813d0bfe01bc076868d049e168c25c80f10206156c4af8447223903c60ae8007010204ec0a487e1027a01bc076868d049e12e402682190bfe08a40788261034e30fc212897d12320d5c5ae8b4717ce0b9438a8f8f0676067432d89b907f60dea078c15d000e020409d81490fc204f403780ed0d1a0a8c0c88de7031a0d7c1e740ed809a17fc11482ab1e4e2744492896b12be47ec11e82ec80df04ec09e85ff0e2205740408149009a001c35386b50d6603b42d184b901e2064413081a703a20bec1718283084e21fc0fc834900de0a020e8c2a903f20e5408787e1184e0a841ae872483231d2c040410f8fc2148c7e484ab1bea462c86d8e05031a461401284a7227d03c62ff810e81db013409d80810292001c2b080f10d1a03b474d826081db375c040408b800e020428784c31486052409d804d0452074410c808b03860c4c06980ed063e06a413081a712fa1b5c0fc82a9038e0d5c081895f12c22564630888f199e34bc5ae88b10c3a3afc16e81590ea6064417b86ff088e0dd20d4c0070a32143c261867d044503b60e18a430292013434682e922d22d144ac820b03f1022e0e8800701020524156813b01da0134114834f011625f409e81a721b20982045c5ff1e4e0d3c4e8892512d625f44ac844b033a06a45bf808a83a3001c04081490276013435481c3055a074428c90d90dde) (ReplayFast.packedGroup 6 0x16943fb881111a203e403e40a1809a12cc52186df04520b4c1b58cfb12da0d5435783770e2a23140b6409780120e5470f8db1116e457c1af811c8093290c169836b12d60d2445f90c502020cda015c0a1005613f42c3402b9e360282010c035004600240e1813d062600340a480490296050c03c80a10966025c0f58a430dbe176c114804d071a07e4154822d005616942d380c30fca200c408885b101601f40bf802112be256441f839301620392061c1cd07120f32050c4c70b5e1b84235848c8093008c004831301860032015c04d096608b452186df04520b4c1b58cfb12da25ac1aa86af111e0bb438a8529124600aa01ac0230296290c00481c3027a1b7c0a4804d05d21a348dc81f9013a050c04b810e8047290c0048313001a00d40ae8023022a09840248143004604f400483131486070c0a486f11602168c4b6896b199e2cdc050819103f10286004831307e6290c0e1813d0dbe037a024c009038604f40ae80c1160212e42d1896b117e10341f98eb31d3e1a8c591843323f2012408088b6806b0024189813d001a290c28784c300461bf408a8261014200240e186df02921b5c01a81f9184e0aa40a240a18012070c09e811504c2003426183130a1e008c37e8a430dbe052407d8f81014207e40a2c1cb079a0df419e41158012455418940798d8e11e201ac713192245ea011c0090626005e8aa82e8801b008c00686070012057c1228a4303860524114804d00f2052c08a82e9002e05741db8141193600d40fc82a9077608b403e8cf3037905060ae80091486070c0f18148806b0e5415e804d0012070c0a486dd186609dc01a81430f5a2e3201ac2bd1ad200d4362914c802f002408a82e9048a013403c814b004600340a48657002e050c0928349035e38a200bc04d14861ebc2638cdf002d049604b857f07ca257c3ab8d6315b50456122804d00f2052c011800d0c0e002452181c3029208a408a815d076e01140fc82a903fa138c116830f07120e2c1d6834508e60d5440a41158b42008a073c37d1a5501e60118139001901160268fa110361a3436e80788047003430382450012290c0e181490452013409e86df0046098433282e9008a05741db8c9b12da25ac4b781e3199e332c59b8d2f02962cc42c083410a360fcc36a8715134e196c17688a303f2037e521804d06d633541a486a71d3e01ba022c00900460ba406f82611486070c09e86df02be052402680450286039c0a58097022a0aa40e583e5079a0d241be83c9078e368c2004115812e091402681c30cca290c36f815f03f204540ed834907c904563aa875715b6238c5c18b5d168e242c22282cd0c8e255c29340e7808a002401182e904c2290c0e1813d0dbe057c00681490dae07e415481cb079a0df40a4804d001200540448c9107ca0d241a18277078d0116275800900460ba40e1813d0cca098452186df001a181c0af8245029208a402680fb1f0207e40e581c7079a0df41c580e7029608b40e586df008a25b44b58ccb166e32bc1a083e70c060ddc08a40458dbe1114022880300fa0c9c07cc95f1996165a073c009038604f4332814901f600240e18229009a00541f9808907ca0d241ab8355078e20541d586a711ce18cc1298f2a8047290c00481c3027a1b7c0068607048a0524026802302ba0edc64d81e322aa052a011c1eb0292013407c814b0046050c04b810f0d1a039c1c681f881cf01340a482450012025c15483e506aa08b452181c3027a1b7c00686070452044c35783e719f634ac4af859f0b3a0e246b18ccb01ce1fdc56d8b0f0c7e23441ed890f0c99045636f81130d5e125c1d541138daa1bfc38a8045118a25b4456816c821f0aac1a783e48047013407c8a430012070c09e86df02be00340a4809d09b207e48dc868d0046110c35780471a56062c1be820c8047013411481490012070c5218245001a04f407c814b01f602740fc80230dbe46e434684d90d1208b406c815f021e25645ae82cd008a0df437f820d06aa062c21380470a8606846e2410f845a1b7c1a0807d19aa1b5438f804512da333c08788fd075216743fc81cd07120bf2087c59f029a0d12022c2e1021d008e11681eb0dbe008c49d896b0a36139c02286b106aa3bbc11f8426804708b436f8607166e0d0403e83e70daa1c544628023021e25b445682e302da180c1bb410f89ce1114408402380461a241c583cd038a06cc10d40f9a2aa003207bc811051a113203ec34107ce01f2078c4a50b8a016a076ceb306be0512061c18f018503262d58387082d030e34482d1085502661d383a10a0e1edc859406387420af46b4805d8e6a387a022c6ff134211ec39440138206256445882808013004c0048045000201741308063010719cc0a44063808a0004004801300ba1f84076801b000d004e0188013018a0022009ca43008a002400089e304c2052418c8245009a0bc400382af02a100260188045000200240a4801302860c6413081610012004c0038149008a050c18c825d04c1004e02280010012018c340853121b60a6c0c7801301e2032400c80f9181a0cca031c007008a002400087e1013100d61ca89c28013030c0228001009a0524521824502ba0edc0048143063209840318e890296200401a40638292011409e8001000e04ec114804d010617fc1558f2707ba25ac0bb82d501c6)))) (q (q (ReplayFast.packedGroup 6 0x1c15f803e800f013400481c302761aa400384cb029209842098ebf007a02ca01bc00d0e1a0002011c04d0012070c09d86a9001a00040088149148600841db8023010609847d080750d19008e003800d00020044004866d00e50086008800d0002008c0418020804700240068001013a3e04174401781060982008c245001200340e181490452013400880b5002e181c011815d076e01240a5800511c62e0c07e8be712163e3407085e0800b052c0ae84b9048a01340028f27241a23c448580368093005c0088023001a0004024808300a74554130404987620e848d187072166121c15f8d7c8047003400080110092052c011804d016a003400081490286020c72782611ac602644af82ea8093013400880b5001a000400b81e11a720bac4af888f02921a341a782ab002a0fcc2888089022225a416f84d30342118c31940178022052409d8009038602d4026813d071e069c130800d01e60002008c13d048a00240e1804d14860c4c36f82650022052c00b815d076e050464d4017809a00240e18a430dbe00340008149002e1a341748039869e38b41be8d9a802f00340008f8101060e3413040118012070c52186df048a00441db804d0292290c0ae8c9b12d63c9c3468b3707e6003406f80008023002400680010dae005a006c00d00222d9401c403f8742361201cc00d00221c0404080b5009a00e40a5803f11de163426f88f10cde38a432983ef02b900fe00680b50072052c25980110e020204303804d048a052434684dd1e4e48344af88f11216358c01b8e2902b900e600881390101008e1d08ea8802300346ab80230c0e003405a800903860524114804d048a01240a58011063e00fc0ae83b7000a238c07e88b11642049427281f906922122002c3b702ba052c259804d045232a40359237161e00142ad844707a614ca002c6af0d6200e446483ed0aea2cf4002403f801a13ac008839b016a01240a584b3009a0914004813d03860524114803f04c21994029814315b6238c5c18d63168e242c4af85910c8601f435388cd084613843db87b90e6a051c40881c90b2d014e006839b009a052407d8f81012a014a01fc011001a02d4024814b0966013412280090046181c09e81c3029207ac04c81f9055201540a181d9007e049456d835511c62e0c31f81ad15d6242c058885f0a16164415887f880ab0044006839b01960172008c00d016a01240a584b3009a091400480230c0e04f40e1814904521a3417582ab1e4e0d3c726810f241a257c4ac822d11e2242c49d81250122180c6b18b7f006e050c0f987e902ba21e402a82610cca068c008826b0a36042c4dd4055845204f430187f510c61fa402681491e4e24ec1228009038607ac04e82470c7e07e411f823b0c72426c24a898a8093008c00680b5048a04f4024864102ba0fcc1cd814922aa098402a814300c607e403682371b621cd41af83111d661b8a031c7a9113e064202ac00d009a45541cd814900c607e404a82a900a736c40b18349018d0126011800d016a01341228009027a070c0a482290d1a0bac1558f271c9a257c4ac893b034222c4024815d076e01ec25c84e5044210cc176810b021a180c1f981f30fd2224c31889bb0d4e197c34487230a3609841478714809301340a4868d021e022400a8022805b02bc71a40238102355c0064021968a0982006c0091486070c0a48229009a008431b80230c0e0034029802d02ba168c061814b009207e41548055045a01e2024ca43001201340e185a30972052415e80490dba1b9426f88f1014d030e0118139004101e6259863719f60b4c35786b112da25ac3a782ed117e01e2016ca430042008c016805280ab0aa425986e50dce1b7426f889912d605641f5805500fa257c4ac82ed116201e613783df104d00b6026866f080e00b407586590dba0fc4327908104221a9c0734053801a008c01080091486052402682e90d1a3c9c4b5805302ba168c7d984150dba206c0fc4053809a3c9c44c867108b207e48dc8ba71add00360118021001a014c050908101da10840ee91f902ca1ab2029c05302ba008c01080091486070c0a4804d05d21a340f58f27113225ac0648c6d090a015443482130b6e07e2029c023004200342ed80091486052402684eb00560ba43468459023e07e2011c0230452013400481c300a60d9c0068a43004205244f181f90bb604ec32f80ff028603a434682a90d5206a401ac17302b9008e114804d0012070c0298367000e003452180210292278c0fc85db0276197c07f814301d2030434640218012290c0e181490452013409e86df0046052c010815d096200d434680791602168c4b58cfb06d622fc35386af0d620d5c13780490daa10cc0fc8c7d03020aa4233841b086d0286362843d1fbd01e60a480090386290c011814b004200d4346815d027a1b7c189800d0bb608a4026807904c2199404b81bb03f20aa40e581c7045a0f341c580a1127a257c4b68e2f00fa121407b40a1999e332c3e784310c95025e2b1809680f301e43708461012f1b14232403582ba04f4114804d05563c9c1a7896b019231b4242821d12be223c18e82db0c06024401340218012070c09e80210cca098401a84eb0046052c1898607001a052401580a1012e07e2050c4b314861b7c114804d0552072c0e3822d09460f34301838b0142) (q (ReplayFast.packedGroup 6 0x5e0268229048a04f409d85ff14861c44346801703f20e04010814b01ba098433181cb007625b44b581d319960bb459b8caf0c9212d40e886e9052d03761148245029604ec2ff807d0286067406e896d12d60bb459b88ad03a103761c1813b1686111416686eb0c7a1fdc3fc88e103a2257c4b18d63199e24446b7903f01ba038426b83e90be10746026813b1fee03da0cec04d045204ec2ff91f7007625b44b582ed166e22b407b403b809a08a409d85ff23ee00ec1c18b43088a105c3fc87f711a203dc4af8ccb05da243c1ed8c2281ef0134114813b13c21a6436a4021802e0e040fc868d048a04ec521813d0042098433181cb0176050c0b7815d076e26041b6896d199e332c81f84ef184502ee02682290276198c01d81cb07060c5c5a683cd1132333c374891b166e25b43b48ff713c22d0c4e54021809a08a400b838103f21a34122813b148604f4010815d076e26041ee836d12d612f404ecb371fee1a644f089d2804303ac0048172802f0134114868d048a04f409d85ff14860bc404e814b004209848fa801702ba0edc25881d3000a0bb41978b4304e6358c61d82b307c63a8405d401781ee005c0764021813a008434640f78de603da010c229009a09140a5813d027617fc521807d028600840ae83b70962074c00282ed082e386c19084728107020c08141719f3a2f420a6c13f1b6102560b8814d012904568408141177a067419f40f1835205040e880ad01e20944370811523f101863f081a9027e01820ebc37d05ad075648282e48357239c0d580a51bcd04c6098821683a304fc11b917b1b62155457b91f8839f0b244084189846e06220e6c13f0e6d01865d582a3003a06346f3806083530e5c11a81a88393169c1c581768003148400041c785e600020e2c691000102b6056800083832b2c00041bf85ea00020dec2a5000106ae26d8000800b00140d541bb850a00020dcc331000106d614380008367001423b41b193e600020d7cdc1000106b656c800083531e3400041a79aba00020d1cfe5000106860df8000833f0d2c000419196c600020c7c27f0001062e00282b483131494000418588fa00020c0c821000105fe57d800082f30c1c000417399e200020b8cbb1000105be864800082db00141ac416b8c4e00020b2d04f0001058e7e6800082c3427c00041599ed200020abd0d70001054e7ed800082a33864000414f8ba600020a6cdab000102960528000813f027c0004149856e00020a3c2e700010516177800082830ae4000409b800a026a09fc35b000104d60e08000825b06e40004125800201c411b917b06c61afc09a411f80020d6c05a8bb907361e340ca827705de0f1404f81850239046e00084c706b60ae413a40818102000202fc0a7087e045424083c100bd0456381843f122902ae00091050156235a088c9e90001043e1388000820b46146f38746820300040808c270ae606d4886410180021f847e48e05094e427c8b540ff80020a1c84f8a2f096e42f404f8b23032a0bba07ec00101fe018c15b87e1053a0a8407e86e1008e433c35e83bd00b610e4823845c81ff000414287e1031e39c407e85f90ac61b8484f82a1231103f62d8847480af000484f915904be45141449200807300e4000404980020124012824d0a2e07ec8ed8edd18c6145c3f091c5182a055c00bd0bd1b19003600082a30fc2143c00b800d03ce451402b81890e4e235a07dc04923b2000207cc19903cd03de26385b9087e11240ff81371c1103b6000854b14b50086000813f056e0e7426385c10a1a033c02d84a10de60082075c2bb0001006e3f0801a81d31dc400040e7a1160002041c6a70105039600080ab0d3e065415d9135014a0f6206fcdcb0001035e05a866f0e02369c6398653033210141d140cb800219bc0f281b918e637a40cf40c98c1e0002063c5530001030e33e87011a7902ce00081e51c6502ae26285690209029e00083a51455028e5b880cf21720f5204ec4c519c502660008c2705e6011a00dc001003644143a5409195f20002041c4b304a90206719800101462f5a03ec0d7000101e62ca80aa80eb000404b81b9221901ce00082b71c322b64036c00107ea1b14845405f80be16c408d845c80c700043f08043031a159c51786b7217901766b4918480ab0004677804998860002022c001098e011c0a9847d1d9a1564208841f22cd010600082b700820dbc90590bb04f500fe002868a807b082400040398a46102a01bc0051ed604b479140238002131c28b8c7f23b61452010c43f0921005e0d88000801b0004151850f098645645f684a90ae60c0c0d88189182a446464081e6801315a421a400780021484183400585860006002800716ca00240068001000e01cc003800d13c60002008d0bd057e1bb2003c005001a000434a800d000e020c130813d0012070c52186df001a00045218149009a0e3401c868c800f00140c7813d0012070c52186df000e0034000804d0cce0ba47c0824b02ba0d248408e7f000a025c003c005001a000400486950625001600680010022001c1098017029200240e180070c0e008405a8011006e036409c814b076e0574122804d045203f40024021800e00340008011048a00240a48a43004205740228072800f0044004800d0002070c026813b004602d47fa895f12b23184458803700f6) (ReplayFast.packedGroup 6 0x240ae83b7193602e44b68ccf187613dc3ab829300a5002600084c506260fcc0048511002a46f40e0400d800e0004026822902be0914189813d14861b7c02081ad001a052c2a8815d076e0dac00283491ac647cc0d3400d800201b418940078386000600080c5000d002e3aa861a800f003c0008019001a057400387e1002e07e43778f8904c2002c0a1845102621a32005c7e100021bbc00586c10cea03ac86f8156800f00c4026800d000e0edc122801702ba00740fc814b003212cc09d87111486059c01990af02b60e247b7890b12d613c200ec0010dde1a9c0b4804d0452005c0188a4302761acc35a81f9000e052c00c84b3000218dc38882450b2606cc6b18f1502ba006c103831f12b200da00cc01900ce000200cc04d0452001c0a58245016a005c0fc8a43027600640a1800d02ba0edc7b78c3b00090066114804d000219d4003814b048a02d40fc8a4301b200640ae83b70962001420e8c3b194a13cc04483f9003604fc6b681448037013425881f90d1a0e044c0833512d5006628f84c7080e085200bc0590001003678a8000800f000409c8031000e000437781aa800f001c00d8000800f003413082450d1a290c00381430276005c0fc831700320324583815c8033013411483170706164c4e6896d12d6333c59b8c991fee1a644f080b10daa1c544828975011d005e0038001053e000400886f90812328a003c031009a001c0fc81630d1a06d412280011486005c2c989cd12d62cdc85791950d4e0d2437780f50345005e026800703f2058c3468a43070606d400b816f076e39841a4818e802f000435386ef01c900360878000800f06d41228001029205e46b481930102316c8639139061a290c0ae83f906fa02bc1fb4001806200043408152800742045de81170152059402340019486005c000800300c2001c006815d0b46052c09d87e1005207e400c814300663dba00cc1a9095604fc0a087e11266471c00e8019091e121c7048043033d00a609f8395037201bc86283c70792065405481bc801b005c00380010006018409f81ed004a145c0fd84ab027e1f840d481750242016c2fd801908060634023845f1db9001e000800300c208bc25587e10116309c2bb818905420412001c04d0452000400b813d027617fc521868d000e052c259800d04c2198c01c815d0b46000c01d83810722060c18e89190dd21bac47f876909da181419b4003948605742d1813d0276198c0a584b30bfe050c2f7803f1a8e0ff4024803d000600a2024c38519c2475a01fc04d045204f40ae8a430b4604ec2f784b30bfe1ba4375803d063a0b9401483b911fe246405b83e9066e1da4083403d8b460acc00180271f26042c47888bf066d00ee25587e11266471c0a4805d0fc200ec6f385131f9e027c85e8145090e2c4a01dc0d501fd00e60068261002e001c0a584b30d1a000409e813b0bfe290c02481f90706072c20c83170402050a006c017000e052c00087e1027a290c151800d02ba168c0348038801b052c3f08a43001a00e42c68f890e9647142318056807312cc09d85ff04ae060a006c14901f5001e3468001002e04f409d85ff148606d40a1800702ba12e40068261007207e41c08383062e115201cc1b5004a0402006c0171486001c0ae85a3097200040da813d027617fc01c8086800f00040da81430d1a04f409d85ff148609340fc83810706001c1308663169a22744948caf0dba08e2003c24d001900060268229002e04ec521813d048a000418f8141027e001c0a5860911c6256466a8ff70d6a00da003c2450b2604ec2ff81cd03f206c41308663000e1b740d5400799b20b4a000c04d045204ec00b82451486164c09e85ff0e221a34003814b09660db4047803b01b200040ae81d300660cbc6bf8065168609cc1d7403b845201340a584b30d1a09142c9813b0bfe050c028803f19fe0bb4192867e8003052444b818100021bcc0a3819901be2c22003c68d1486005c1228593027a1c4401d8261000e07e41c0836d017612e40a1815d02b206fc06f845f09a5001e02682610d1a290c1228593027a04ec2ff803d0286001c0bf815d069212e483b895f12b20bb45ae88b105320b5a01ec04d045204ec331868d0b2617fc028917f05a633fc35a86b312da25ac1a98ccb117e1c548eb8645120a11c401e40518d1a164c37486eb007a013411486eb0dd204ec2c985ff0c8642bc4ac896b11622d0c0bb829903aa200a01ec04d045204ec35a86b3007a25ac4b88b371222278402881ce807b013411486b30d6a2d0c0bb84ad0aae21544b1817b18d500ee02682290d1a04ec00b82451486164c09e803b03f20db44e684c1097e02744b5403b8d1a1c440a4803b02e6110c0268229148609142c9813b0bfe057425c803f065e30ec6e8806507f61f9c3f488dd01c6126c16b820f063500ee0a481730d7e0a8c1ce80ed0de610ec350819501f1005e09280210296005c3f0813d027617fc521868d007607e41c0838300c609840e5807102ba12c420c8317007a436c0a14071827a04ec33183830bfe01fc0a18b4d113a24a465786dd0fc212ac09091d30dc1018e00b87e1007a065a01dc021002e06ec03187e1007a1af407e8104804313140a740178452013409d8a43027a091400b8021029600ec0e9811b02b900ee038811b116e075c0ae40218182))) (q (q (ReplayFast.packedGroup 6 0x346426a8433213100460018007045201340a5813b0026098423482450b260922002c001009a08a4003801702961a34521813b0d52004c2098261002205742588233000a07e41c083830032176c00d896d12d625bc66782ed166e22ac697860107ce03dc4f0869910ea1f9c37f8227017a04bc81f82ff021207c400f401b8002013411480070706004c209813b0d52098411984b105b212143fc821d002a23744b08c61199e0bb46978601030e40fc17f81f103de1cac31183e9093100660ae814b00360912002c04d000e0004001868d0026104c09d86a904c208cc1788149000a017c330829e800b001c0268229001a052c0ae84b102761aa412283b719aa00144ac89631ac630ec5ae8365122213446bf84410bc2036c41c4011800e0134001813b0d52004c13080d3080e091466a895f12b2333c5ae801103f2273461a8505062e147c0a140118006000426380a7002208c42dc81fe802f001c000804d00421a34521813b0d52005c0fc8381018e00d200bc00314860524051815d02a2005c122829f02f205fc12c8098802f001c02682290972168c09d86a91fea45fc85789590dca25ac4588f8f0502038c14c810d11520dca009c0030186000c07481b1000e08a402680170276290c009868d19aa257c4ac8b5d16fe00640fc83810706007488084e715c627340e4832d07d6055443b89c9025e0d44113401d800e01346b38ff48033278c0014017948606c4001800d13c607e42d0815d00fa050c05c813b03d61a340558381029612c400b8ae312da25ac6b18c3b05da2cdc7d284f903ee232c72380f6802f001c0ae814b0962050c05c813b0dce1b9400a8ccf18760bb481f840f13d61e9200ac007009a08a44af896d05b20872009c007009a000c35386a9005e04ea006c637000500260fc815d027602d41228019001e01f40a14003800604f4004800d002e00746ab8007009a08a405a81f904c2072c00a815d0cca09141db801302860c5c05c87a90e7223d447c8c3b1ed60f9c19588a10256090471a816c8027181c05a80d9035e0134122814b09721a341c083dd0046040c857801312be23c448584cd1ac63f542998ca8804708a4003804d07ba052c35886af12ee139447f88bf10fe358c61d890b12c6116c3874015800e0134114815d097200540488245076e050c6598317017223c447c8c3b0e7242bc450890d0d621abc71a8af302da15fa00ec007002e04f4006866504c2002400180c7004e1ed400e80230285009e09f839b1b61008e026800703f20c5c05a814b096609140e5868d070201e401181030786257c4b086031ac6333c6978f23169a024c046837f004d008e18b81cb0d4e02d4259812d01ce18bc624841f0822226401682f8803b007436286c701d6055a00ec0eb025a039c0a383f102c1005e000813d00120034001813b026617fc00b8d570033001c026800102ba04ec35481f9016a0914007804f0286047c1c04017809a001c11485ff03f209840e58665016a1ed41228ff500960dc44af814b07c2332c0ac8c23004a0fe4000851101a10036088813d02760024001800d02ba07e405a807d028603bc007c007009a3fd46dd87a8801b08a4026800703f202d43da82450096031c0a54009800602d40a4800919c607840a984c902d60712004c007000201341148003016a1a5412283a117a60bc409e813b02460e3c3548ff50bfe25641b888b107c200241308133034a00340ae807b0972139422383d306e625dc042818a801b033406780250e6a1ee428184ff08590026079800380020134003800d000604f452186df062600540a58009000e0004026813d001e07e4189811104c2072c332800d14861b7c275801719aa33ec695895f0b4a169c1c48ccb0582200a00bc0070002000c275813d062604443328261001a00540a584b3001e290c0d78007009a08a435786b103f2072c36f868d07023ae463c84a312da25ac1a98603199622fc37f864b119a11ba00ac3f30a46039c0db8eb3184e0294274400f80020134003800d000604f452186df062601cc0a5800f001305742d18fb319f633fc4b586b10d5e22fc004400f80e60152006c001000e04f41898003001a0574521809702c20684130866500ea07e40e58095000e013411481f90dbe1a341c08eb9070625b44b58ccf1876332c59b8305135202fc312400d809a001c006802303f2290c36f802b10d61a32006c007004607e40758a430dbe1a9c01580970616058413081cb002a0c5c0a38143026a055a001c001000e013409e8a430dbe0c4c12280030b2645fc16986a70d621abc4b588bf19fe00240e2814a8013001c11486df09660cdc093816d064625dc192860307fd000e0268229000e091409e8a430dbe00340fc80090296000c0ae83b71936001467f8cfb12e2358c61d8f210d6224447b7870e8007001c0268001001a07e409e8a430dbe0c4c0018d2b06fa0e0c34680a10229000e026800700020c4c2638009029600340fc8245027a290c36f86a70d621abc18582610396003c0a18317002a06a42e081190142011409b800309fa112200ac1f90d1a0e04682400f80020c4c521813d01b2003c0508190801f0134003822903f21b7c132868d07023ae463c8353022625b438a8ccf105e40fc03b809a8013001c0268001001a07e4122813d14861b7c18980910286) (ReplayFast.packedGroup 4 0x52c259800f000205741db800900d632a47aa83d68003000400180050e02101c26a89bd03321a7c2408457008e2c2412d819b028d003e00187010e1a472c49f83b100f61eac2198bd1174a26f2005c04d000e000c0008005016a04ec1228ff512b222c4380800b03f2031c0ae807b001e10cc0a185010612118c0e3400b8166000a002c00704520134001800b0296004400b8245000a290c09d801304c204fc00c82490b1a168c0ae8ec522f606244a480df02390066001813f002611a41ca81b902e24312005c001009a001c0018a43002200140a08f7b02ba168c00b82450a4604ec3548013082609840b181cd028600940fc8317029a0df48fc8f8f2002101424f896d123210a466783e100162c9a00bc007009a08a40028a430276004c1308ff50b26256400b82490295005e52181411ef6057425c813f1c29004600880030002001c026814b000a290c09d86a901e206a405682450462335408c895f12b2258c0ae83b71ac630ec5ae89110962110413982d309a20ca42f087f9165604a442b817c80230304002c0070452013400b814b148604ec0098261000a00440f4815c802300040038229009a000c5218017029604ec354800519aa25644588b5d12be1a34009841304c213ac00881f907020e0c00e89cd15c608cc19681550dba)) (q (ReplayFast.packedGroup 3 0x6bc00040038006000406b8a430d1a00140fc8383000e00240268003029612cc000866f001605741b08f8e8017000c02680010cde38a42eb86dd0c5e1a9c69540098002004c130809102861144063815c800f001c00281f914861a34064815d0006000400982610cde04e404b818501d6052c0ab84b102860c5c364887b0b52333c00a4007800a07e4521868d048a001c2c989cd12da25ac6b18b3700060134000866f0272020c0a54007848a00140fc8a430d1a000c02680010cde04e4064814b02ba26041da896a800b000c0658001800600145b28007009a08a40068005016a04ec7fa895f12b2358c61d88b10016) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470804 : (runProg 6 (evenMask 217) (s2470804,get4 s2470804 0) p2470804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h46 h58 h59 h60 h64 h81 h92 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u81 Z2532 81) 117) 121)
  have good : Claims4 f s2470804 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z4022,Z974,Z974⟩,(R Z1769 u36 36),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1150 71),Z4123,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1993 71),(R u100 Z2685 100)⟩,⟨⟨Z580,Z3739,Z580,Z580⟩,(R Z1346 u59 59),Z2209,(R u117 Z2843 117)⟩,⟨⟨(R u96 Z768 96),Z3909,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1546,Z2376,(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3388,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,(R u100 Z1840 100),(R Z2566 u58 58)⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨(R u96 Z1204 96),Z4141,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u100 Z2043 100),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z633,Z3782,Z633,Z633⟩,Z1429,Z2259,(R Z2880 u64 64)⟩,⟨⟨Z845,Z3947,Z845,Z845⟩,(R u96 Z1567 96),Z2393,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),Z4061,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1900 u69 69) u97 97),Z2606⟩,⟨⟨Z495,Z3632,Z495,Z495⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4164,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,(R u57 Z2083 57),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),(R Z2300 u46 46),Z2906⟩,⟨⟨Z889,Z3982,Z889,Z889⟩,(R u96 Z1629 96),Z2419,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4082,Z1110,Z1110⟩,(R u70 Z1950 70),Z2648⟩,⟨⟨Z533,Z3696,Z533,Z533⟩,(R Z1295 u58 58),Z2165,Z2812⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1511 96),Z2356,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u81 Z935 81),Z4002,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1693,(R (R (R Z2458 u44 44) u46 46) u64 64),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z4026,Z978,Z978⟩,Z1789,Z2544⟩,⟨⟨Z421,Z3559,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2000 71),(R u100 Z2689 100)⟩,⟨⟨Z592,Z3758,Z592,Z592⟩,(R (R Z1370 u92 92) u123 123),(R Z2220 u123 123),(R u117 Z2847 117)⟩,⟨⟨(R u96 Z775 96),Z3921,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1552,Z2380,Z3204⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3410,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1034 117),Z4046,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1847 100),Z2583⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3589,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R u57 Z1220 57),Z4146,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2051,Z2764⟩,⟨⟨(R u6 Z644 6),Z3789,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R u100 Z2263 100),(R Z2884 u64 64)⟩,⟨⟨Z863,Z3959,Z863,Z863⟩,Z1572,Z2399,Z3246⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨Z506,Z3641,Z506,Z506⟩,Z1272,(R (R Z2112 u73 73) u97 97),(R u117 Z2787 117)⟩,⟨⟨(R u7 Z688 7),Z3837,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2306,Z2910⟩,⟨⟨Z905,Z3986,Z905,Z905⟩,(R u96 (R Z1636 u92 92) 96),Z2424,Z3298⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4087 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1962 7),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R Z551 u44 44),Z3712,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1318 u92 92) u122 122),(R Z2169 u122 122),Z2823⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2360,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z949 u67 67),Z4008,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1710,Z2462,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3375,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z989,Z4031,Z989,Z989⟩,(R u100 Z1828 100),Z2551⟩,⟨⟨Z431,Z3568,Z431,Z431⟩,⟨(R Z1184 u32 32),Z4132,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z2005,(R u100 Z2693 100)⟩,⟨⟨(R Z602 u5 5),Z3762,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1374 u123 123),(R u100 Z2251 100),Z2859⟩,⟨⟨Z787,Z3931,Z787,Z787⟩,(R Z1558 u32 32),Z2384,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3417,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u81 Z1041 81),Z4052,(R u81 Z1041 81),(R u81 Z1041 81)⟩,(R u100 Z1851 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z477,Z3596,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4151,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u57 Z2067 57),Z2768⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1451,(R u100 Z2267 100),Z2888⟩,⟨⟨(R u81 Z873 81),Z3967,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1578,Z2410,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3458,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4071,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3651,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1280,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2792⟩,⟨⟨(R u7 Z697 7),Z3854,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2313,(R u57 Z2925 57)⟩,⟨⟨(R Z921 u17 17),Z3994,(R Z921 u17 17),(R Z921 u17 17)⟩,(R u1 Z1644 1),Z2430,Z3302⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨Z557,Z3718,Z557,Z557⟩,Z1322,Z2188,(R u117 Z2834 117)⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1520 96),Z2365,(R u57 Z3112 57)⟩,⟨⟨Z956,Z4012,Z956,Z956⟩,(R u100 Z1731 100),Z2476,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,(R u100 Z1834 100),Z2560⟩,⟨⟨Z440,Z3574,Z440,Z440⟩,⟨(R u96 Z1194 96),(R Z4137 u60 60),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z2033 u36 36),(R u117 Z2736 117)⟩,⟨⟨Z622,Z3775,Z622,Z622⟩,Z1389,Z2255,Z2865⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3939,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R u96 Z1563 96),Z2388,Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,Z1880,Z2595⟩,⟨⟨Z484,Z3611,Z484,Z484⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u57 Z2076 57),(R Z2777 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3826,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2276,Z2896⟩,⟨⟨(R u81 Z880 81),Z3977,(R u81 Z880 81),(R u81 Z880 81)⟩,(R u96 Z1617 96),Z2414,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4076,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z3666,Z527,Z527⟩,(R Z1291 u58 58),Z2147,Z2797⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1502 u32 32),(R Z2325 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u81 Z928 81),Z3998,(R u81 Z928 81),(R u81 Z928 81)⟩,(R u1 Z1653 1),Z2434,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1977 7),(R u100 Z2681 100)⟩,⟨⟨(R Z576 u92 92),Z3724,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1336,(R (R Z2194 u44 44) u59 59),Z2838⟩,⟨⟨Z746,Z3900,Z746,Z746⟩,Z1526,Z2369,Z3158⟩,⟨⟨Z966,Z4016,Z966,Z966⟩,Z1746,Z2485,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z975,Z4023,Z975,Z975⟩,(R u100 Z1777 100),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4124,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨Z584,Z3741,Z584,Z584⟩,(R Z1347 u59 59),Z2214,(R u117 Z2844 117)⟩,⟨⟨Z769,Z3911,Z769,Z769⟩,Z1547,Z2377,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3390,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1006,Z4042,Z1006,Z1006⟩,(R u100 Z1841 100),(R Z2567 u58 58)⟩,⟨⟨Z463,Z3581,Z463,Z463⟩,⟨(R u96 Z1207 96),Z4143,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z2045,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3784,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,(R u100 Z2260 100),(R Z2881 u64 64)⟩,⟨⟨Z856,Z3949,Z856,Z856⟩,(R u96 Z1569 96),Z2394,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),Z4062,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1905,Z2613⟩,⟨⟨Z496,Z3633,Z496,Z496⟩,⟨Z1269,(R Z4165 u60 60),Z1269,Z1269⟩,(R u121 Z2093 121),(R u117 Z2784 117)⟩,⟨⟨(R u70 Z679 70),Z3831,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R Z2301 u46 46),Z2907⟩,⟨⟨(R Z897 u66 66),Z3983,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u96 Z1633 96),Z2420,Z3295⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3495,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1951 70),Z2651⟩,⟨⟨Z539,Z3707,Z539,Z539⟩,Z1300,(R Z2166 u122 122),Z2813⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2357,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u81 Z937 81),Z4003,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1698,(R (R Z2459 u46 46) u64 64),Z3311⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3353,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z980,Z4028,Z980,Z980⟩,(R (R Z1798 u67 67) u97 97),Z2545⟩,⟨⟨Z424,Z3563,Z424,Z424⟩,⟨Z1163,(R Z4129 u60 60),Z1163,Z1163⟩,(R u71 Z2002 71),(R u100 Z2690 100)⟩,⟨⟨Z596,Z3759,Z596,Z596⟩,(R (R Z1371 u92 92) u123 123),(R Z2221 u123 123),Z2849⟩,⟨⟨(R u96 Z777 96),Z3923,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1553,Z2381,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u81 Z1035 81),Z4047,(R u81 Z1035 81),(R u81 Z1035 81)⟩,(R u100 Z1848 100),Z2586⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3591,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z2054 100),Z2765⟩,⟨⟨(R u6 Z647 6),Z3791,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1444,(R u100 Z2264 100),(R Z2885 u64 64)⟩,⟨⟨(R Z866 u17 17),Z3961,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1573,Z2401,Z3247⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,Z1274,Z2117,(R u117 Z2788 117)⟩,⟨⟨(R u7 Z691 7),Z3839,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,Z2307,Z2911⟩,⟨⟨Z907,Z3987,Z907,Z907⟩,(R u96 Z1637 96),Z2425,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3508,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨(R Z552 u44 44),Z3713,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1319 u92 92) u122 122),Z2170,Z2824⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2361,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z951,(R Z4009 u60 60),Z951,Z951⟩,(R Z1715 u36 36),Z2464,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3376,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z990,Z4032,Z990,Z990⟩,(R u100 Z1831 100),Z2553⟩,⟨⟨Z433,Z3569,Z433,Z433⟩,⟨(R Z1187 u32 32),Z4133,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z2011,Z2695⟩,⟨⟨(R Z604 u5 5),Z3763,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1377,Z2252,Z2860⟩,⟨⟨(R u81 (R u65 Z821 65) 81),(R Z3933 u60 60),(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R Z1559 u32 32),Z2385,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3422,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 (R u81 Z1043 81) 117),Z4053,(R u117 (R u81 Z1043 81) 117),(R u117 (R u81 Z1043 81) 117)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,⟨(R u57 Z1235 57),Z4152,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1452,Z2268,Z2889⟩,⟨⟨(R u81 Z875 81),Z3971,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1579,Z2411,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3463,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1938 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3661,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1281,(R (R Z2141 u44 44) u58 58),Z2793⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2317,(R u57 Z2926 57)⟩,⟨⟨(R Z924 u17 17),Z3995,(R Z924 u17 17),(R Z924 u17 17)⟩,(R u1 Z1647 1),Z2431,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3515,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4115,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,Z1328,(R (R Z2191 u44 44) u59 59),(R u117 Z2835 117)⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,(R u96 Z1522 96),Z2366,(R u57 Z3117 57)⟩,⟨⟨Z957,Z4013,Z957,Z957⟩,(R u100 Z1733 100),Z2482,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1001 u92 92),Z4038,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u100 Z1836 100),(R Z2562 u58 58)⟩,⟨⟨Z442,Z3575,Z442,Z442⟩,⟨Z1196,Z4138,Z1196,Z1196⟩,(R Z2034 u36 36),(R u117 Z2742 117)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3776,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R (R Z1398 u32 32) u60 60),Z2256,Z2866⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3940,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,(R u96 Z1564 96),Z2389,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3432,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z4057,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u117 Z1881 117),Z2600⟩,⟨⟨Z487,Z3612,Z487,Z487⟩,⟨(R u121 (R u81 Z1251 81) 121),Z4157,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,(R u57 Z2078 57),(R u117 Z2780 117)⟩,⟨⟨(R u70 Z673 70),Z3827,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2289,Z2898⟩,⟨⟨Z882,Z3979,Z882,Z882⟩,(R u96 Z1623 96),Z2415,Z3291⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1946 70),(R Z2645 u123 123)⟩,⟨⟨Z528,Z3670,Z528,Z528⟩,(R Z1292 u58 58),Z2150,Z2805⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1508 96),(R Z2326 u125 125),(R u121 Z2944 121)⟩,⟨⟨Z929,Z3999,Z929,Z929⟩,(R u1 Z1655 1),Z2435,Z3307⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3522,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),(R Z4120 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨(R Z577 u92 92),Z3733,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1339,(R (R Z2195 u44 44) u59 59),Z2839⟩,⟨⟨Z752,Z3903,Z752,Z752⟩,Z1532,Z2371,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z969,Z4017,Z969,Z969⟩,Z1760,Z2486,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,Z4024,Z976,Z976⟩,(R u100 Z1778 100),(R (R Z2511 u17 17) u53 53)⟩,⟨⟨(R u1 Z385 1),Z3547,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1997 71),(R u100 Z2687 100)⟩,⟨⟨Z586,Z3756,Z586,Z586⟩,(R Z1348 u59 59),(R Z2217 u123 123),(R u117 Z2845 117)⟩,⟨⟨(R u96 Z771 96),Z3917,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1549,Z2378,Z3198⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3401,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1025 u5 5) u17 17),Z4044,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u100 Z1842 100),Z2579⟩,⟨⟨Z466,Z3582,Z466,Z466⟩,⟨Z1212,(R Z4144 u60 60),Z1212,Z1212⟩,(R u100 Z2048 100),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3786,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,Z2261,Z2882⟩,⟨⟨Z858,Z3951,Z858,Z858⟩,(R u96 Z1570 96),Z2396,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),Z4063,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),(R Z2615 u59 59)⟩,⟨⟨Z498,Z3635,Z498,Z498⟩,⟨Z1270,(R Z4166 u60 60),Z1270,Z1270⟩,(R u121 Z2096 121),(R u117 Z2785 117)⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,(R Z1479 u125 125),Z2302,Z2908⟩,⟨⟨Z898,Z3984,Z898,Z898⟩,(R u96 (R Z1634 u92 92) 96),Z2421,Z3296⟩⟩,⟨⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1952,Z2654⟩,⟨⟨Z548,Z3708,Z548,Z548⟩,Z1312,(R Z2167 u122 122),Z2814⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2358,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u81 Z939 81),Z4004,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1699,(R (R Z2460 u44 44) u64 64),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3372,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z981,(R Z4029 u60 60),Z981,Z981⟩,(R u100 Z1826 100),Z2547⟩,⟨⟨Z425,Z3564,Z425,Z425⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨Z599,Z3760,Z599,Z599⟩,(R (R Z1372 u92 92) u123 123),(R Z2222 u123 123),Z2850⟩,⟨⟨(R u96 Z781 96),Z3925,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1555 u32 32),Z2382,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3413,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u117 (R u81 Z1037 81) 117),Z4048,(R u117 (R u81 Z1037 81) 117),(R u117 (R u81 Z1037 81) 117)⟩,(R u100 Z1849 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3593,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2061,Z2766⟩,⟨⟨(R u6 Z650 6),Z3792,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1445,Z2265,Z2886⟩,⟨⟨(R Z868 u17 17),Z3963,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1575,Z2404,Z3257⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1089 70),Z4069,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1921 6),(R Z2620 u59 59)⟩,⟨⟨Z510,Z3644,Z510,Z510⟩,Z1275,Z2126,Z2790⟩,⟨⟨(R u7 Z694 7),Z3840,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,Z2309,(R u57 Z2923 57)⟩,⟨⟨Z916,Z3988,Z916,Z916⟩,(R u96 (R Z1638 u92 92) 96),Z2427,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨(R Z553 u44 44),Z3715,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1320 u122 122),Z2181,(R Z2829 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1518 96),Z2362,(R u57 Z3106 57)⟩,⟨⟨Z952,(R Z4010 u60 60),Z952,Z952⟩,(R Z1716 u36 36),Z2470,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z998 u92 92),Z4033,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u100 Z1832 100),Z2554⟩,⟨⟨Z434,Z3570,Z434,Z434⟩,⟨(R u96 Z1191 96),Z4134,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z2019,(R u117 Z2729 117)⟩,⟨⟨Z610,Z3767,Z610,Z610⟩,Z1378,Z2253,Z2862⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3935,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u96 Z1561 96),Z2386,Z3211⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3424,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u117 Z1045 117),Z4054,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1857,(R Z2593 u122 122)⟩,⟨⟨Z480,Z3606,Z480,Z480⟩,⟨(R Z1237 u17 17),Z4154,(R Z1237 u17 17),(R Z1237 u17 17)⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1453,(R u100 Z2269 100),Z2890⟩,⟨⟨(R u81 Z876 81),(R Z3973 u60 60),(R u81 Z876 81),(R u81 Z876 81)⟩,Z1586,Z2412,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3465,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),(R Z4074 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1940 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3663,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1283,(R (R Z2142 u46 46) u58 58),Z2794⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,Z2320,(R u57 Z2927 57)⟩,⟨⟨(R u81 Z925 81),Z3996,(R u81 Z925 81),(R u81 Z925 81)⟩,(R u1 Z1649 1),Z2432,Z3304⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4116,Z1132,Z1132⟩,(R u7 Z1974 7),(R u100 Z2679 100)⟩,⟨⟨(R Z574 u92 92),Z3721,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1330,(R Z2192 u44 44),(R u117 Z2836 117)⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,(R u96 Z1523 96),Z2367,(R u57 Z3118 57)⟩,⟨⟨Z962,Z4014,Z962,Z962⟩,Z1736,Z2483,Z3325⟩⟩⟩,⟨⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨(R Z1002 u92 92),Z4039,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u100 Z1837 100),(R Z2563 u58 58)⟩,⟨⟨Z443,Z3577,Z443,Z443⟩,⟨(R u96 Z1198 96),Z4139,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u100 Z2038 100),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3778,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R (R Z1400 u32 32) u60 60),(R u100 Z2257 100),Z2869⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3943,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,(R u96 Z1565 96),Z2390,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z4059,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u117 Z1886 117),Z2601⟩,⟨⟨Z490,Z3613,Z490,Z490⟩,⟨(R u121 Z1255 121),(R Z4162 u60 60),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u57 Z2080 57),(R u117 Z2781 117)⟩,⟨⟨(R u70 Z674 70),Z3828,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R Z2297 u46 46),Z2900⟩,⟨⟨Z884,Z3980,Z884,Z884⟩,(R u96 Z1627 96),Z2416,Z3292⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3473,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z530,Z3689,Z530,Z530⟩,(R Z1293 u58 58),Z2161,Z2806⟩,⟨⟨Z709,Z3875,Z709,Z709⟩,(R u96 Z1509 96),(R Z2327 u125 125),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z931,Z4000,Z931,Z931⟩,(R u1 Z1656 1),(R (R (R Z2456 u44 44) u46 46) u64 64),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1988 71),(R u100 Z2683 100)⟩,⟨⟨(R Z578 u92 92),Z3735,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1344 u59 59),(R Z2196 u59 59),Z2840⟩,⟨⟨(R Z760 u32 32),Z3905,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1534,Z2372,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z972,Z4018,Z972,Z972⟩,Z1763,Z2487,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z977,Z4025,Z977,Z977⟩,(R u100 Z1780 100),Z2541⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨(R u71 Z1155 71),Z4126,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,Z1360,(R Z2219 u123 123),(R u117 Z2846 117)⟩,⟨⟨Z772,Z3919,Z772,Z772⟩,Z1550,Z2379,Z3200⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3403,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R Z4045 u60 60),(R (R (R Z1027 u5 5) u17 17) u53 53),(R (R (R Z1027 u5 5) u17 17) u53 53)⟩,(R u100 Z1846 100),Z2580⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3583,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1216,Z4145,Z1216,Z1216⟩,(R u100 Z2049 100),Z2753⟩,⟨⟨(R u6 Z641 6),Z3787,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1436,Z2262,(R Z2883 u64 64)⟩,⟨⟨Z860,Z3957,Z860,Z860⟩,Z1571,Z2398,Z3245⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3441,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u6 Z1076 6),Z4066,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨Z500,Z3639,Z500,Z500⟩,⟨Z1271,Z4167,Z1271,Z1271⟩,(R u121 Z2102 121),(R u117 Z2786 117)⟩,⟨⟨Z686,Z3835,Z686,Z686⟩,(R Z1480 u125 125),Z2304,Z2909⟩,⟨⟨Z903,Z3985,Z903,Z903⟩,(R u96 (R Z1635 u92 92) 96),Z2422,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1958,Z2660⟩,⟨⟨(R Z550 u44 44),Z3710,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1317 u92 92) u122 122),(R Z2168 u122 122),Z2815⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2359,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z942,Z4007,Z942,Z942⟩,Z1701,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3373,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z984,Z4030,Z984,Z984⟩,(R u100 Z1827 100),Z2548⟩,⟨⟨Z428,Z3566,Z428,Z428⟩,⟨Z1176,Z4131,Z1176,Z1176⟩,(R u71 Z2004 71),(R u100 Z2692 100)⟩,⟨⟨(R Z601 u5 5),Z3761,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1373 u92 92) u123 123),Z2250,Z2857⟩,⟨⟨(R u96 Z784 96),Z3927,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1556 u32 32),Z2383,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3415,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u117 Z1039 117),Z4049,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u100 Z1850 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z474,Z3595,Z474,Z474⟩,⟨(R u57 Z1229 57),(R Z4150 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2064,Z2767⟩,⟨⟨(R Z656 u46 46),Z3793,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1450,(R u100 Z2266 100),Z2887⟩,⟨⟨(R u81 Z872 81),Z3965,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1576,Z2409,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3454,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1091 70),Z4070,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1924 6),Z2627⟩,⟨⟨Z519,Z3645,Z519,Z519⟩,Z1277,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2791⟩,⟨⟨(R u7 Z695 7),Z3841,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,Z2311,(R u57 Z2924 57)⟩,⟨⟨(R Z919 u17 17),Z3993,(R Z919 u17 17),(R Z919 u17 17)⟩,(R u96 (R Z1639 u92 92) 96),Z2429,Z3301⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4113,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1968 7),(R u100 Z2676 100)⟩,⟨⟨Z555,Z3716,Z555,Z555⟩,(R (R Z1321 u92 92) u122 122),Z2185,(R u117 Z2833 117)⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1519 96),Z2363,(R u57 Z3111 57)⟩,⟨⟨Z953,Z4011,Z953,Z953⟩,(R u100 Z1730 100),Z2471,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z999 u92 92),Z4034,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u100 Z1833 100),Z2557⟩,⟨⟨Z437,Z3572,Z437,Z437⟩,⟨Z1193,Z4136,Z1193,Z1193⟩,Z2025,(R u117 Z2730 117)⟩,⟨⟨Z616,Z3773,Z616,Z616⟩,Z1383,(R u100 Z2254 100),Z2863⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3937,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u96 Z1562 96),Z2387,Z3227⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3425,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 (R u81 Z1048 81) 117),Z4055,(R u117 (R u81 Z1048 81) 117),(R u117 (R u81 Z1048 81) 117)⟩,(R (R Z1875 u5 5) u53 53),Z2594⟩,⟨⟨Z481,Z3610,Z481,Z481⟩,⟨(R u121 Z1246 121),(R Z4155 u60 60),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u57 Z2074 57),(R Z2776 u53 53)⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1454,Z2272,Z2892⟩,⟨⟨(R u81 Z878 81),Z3975,(R u81 Z878 81),(R u81 Z878 81)⟩,(R u96 Z1616 96),Z2413,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4075,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1941 70),(R Z2643 u113 113)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3665,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1290,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2796⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,(R Z2323 u125 125),(R u57 Z2928 57)⟩,⟨⟨(R u81 Z926 81),Z3997,(R u81 Z926 81),(R u81 Z926 81)⟩,(R u1 Z1650 1),Z2433,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4117,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,Z1334,(R (R Z2193 u44 44) u59 59),Z2837⟩,⟨⟨Z743,Z3899,Z743,Z743⟩,Z1525,Z2368,(R u57 Z3124 57)⟩,⟨⟨Z963,Z4015,Z963,Z963⟩,(R (R Z1744 u66 66) u97 97),Z2484,Z3327⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z3386,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1003 u92 92),Z4040,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u100 Z1839 100),(R Z2565 u58 58)⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨(R u96 Z1200 96),Z4140,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u100 Z2042 100),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3780,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1428,(R u100 Z2258 100),Z2871⟩,⟨⟨(R (R u81 Z840 81) u113 113),Z3945,(R (R u81 Z840 81) u113 113),(R (R u81 Z840 81) u113 113)⟩,(R u96 Z1566 96),Z2392,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),(R Z4060 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u117 Z1892 117),Z2604⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4163,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,(R u57 Z2081 57),(R u117 Z2782 117)⟩,⟨⟨(R u70 Z676 70),Z3829,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),(R Z2299 u46 46),Z2901⟩,⟨⟨Z886,Z3981,Z886,Z886⟩,(R u96 Z1628 96),Z2418,Z3293⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨Z532,Z3690,Z532,Z532⟩,(R Z1294 u58 58),(R Z2164 u122 122),Z2811⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1510 96),(R Z2328 u125 125),Z3095⟩,⟨⟨Z933,Z4001,Z933,Z933⟩,(R u1 Z1659 1),(R (R Z2457 u44 44) u46 46),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3543,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4122,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R Z579 u92 92),Z3737,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1345 u59 59),Z2203,Z2841⟩,⟨⟨(R Z763 u32 32),Z3907,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1545,Z2374,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z973,Z4021,Z973,Z973⟩,(R Z1768 u36 36),(R u57 Z2490 57),Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470804 ok2470804)
