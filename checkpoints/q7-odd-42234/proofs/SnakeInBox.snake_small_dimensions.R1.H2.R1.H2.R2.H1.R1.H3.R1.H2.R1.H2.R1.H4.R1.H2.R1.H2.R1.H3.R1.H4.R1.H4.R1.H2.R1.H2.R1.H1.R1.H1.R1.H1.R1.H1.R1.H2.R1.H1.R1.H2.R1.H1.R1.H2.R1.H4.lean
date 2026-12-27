import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16644735060) (lf 286739) (lf 286739)) (lf 7583703087) (lf 1794139) (lf 140203773386943)) (node (lf 5570256915) (lf 1135011022429913244) (lf 193520355377184) (lf 3342661)) (node (lf 10537361557) (lf 127007486173379) (lf 9150666052579048063144) (lf 3539325)) (node (lf 6912598055) (lf 16040845519) (lf 140203773485231) (lf 1376273))) (node (node (node (lf 565253) (lf 131956697071716) (lf 565253) (lf 565253)) (lf 12550840499) (lf 120410684874907) (lf 3195139)) (node (lf 117108525670547) (lf 139650795946142) (lf 8634112179769926238370) (lf 3490133)) (node (lf 12819112095) (lf 1044949476048404616) (lf 1941613) (lf 12482723845)) (node (lf 1044931881915941000) (lf 5839151171) (lf 141303419363561) (lf 14228324436))) (node (node (node (lf 630829) (lf 17047683198) (lf 630829) (lf 630829)) (lf 11584834534455804051482) (lf 1135028616763637916) (lf 3326221)) (node (lf 711652314142883974) (lf 15235326147) (lf 1892455) (lf 3375461)) (node (lf 2617548835) (lf 981897982156300482) (lf 139104127639757) (lf 17046741118)) (node (lf 3020251173) (lf 1531270608053633044) (lf 1859763) (lf 15436415078))) (node (node (lf 1695903) (lf 855786745484361882) (lf 122610245099727) (lf 3162411)) (node (lf 120407194837147) (lf 14295867589) (lf 136905372803303) (lf 3482023)) (node (lf 1315075282931302404) (lf 8707854109071898132676) (lf 62129856897071) (lf 15301640199)) (node (lf 4228259887) (lf 122609976533143) (lf 141304224653533) (lf 17047126142)))) (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 132503030849709) (lf 1558297154224209946) (lf 1153061708313116862)) (node (lf 14161191059) (lf 516155) (lf 6778806307) (lf 3162443)) (node (lf 12684894365) (lf 14027382981) (lf 130307900334283) (lf 3441023)) (node (lf 127005338427555) (lf 7583965261) (lf 9372026984762366017710) (lf 12482723857))) (node (node (node (lf 1613957) (lf 15705358438) (lf 1613957) (lf 1613957)) (lf 12550824083) (lf 990912328639266970) (lf 3350935)) (node (lf 117110136316053) (lf 499745) (lf 1603340847750594596) (lf 3473751)) (node (lf 14966579355) (lf 1663051) (lf 68727060930637) (lf 14630821978)) (node (lf 102816082665643) (lf 14295916739) (lf 141303419314353) (lf 15436284006))) (node (node (lf 1679493) (lf 105016045559963) (lf 6376087631) (lf 3260687)) (node (lf 119307280507017) (lf 14161633475) (lf 131407277777095) (lf 3359079)) (node (lf 3422904355) (lf 5167996997) (lf 139104396091597) (lf 1245191)) (node (lf 11611234469) (lf 990910679573217476) (lf 140754200363224) (lf 16912810108))) (node (node (lf 401425) (lf 8389107771) (lf 140202699612319) (lf 3309873)) (node (lf 102815008776339) (lf 1630279) (lf 136904835915945) (lf 3473779)) (node (lf 125905692565667) (lf 7449731147) (lf 140203907735787) (lf 1916935)) (node (lf 91277957943850287122169894) (lf 999917878962077846) (lf 140754468831420) (lf 126456320278586)))) (node (node (node (node (lf 1597575) (lf 16644751446) (lf 1597575) (lf 1597575)) (lf 1080961229026295952) (lf 122610379350219) (lf 141304358969585)) (node (lf 12013756563) (lf 8523341855) (lf 15772459235) (lf 3342667)) (node (lf 14832607389) (lf 14564335813) (lf 131407411962027) (lf 1089553)) (node (lf 1035923583015338118) (lf 16174948557) (lf 1974385) (lf 15435874321))) (node (node (node (lf 1122439) (lf 139653412798566) (lf 1122439) (lf 1122439)) (lf 103366241173652) (lf 121510733455517) (lf 3514795)) (node (lf 1237015) (lf 5033730115) (lf 130307766132933) (lf 3440987)) (node (lf 8191210140627843104918) (lf 129206509478091) (lf 13429734148748914294828) (lf 15436128358)) (node (lf 129205167038635) (lf 14430134419) (lf 9445818464107209818288) (lf 16912679036))) (node (node (lf 918828892453732484) (lf 105015911276715) (lf 6376054815) (lf 3195157)) (node (lf 972861642219094152) (lf 55531042021443) (lf 1071984270166999206) (lf 3506535)) (node (lf 15235063971) (lf 13758980293) (lf 9298240007368016167116) (lf 1474567)) (node (lf 12685025453) (lf 990910679573102740) (lf 140754200363224) (lf 14362771542))) (node (node (lf 1450129) (lf 103916399665309) (lf 1004422578034032798) (lf 3391803)) (node (lf 837756402579759250) (lf 12027736546106338197510) (lf 132506789388457) (lf 3187075)) (node (lf 125906229469349) (lf 14027448523) (lf 132507192058063) (lf 2031623)) (node (lf 16040468655) (lf 16711885015) (lf 210015244632158) (lf 138550948364346)))) (node (node (node (node (lf 873787397950718084) (lf 16644784218) (lf 873787397950718084) (lf 873787397950718084)) (lf 417827) (lf 121510733373595) (lf 141304291852528)) (node (lf 1243008891726479364) (lf 140200551866527) (lf 15504007363) (lf 3375445)) (node (lf 4228112411) (lf 15637979273) (lf 1071986469458690218) (lf 1376261)) (node (lf 792726454291169416) (lf 6107603027) (lf 1657386792661942320) (lf 2031761))) (node (node (node (lf 11342651529) (lf 17047568510) (lf 11342651529) (lf 11342651529)) (lf 3422871575) (lf 139103053717661) (lf 3195149)) (node (lf 87421443301523) (lf 6644359235) (lf 1062977070778040484) (lf 3408225)) (node (lf 88521290514576) (lf 120410416439491) (lf 132507057873069) (lf 16107217008)) (node (lf 129205167022243) (lf 1744981) (lf 811059) (lf 14228455508))) (node (node (lf 1302663) (lf 855787295844221098) (lf 69825364451415) (lf 3244315)) (node (lf 50031738740763) (lf 15369543875) (lf 132506789404901) (lf 3375473)) (node (lf 15235113123) (lf 14832771277) (lf 9298240007367613317292) (lf 14362001415)) (node (lf 15906349229) (lf 1540278906820018198) (lf 208915598770236) (lf 1917108))) (node (node (lf 1812111379) (lf 139100905971885) (lf 6376005665) (lf 3440961)) (node (lf 1946378261) (lf 14430101703) (lf 16712081641) (lf 3416479)) (node (lf 8412526037914533249156) (lf 14966972619) (lf 140203773485287) (lf 17046683655)) (node (lf 12819226791) (lf 14564368537) (lf 1720444884026638398) (lf 125358553464916))))) (node (node (node (node (node (lf 548883) (lf 138552693194836) (lf 548883) (lf 548883)) (lf 7583703085) (lf 1558297154224275530) (lf 140754603065566)) (node (lf 10134659219) (lf 1135011022429847708) (lf 1859683) (lf 3162439)) (node (lf 12684861595) (lf 127008023044291) (lf 131407546245347) (lf 3359103)) (node (lf 96218610196643) (lf 8781650092566125297862) (lf 140203773452495) (lf 1376401))) (node (node (node (lf 1122437) (lf 16644866148) (lf 1122437) (lf 1122437)) (lf 12148170915) (lf 999920078253867210) (lf 3219847)) (node (lf 117110136283283) (lf 1144019321196232862) (lf 1876069) (lf 3359063)) (node (lf 14966595743) (lf 1044953874094915720) (lf 68727060930661) (lf 14228168788)) (node (lf 1400875) (lf 5839151123) (lf 132507192074417) (lf 14362542166))) (node (node (node (lf 9887797121271134814212) (lf 139654889193596) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11584834533905444192282) (lf 1135028616360984732) (lf 3162383)) (node (lf 963853893275631750) (lf 13624729795) (lf 1612349146651181126) (lf 3424613)) (node (lf 2885984291) (lf 1053955576194228418) (lf 139104127639725) (lf 139271)) (node (lf 3288703013) (lf 121510599237829) (lf 1728691) (lf 1917096))) (node (node (lf 1695919) (lf 1548349) (lf 140202699612375) (lf 3244331)) (node (lf 102814874558611) (lf 15369609413) (lf 16175145191) (lf 3359091)) (node (lf 99517145063587) (lf 5436465227) (lf 69826438291535) (lf 15301927012)) (node (lf 7449468971) (lf 999917878962176198) (lf 141304224653501) (lf 116560715481146)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 1558295504352788506) (lf 140203706269886)) (node (lf 10403111059) (lf 8523341883) (lf 6913024067) (lf 3195211)) (node (lf 14832378013) (lf 15637995717) (lf 130307900334251) (lf 3473791)) (node (lf 783718705347707014) (lf 12396716465226540220432) (lf 8855513644349823500462) (lf 14362001425))) (node (node (node (lf 188423) (lf 131956831289446) (lf 188423) (lf 188423)) (lf 837768498751226002) (lf 999919527894007962) (lf 3416479)) (node (lf 117110136348821) (lf 1441185969645944864) (lf 1603336999258325028) (lf 3490135)) (node (lf 12819095703) (lf 1486230763086635074) (lf 68727060930605) (lf 15301640197)) (node (lf 129204361732267) (lf 14295916691) (lf 9445818464107210014928) (lf 1917080))) (node (node (lf 1417373) (lf 103916399648939) (lf 8523604059) (lf 3293455)) (node (lf 720660063086346376) (lf 15235375299) (lf 131407277777063) (lf 3408231)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 139104396091565) (lf 1245319)) (node (lf 12684992683) (lf 990910679573217428) (lf 17181909224) (lf 17047027838))) (node (node (lf 663569) (lf 8389107757) (lf 140202699579599) (lf 3424567)) (node (lf 120407194820755) (lf 56630687883331) (lf 15638257833) (lf 3506547)) (node (lf 125906229436579) (lf 6375989319) (lf 132507192090831) (lf 1917063)) (node (lf 11879702699) (lf 999917328870719638) (lf 140754468700348) (lf 15704997946)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 1080961228892078224) (lf 122610379350171) (lf 141304224751857)) (node (lf 14161240211) (lf 8523341883) (lf 15369789635) (lf 3178833)) (node (lf 8117414157133615939732) (lf 15638077637) (lf 131407411765419) (lf 1187973)) (node (lf 128104447402149) (lf 1080978823360118928) (lf 62129856946225) (lf 1916945))) (node (node (node (lf 1237127) (lf 16108044400) (lf 1237127) (lf 1237127)) (lf 99517749035156) (lf 139103053766861) (lf 3547567)) (node (lf 5838659603) (lf 5570601027) (lf 130307766132901) (lf 3490139)) (node (lf 1318945) (lf 120410282221763) (lf 132507057873125) (lf 1916933)) (node (lf 102816082649251) (lf 14698569923) (lf 9445818464106941382832) (lf 17046896766))) (node (node (lf 385055) (lf 105015911276699) (lf 8523604047) (lf 3277077)) (node (lf 972865490711134344) (lf 55531042086981) (lf 1044962122311188646) (lf 3539303)) (node (lf 11476983971) (lf 14832738507) (lf 9298240007368016167084) (lf 1474695)) (node (lf 15906250925) (lf 1761367) (lf 140754200363224) (lf 14631207002))) (node (node (lf 1712273) (lf 139100906021045) (lf 1144036915530088606) (lf 3440955)) (node (lf 981871590655615122) (lf 13893165251) (lf 16712016101) (lf 3219847)) (node (lf 125906229502117) (lf 14966989007) (lf 132507192058031) (lf 2031751)) (node (lf 11745452199) (lf 14564384921) (lf 210015244632126) (lf 139650460008506)))) (node (node (node (node (lf 1089541) (lf 139652607492186) (lf 1089541) (lf 1089541)) (lf 417811) (lf 122610245066955) (lf 141304157634800)) (node (lf 99516071190675) (lf 105015844126878) (lf 15504007331) (lf 3391829)) (node (lf 6375596059) (lf 15638077577) (lf 1071986469458493610) (lf 1376389)) (node (lf 1044931881915957412) (lf 5704933443) (lf 1657386792527724592) (lf 1376408))) (node (node (node (lf 6198790635083801870468) (lf 16644964464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1396149972701069334) (lf 1135028616763703500) (lf 3244301)) (node (lf 118207768879251) (lf 6644392003) (lf 1044961022799544484) (lf 3440993)) (node (lf 88521290481808) (lf 129206509461699) (lf 139104127639781) (lf 2031621)) (node (lf 837765199746654370) (lf 186922681647172) (lf 679987) (lf 14362673238))) (node (node (lf 1433735) (lf 855787295844221082) (lf 69825364451407) (lf 3277083)) (node (lf 10404224882845128286226) (lf 117111747289283) (lf 136904835916005) (lf 3408241)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 1957999) (lf 14362402902)) (node (lf 8707709976289488486564) (lf 1540282755446259734) (lf 25502392380) (lf 16107602032))) (node (node (lf 3422724115) (lf 139100905971869) (lf 23623090256) (lf 3522881)) (node (lf 4093878299) (lf 15503843527) (lf 136905372803241) (lf 3441021)) (node (lf 8412526040113757855876) (lf 16040714443) (lf 131407411994831) (lf 17046757502)) (node (lf 16040452263) (lf 136903762026649) (lf 141304358887647) (lf 126458065109076))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652204838996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11216124826914795126800) (lf 12765570287405265141786) (lf 140754603065534)) (node (lf 10403094675) (lf 1135011022027194524) (lf 6913040483) (lf 3227975)) (node (lf 14832345243) (lf 127008023109831) (lf 131407546245323) (lf 3383707)) (node (lf 127004935774371) (lf 1712209) (lf 140203773452463) (lf 1474577))) (node (node (node (lf 1220741) (lf 138553766936676) (lf 1220741) (lf 1220741)) (lf 12148170899) (lf 999920078253867162) (lf 3227907)) (node (lf 99516339658901) (lf 4228358193) (lf 59930162520133) (lf 3408215)) (node (lf 10671579287) (lf 1044953874766020744) (lf 62129722662989) (lf 14362001413)) (node (lf 1342097980676988962) (lf 14430150867) (lf 141303419347177) (lf 14630977626))) (node (node (lf 1286277) (lf 105016045559987) (lf 1826911) (lf 3211535)) (node (lf 963857191877664902) (lf 14161600707) (lf 1612349146651181094) (lf 3457381)) (node (lf 3422855203) (lf 1679437) (lf 139104396091621) (lf 1105937)) (node (lf 7315365933) (lf 121510599237781) (lf 15168323762) (lf 16107503728))) (node (node (lf 927837191354318982) (lf 4094124077) (lf 122610245099679) (lf 3309867)) (node (lf 120407060603027) (lf 15369674949) (lf 132506789404841) (lf 3391859)) (node (lf 125905424130211) (lf 5436465223) (lf 69826438291503) (lf 15435874311)) (node (lf 4228243495) (lf 999917878962176150) (lf 141304224522429) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 15705227350) (lf 1204359) (lf 1204359)) (lf 797232803100295312) (lf 12765570287405265141786) (lf 141304359002361)) (node (lf 12013723795) (lf 1040447) (lf 6913024035) (lf 3244363)) (node (lf 12684861589) (lf 15638143175) (lf 130307900137643) (lf 3506559)) (node (lf 1035920284480454790) (lf 132505178595533) (lf 9372026984762365821102) (lf 14630920282))) (node (node (node (lf 319495) (lf 16644882534) (lf 319495) (lf 319495)) (lf 103915996881045) (lf 121510733455565) (lf 3449251)) (node (lf 6641530511650192507012) (lf 1597507) (lf 1603340847750348836) (lf 3359067)) (node (lf 14966579351) (lf 113813212455107) (lf 68726792429645) (lf 15301910628)) (node (lf 102815948431523) (lf 14698602707) (lf 9445818464107210014896) (lf 16107372656))) (node (node (lf 1679517) (lf 103916399648923) (lf 6376087583) (lf 3326223)) (node (lf 7969714099905612644488) (lf 8338874188302428700867) (lf 131407143297191) (lf 3424615)) (node (lf 11208532131) (lf 7315497029) (lf 139104127590605) (lf 1376263)) (node (lf 15906218155) (lf 972894631594852500) (lf 17181909208) (lf 12483723322))) (node (node (lf 1187977) (lf 8389107741) (lf 140202699579551) (lf 3522871)) (node (lf 120409073901723) (lf 56630687948871) (lf 136905372803301) (lf 3252619)) (node (lf 99517413531813) (lf 7449731143) (lf 132507192090799) (lf 16107044871)) (node (lf 11879702695) (lf 14564384981) (lf 139104060407996) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 121510733439179) (lf 141304291885304)) (node (lf 7748434236364146507923) (lf 8523341855) (lf 15369789603) (lf 3211601)) (node (lf 1302559) (lf 15638143173) (lf 129207851638955) (lf 1245189)) (node (lf 97318121824393) (lf 1728595) (lf 1657386792662171728) (lf 16107044881))) (node (node (node (lf 1368199) (lf 2031850) (lf 1368199) (lf 1368199)) (lf 846776247694688404) (lf 139103053766813) (lf 3383707)) (node (lf 5838725143) (lf 6644342851) (lf 128108474179749) (lf 3318163)) (node (lf 270367) (lf 129206375243971) (lf 139104396091627) (lf 1917061)) (node (lf 129204361715875) (lf 14698569875) (lf 9445818463007429755056) (lf 1474728))) (node (node (lf 9961593105864873607174) (lf 105015911211163) (lf 8523603999) (lf 3227927)) (node (lf 972865490711117960) (lf 11953940561512599404548) (lf 1071984270166769830) (lf 3309933)) (node (lf 12013854883) (lf 15906480331) (lf 8855504637150434525356) (lf 12482723847)) (node (lf 12684992677) (lf 1540282755446358086) (lf 2072701) (lf 15302295652))) (node (node (lf 1204243) (lf 139100906021037) (lf 1144036915530023070) (lf 3522875)) (node (lf 981886983818403986) (lf 14430036163) (lf 136904835899561) (lf 3375485)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 140203907735759) (lf 16912449543)) (node (lf 12819226795) (lf 136903762043033) (lf 210015244501054) (lf 117661971955796)))) (node (node (node (node (lf 172037) (lf 126459138850916) (lf 172037) (lf 172037)) (lf 3959840803) (lf 122610245066907) (lf 3162371)) (node (lf 117108257235091) (lf 139650796044462) (lf 15772442819) (lf 3424597)) (node (lf 6375858207) (lf 1044953874766020804) (lf 1062978719843958954) (lf 1474565)) (node (lf 1044928033423917192) (lf 5704933395) (lf 132507192107241) (lf 1474712))) (node (node (node (lf 368645) (lf 139654083887216) (lf 368645) (lf 368645)) (lf 1531963) (lf 995415378645057692) (lf 3260685)) (node (lf 118208171548823) (lf 13356277955) (lf 1062975421309026468) (lf 3490145)) (node (lf 88521156264080) (lf 129207314800843) (lf 130307900350669) (lf 2031749)) (node (lf 1053937981860438178) (lf 186922681647124) (lf 203416228479026) (lf 14631108698))) (node (node (lf 1695879) (lf 855787295844155546) (lf 69825364418639) (lf 3424547)) (node (lf 10404368998033204142098) (lf 125907840311491) (lf 15638257893) (lf 3441009)) (node (lf 1351717) (lf 15906480325) (lf 69826572574823) (lf 14630469639)) (node (lf 1433647) (lf 12617996332616565440534) (lf 208915598770236) (lf 2031796))) (node (node (lf 1812127763) (lf 851282596235411612) (lf 23623090208) (lf 3547567)) (node (lf 4093911069) (lf 15503909063) (lf 16175145129) (lf 3473789)) (node (lf 56628003266595) (lf 14966972615) (lf 131407411994799) (lf 1245201)) (node (lf 16040583343) (lf 16711884953) (lf 141304358887615) (lf 15705210964))))) (node (node (node (node (node (lf 1204357) (lf 119861129461846) (lf 1204357) (lf 1204357)) (lf 97318524526761) (lf 1558297154224275482) (lf 140754602934462)) (node (lf 12013707411) (lf 1564735) (lf 6778806339) (lf 3342663)) (node (lf 10805813397) (lf 8486466157489704943750) (lf 131407546245291) (lf 3408255)) (node (lf 127005338443943) (lf 7583965263) (lf 9372026984762366017742) (lf 1474705))) (node (node (node (lf 1351813) (lf 139653278580836) (lf 1351813) (lf 1351813)) (lf 12550824099) (lf 999920078253801626) (lf 3326211)) (node (lf 117108525703317) (lf 4228358177) (lf 1603340847750594628) (lf 3424599)) (node (lf 12819095707) (lf 1044953874766004360) (lf 62129722662957) (lf 14362386518)) (node (lf 1342104577880981547) (lf 14698586323) (lf 141303419347153) (lf 15302066276))) (node (node (lf 1417349) (lf 105016045559979) (lf 6376087639) (lf 3244303)) (node (lf 963857191810515078) (lf 15235342531) (lf 1612345298024710182) (lf 3506533)) (node (lf 3422871587) (lf 5436448843) (lf 132507057823949) (lf 1187975)) (node (lf 11879686315) (lf 121510330671253) (lf 141303956185305) (lf 2031784))) (node (node (lf 270353) (lf 4094124061) (lf 140202699612367) (lf 3457327)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 16712016103) (lf 3424627)) (node (lf 99517413499043) (lf 5302214727) (lf 132507192090855) (lf 15436144742)) (node (lf 7449600047) (lf 972895731106496662) (lf 140754468831452) (lf 125356808634426)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 1080961229026328720) (lf 122610379350227) (lf 141304359002353)) (node (lf 14161207443) (lf 8523341871) (lf 15504023779) (lf 3260747)) (node (lf 14832345237) (lf 14564253833) (lf 131407411962059) (lf 1105925)) (node (lf 1035923583082487942) (lf 16174948559) (lf 9372026984762097385646) (lf 15301640209))) (node (node (node (lf 581639) (lf 138553901154406) (lf 581639) (lf 581639)) (lf 103366241173668) (lf 139103053766869) (lf 3482023)) (node (lf 7822122132367603810436) (lf 4765294659) (lf 128108474425541) (lf 3391835)) (node (lf 14966841503) (lf 120410416455883) (lf 68726792429613) (lf 15435874309)) (node (lf 129204227498147) (lf 14430134467) (lf 8892402629997261095088) (lf 2031768))) (node (node (lf 1679533) (lf 103916399583387) (lf 8523604055) (lf 3178773)) (node (lf 972865490711134356) (lf 1613893) (lf 1071984270166999238) (lf 3457383)) (node (lf 11476967587) (lf 14027432139) (lf 139104127590573) (lf 1376391)) (node (lf 11879686309) (lf 990909030104334484) (lf 16712007896) (lf 14228553812))) (node (node (lf 1319057) (lf 103916399665325) (lf 1144036915530088654) (lf 3359035)) (node (lf 120409073868947) (lf 12027664488512300269574) (lf 16175145189) (lf 3449251)) (node (lf 125905692598437) (lf 7449862223) (lf 140203907735783) (lf 16107233392)) (node (lf 12819243183) (lf 136903762043093) (lf 2089087) (lf 16644522042)))) (node (node (node (node (lf 1597603) (lf 125358956118106) (lf 1597603) (lf 1597603)) (lf 483379) (lf 121510733439131) (lf 141304291885296)) (node (lf 1220629) (lf 140200551866543) (lf 15772475619) (lf 3342673)) (node (lf 2080595991) (lf 14564237449) (lf 1071986469458690250) (lf 1245317)) (node (lf 97318121808009) (lf 5839167571) (lf 1657386792662171696) (lf 2031633))) (node (node (node (lf 1630343) (lf 16913350780) (lf 1630343) (lf 1630343)) (lf 103366241058964) (lf 139103053717709) (lf 3178765)) (node (lf 10256777031044682629126) (lf 5033746499) (lf 1062977070778040516) (lf 3375457)) (node (lf 270365) (lf 129207314784459) (lf 132507057873101) (lf 16107044869)) (node (lf 129205167055019) (lf 8043744303020015894674) (lf 811091) (lf 12483625018))) (node (node (lf 1302673) (lf 102816351084699) (lf 52232909938767) (lf 3195163)) (node (lf 1269787) (lf 14295802051) (lf 1071983720075411622) (lf 3285391)) (node (lf 12013887651) (lf 14027432133) (lf 9298240007368015970476) (lf 14228185172)) (node (lf 15906218149) (lf 1540282755446358038) (lf 25502392428) (lf 15436513382))) (node (node (lf 1543675923) (lf 139100906021021) (lf 1144036915261587614) (lf 3350935)) (node (lf 1286173) (lf 15503777987) (lf 15638241449) (lf 3391869)) (node (lf 8412490009117514285188) (lf 13893198023) (lf 140203907735727) (lf 16912539772)) (node (lf 16040452267) (lf 16711885013) (lf 1720444884026638398) (lf 119860995244116)))) (node (node (node (node (lf 303109) (lf 15705342052) (lf 303109) (lf 303109)) (lf 3959840787) (lf 122610245001371) (lf 3187075)) (node (lf 99516339626131) (lf 139650796044446) (lf 15772442787) (lf 3473749)) (node (lf 10805829783) (lf 972891882010476680) (lf 1071985919098699946) (lf 1474693)) (node (lf 1044931881915957384) (lf 6107619411) (lf 141303419363565) (lf 12483493946))) (node (node (node (lf 368669) (lf 16913465468) (lf 368669) (lf 368669)) (lf 11584834534455804051498) (lf 1135028616763703452) (lf 3293453)) (node (lf 118208171532435) (lf 13624713411) (lf 1062977070777794724) (lf 3514795)) (node (lf 1335331) (lf 129207314768067) (lf 130307900350637) (lf 16912523388)) (node (lf 1053944579064422562) (lf 1531270608053633044) (lf 1859795) (lf 15302197348))) (node (node (lf 1433759) (lf 846779546229620890) (lf 69825364418591) (lf 3227941)) (node (lf 102815008792731) (lf 125908377182403) (lf 128108608659625) (lf 3457393)) (node (lf 55528357404707) (lf 15906611405) (lf 62129856897103) (lf 14630838362)) (node (lf 3288719399) (lf 122610110881991) (lf 208915598770236) (lf 16912908412))) (node (node (lf 3422773267) (lf 1135011022429913260) (lf 193520355377184) (lf 3178821)) (node (lf 4093878293) (lf 118211393151171) (lf 16712016041) (lf 3506557)) (node (lf 6912532515) (lf 16040714439) (lf 140203773485263) (lf 1245329)) (node (lf 8781505959783715651750) (lf 1117012018962530456) (lf 141304358756543) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff42e849d58072032a4e9c15502a609624e8c2e9099d273e01c83fd01a5273648285d89397072412c49c98af2182a4e3c1b104b927160dc82589387088412c49c185ea0f8a4dfc4630c151b6e1d685c48db3148c36d46c98db21b224dec4ff129126ee19d82cc93730e7c3fb46db8b2e176445c86da936f0b8c25b455384c2096408188608aa31544027855292a7024c4a946838de21a0a4dac217052609022aac04d009615524d9c3a7085e17ac49289b188460764081888300a126be17d84d2853f04ac0978892853b0a7c02f829c81fb1bec35d80fd0bb526b621c843700a126ae119822f021a02ba4d4c2690fd5269e27d85ca8dcb1b942de49a58c22233a469c03511a5268e2bb82970c09268601a81f90315267e01280290799233e1f888ce897f13b425f499d874a0fbc1e5499b8ee60192164c425084e0b241a14999890a20a2321c6f10c85265e15f8342932b009408688d0927f16f449f83d49327009401483ce9323186c301498f87761a7c255498d8c1a180a4c5c6110b911c0e37a87050e06240231ac4850c6a130a34ec6ef0d39262612b85c4930f0eec426c84d0d39261631586da93071a7c25346c38dde1b0a4c0c5150855259e1f6896681fb03f423e466d8cfa19b24bfc51504c125f604880f092f715e4301497987aa130c36786a8845708ac2e248a5890a15742de85f1114a1b9a4bbc4e70b9125d647189470be925ce27385ce8dbf1b8436f4971844217124b7c2250b89239e27788e692db0e941f1496b891e05c426f84ba92d323f42f843b78026005c1db46478c8e0152344c6f10d120caa35ec6bf0d79259e1d2885692670054077893292cb170c19f885f04ae10aa4b1c15d09511bde27985c88c6b1b2431a86f50bad18ae31586f70bad25862ae85f092bf226c37a46d98e0a1b624aec58f0a2d256e48285da92b3175c48285f092af11f42ed88b90d71223e24f888e92ab028c11a42a7854e11f24a9c9410b8925462888260929f0fd42e6494d851a17e24a5c521094d25261f885ce8cd71bbc33549478e121b3637786cc928b1c3431883ba9287125c28b494180260054250493f8d4a1be4372493d84c6176a434c869126924ee1cb83ba92730ed4078493785d20c82360c6c1095124d61cb83bc92670d0c21548b3851622ca498c60f0bd119ee30785e68c6718cc33d492f868610a2472c44f0be117761cb83bd11ca1772316c5dd0c5a1b0a496c4e11257184c2e5492984c608ba310c6f30c4118e631c80548c6f13ac267461f8c6e010a30ec61f0c3922f61d688bc8bef0a2c2fb49278de21a22140c2bf06a20b9a13fc281009609fa492c3a70849248e2f585e908722342490c485105a159c41a491f8dea18d43818858811b0234060491d8ae60624268491b91060d02487c305121d24661ad82e6922f123c25d4865886a219248ac2fb099d244e27184d092230b6425d490f8ae2133a486c521096d242e0ea805092130a342f94719892e133a38ac73b0e3223ec38a49078bae241645886f491f30fd42e747198e7623e42e38718915b13cc27388ac8e33233438c49038ad2221a480c44f11ff0a342fa48fd914e0f52353c6ef0d4d21a643483d48d471c1435148fb87fa173247cc71511ef0ff42e748f5874e1712479c4910b8919360b884f1092214cc25c462980aa18a432648f18b821462477c0ef085522b639788ad0e5523b613985ec91d703bc13045638ac617c2360c8b10d8123a629085d8915b008400f88ac91cf0b9425b48d18a922342472c62d0d39238e2ae88e1890a130a46fc485098d2376242855d0989236e22785f491b311ac46bc5830c05235617e84ce8d6f22c435b48d383f20192468c54b00a1233e27c85c8919b13fc2e748cb825e0a821b7c5f506de17ca464c22104b5195e3798656918f148c44b48c5867e10a2461c27304b50efe010801d077d23060b884f709710efe1cb83be917f09a42ed48bd88c20cf421548bb8a9e014245cc6f90ded2286010801d114122de26d85ce916b11142fa48b3889617d2362c46507d51a8619f842a8c6318c4350469f8d8a1b8434f469b8df21a6a458c7050e0522be23183ea915b1214255466f8c6a19ba455c53b0bd122a61fb85c8914f1a9c452c6ef0e11228e17e84d28d0b1bb43424457873e115c17683d491430e641df489f874a0fb41f3489d85fa139c1f884d30b7e0f9a44dc7050d9122661ad8050912f12142544895822211041a9835f0a39220e1a9888291270e941f783e491130dfc44448918b0a0dfc032488f8372147a446c18509d2134a445c5670a3d22260fe8064910f1844301488586aa10a2441c3550bcd22062e1824d084921fe0d4825c90fb15d443dc60f0c0521e605a80b310a51b3e37086ce90ef025c1de4875811a1712439c29908da182a438c25b025e1092437c0ef084918be31786c490d321a4351486d86be145a435c4970b8921a631a869890cf12f425b84f502e92196219805090c709dc42e48618a32147c0ec835500a1191630686068c731914311c0430c4618e230ec61d0009217e24e833f0a3921762a1854100a1216e19e84670845216614985f290af0bf41f1485585e60ce4166485382fe0604428c00500aa18843798644909f191402a484d8bae18b631686fa90970b0415f851690930614269484781520f32422c1710975) (ReplayFast.packedGroup 6 0x17c42ae882880d718bc320406980d601a42cc48bb8a9a22ea547c02f00560f6234bc0430d2d29861458a610be92a3627085ce8a5314a42eb4a8b8a561762544c5270b2d2a1e1cc83ba950b04dc23e4a83874e10bc1e54a8187fa1bca53fc351085129f627984b894f70e941d3881a942b0e841ea46d580d62852298c6d50a6129e61748a77872e0f5253ac4e711a925ce1fe897290af0fc442b4a73889623fa538c777085129a6534842294df14cc25b4a6d893e1712206c6ab081929ae094809494d304a42144a67820202140564a6582020f3a531c53b0bd92986530870680fb01f44da47878f0e0034008800f0dc1298645c88be8e87042c06a434786561a4402187430009045e1a3847a80fb045c03e80dc94bf0fec2e64a5d801e1aca0e0c00f0dcd06960a181c103490e8e03b83a307ad23f617283c88ac70e8c03e83d688bb117447e856294b71f6c2ae87d694b317ac2f4854f10c9295e24484870c4129562278a4494a70e6c1ce862094a30fc41f24a4f892212e2526c15303751bde1fe86f694970e5c40a497787e225da524c3fd12ed291e24f81af0a3129161cb83d694870e5c3254a418022003401a4a3f892214fc25e4a3d8a4a0e242ca49b18bd6179c4d8842493670de44cb4883885e17ac2f381d9074e264c4d98a3d021a01444418429010a1dda51ec3a7085e28ee1fb83ca9473159c2674683897612dc0eb81748cff1a0c33f4a37914e17c251ac48f096d28ce27085ca94631c24240c2170c95019e035806709011a3e32d868f0655205e4048447102d1e363c68011001a003c3574a2f85aa0014340468985aa1a2433f4a2d842e1ab2515c4850912289a514c6ad0e0d289e017836705e200143434a2589ce172a511c2d307751a3619586250d19288624286ac943f1f4c22387d08ca3213c3288098943b1a2c195481b9036112c227880690372054223881a943706ac28d4a1986e60df41924a1794060b1c1f345538372154a50ac389070e18e2509c1f703f6056a508c18909ad283e0dc89e50a3128364f285169417018c1bc8a098a3e1bc40dd4a0789c6133a502c37d06f20b32501c03700660f9a500c12d0189254e3b9879e92671dcc3f5477b86fa08323bbc12901e11d163a288328ee70a4c2fa476f8702163c3b5c05f08ed1d9e013802504651d8e24f847384461712237c47300c211ba3afc05d00b211da3adc5a10b4a145a3abc3a9093a17123a9c12d018d1d3e24c84ce8e97088c2e28151045d1d1e1188237044605da3a2c523103d1cfe39e844107911cf61e6810f07911ce611283ab0b891c4e15f82db0e251c4600982250e211cd62eb85230fa91cc602680f08e5b009c01282368e5300dc01a84d68e27145c37885588ddf053c377471181461c3e119823103aa05da382c3f712e51be619f82cc8de713cc2e746f18a2e073428f46ef839205d200cc73900311bb639386f08dd71c8c37746e98e7e1bb2373c73d0dd51b963a086e88dc71cd437346e18e3e1b9236bc7170dc51afe39886e08d6b1cb436b46b38e361afa357c7290d6919de38986b280cb1c443574031804600c200dc01b0ced00ee011803a80230044032400f801e0192006c00d00c900663b780188de31d6c00c46ef8eae0062376c77700311bae3b980188dd31dec00c46e78ed60062372c75300311b8e3a580188dc31d9c00c46d78ec6006235fc74f00311ad63af80188d671d1c00c46af8e8a006202dc05b0031016602c8018806f00dc00c4035806a0062018c031003119de387801880bb017400c403380660062021c6770085001633b800480ab1ad402a463d8dae18f2313c6d70c4d1a3e36b868e8c4b1bb4312465f8dda197a32ac6ed0ca91a2e379868a8ca31bcc32846618de21982325c6ef0c95052e377814a8d5b1be437246ab8df21aba338c6f90ce1192638286488cfb1c1435646758cfa19d2333c6bf0d65197635f86aa83d31b840f445bd8dd616f2325c6e70b79192637185bc8c831ba42de41e98cce07a20a5c65d0295015632580548c7b192402a40438c82010a31dc63b0085189e31e8042800b189c00246258c4a001243cc02b10f1214e0168852923b02444a94919876a24ca461c2211185224624d891c911b00dc44840b7805602da445c49711150816034820482c3007c0b042ef805e0bba178c02f05e10b5601082d48727126c446438b80d60e2a04cc01d01310c1e2798948805300a448c408d80660232106c037060d01ce0398392815b009405640af804a02ba038c071041908460388210842701c4109413b80de04ea01dc031007504f6037813c911300dc44440c180660302062c0330189030e01980c2831f00d40c7418b806a062a063c033018d083e038820e82f7009c0bd413980de04e20c6c0350319064601a819085cf00a41734177804e05da0bcc02702f105d60138174932f0d444cb428180520a024ffc5b90432058425449fd8222110c4fdc04f050927e619e842293ef0cf428e49f5867a145a4f9c33d092e15ec28b49f1867a0e0a4f7c3ad07c527b601c80d493d7143421449e982de12e24f3c12904b5279629b853900a1278e42e85e893c306c412c46438c8601524efc1cd03790a5614a84550be918fe02186b50c7d277622c839f07a9276e27a85ce8c43188400248f191e209624ecc1b704b1275e27f85ca8ba3)) (q (ReplayFast.packedGroup 6 0xc941ab82e6955f07bc0cf4aa782562222520c1fb0b13015c520432d893a0cb22c3c0570202014221fc58700c6162221dc43b009a10fa2dcc5b9155d28ae0178aa6865b0cb457f471385821c4a513c2b7144d0aee15d8a2a94170e045054a178b7e285a508c49b14212bf624f8afc949b07cc5264adb829e2b6a550c08b15412a7e24b8a9e968f015c007800d00221afa48ac915168b015c0068011001e1ca2469c05711a529060078a4096032c0449d4b43802605ac4d54b41844e171235bc6b715a92cfe1db85c4967b0fec2e74b3b8452171259cc15503152cde0c581550b892cd60a7817696670fe41e54b3183721462457c3ad115d2cbe27f83268953148c2eb41418912050425449138ade244a056c0150159251e4a385f8965b256c2f94b2b890a13123c1c17b02b5015e02b87829653149c30f4b27920e29ca3ccc5350bcd015e02b87988eff13ac46a405780ae1dfc592c3f51199015e02b877e96471a9c55e405787fa015a590c3f711991c4e16f8712963f163c28c4b1d84da176a31cc2010c7114ae29582030b2d2c6e00582d496330a840a98260962f0ecc2e2486f876a21ba58ac8ff121b1c24383869d117224341dd4b1384d21762588c15d112d2c3e19f84228b27164c1554b0d81de097a34bc69707152c2e34a838a9547148c5514b0989f2173a583c47507c92c1616082e690eb03bc214408f873e28a4565406f93a6062a036c08f10e9015e037806d00ae031a581c84f04d6188a580c2cf096d2436167890d0bad031e06980d50106031a163c0a90795083610682c70586145a57fc53d05ba145c1bf82cc938709cc4e14afd8372147257ac233045e043457a4afb844208bc57cc26f04e2014257bc223092a08cc11784b9097604341ae8af583b20142579c2970b02182a578c1b704b207f428c4aef80760c8252bc6670e19196e1d283ef079118f61af811100a10da61108aa882331aac201863f0bea0da408c807901f2079c31e8647109e196c3128a5701b608743564aed84ea17a2575c5eb0bce09dc4684ae990ba09ec2f544ad830e134200fc021003e12b2557c71f0432189250ac3a7155e249244cc77f001e004400686d687130e2456a4639840618e2157c2af1429001e0038898954b001c5524a9b800e2a6a45dc00711752aae0038aaa93c7001c4f1490b800e242a4d8c007136129660038a589483001c5204a0f800e283a2a9c0070aa5016e003805a8ebf001c3af4a0d800e283202cc00700b100ce003803280bb001c02e4035800e00d2501c007140500de00380368e53001c3944a17800e285a4d6c0071359279600389e49357001c4d54923800e248a468c00711a12196003886490cf001c4334051800e0142430c00710c12176003885c90c7001c4314ae78222041412e4ae588b217c2571c3f901992b861a8834095bf07441074add820603c256dc1c903752b6608280f295af125c2bc84d688bf117c373467789fe1aca18fc073063d117e00385350a86016c107867710ba09ec29d845f014a1b5a22fc007006a00c43a384ff033d0a4622f82910bf12b56227847a95a7125c2be802295a30e7c22383d4959f047400c4acd873e11641eb4acb88b217d2564c39f088e0f5a563c423158b0e0428b4ac38afe119c3054ac183de083a3b3c60b0b42181a38fc21b073a1ab2003c71f000e1d9a55fc39907792af638489009577061c26a4ab983fa0a8255bc1b7052e098255ac4e90b9d2ac616886248093139c024499f8316135a4c9c52d0bad1cb61d383ce8e3702d41eb4047869624ea022c3f307c9009609a847c804706dc28c400b9172175c34d86ad094a0eea004c12f02520972003c00b0012001c373871f04421cb40118025008e01143098282804b008c467802480471c6c27f80228ea7134c2b9818a804f121c244861c8047011c01180270e8306740d081ed041d012600c811d0d7d00960058009000e009402486e90e8217342f2872d0dc1047e06a80d1023e04e23a0c00b0012001c1fe86d68e4f14d428b47238af2181238bc4e709a1012601285c3008a01242ea844307ee267a012c0070012002c01286e1008e011411082830e59032e32486f4804b1d4c3a087270b86264c391844f0e2e009401188ff0e121c3435386bd148a02c4065813308f92abe1bc84288ea718342f58045001600240038aaf048a181c3a98ab10dae009401183fd01992abe022800b0012001c55786d69567049c14d4aaf8c1a17340128023000e2abc1fa875301962ac60918138955f263430381fd053604ac09080ca955b14bc13585de955714fc29e8050955302a41184aa785d60bb44284aa584f209ec02848998bd2179c13c827b1131242e2f485e7097204444854a3981ce10a24efc93b1009261614487f28d93096c0e5826086d7232412f81f513bd0a960b884b880d701ac25341e1892e28e208ec523090a15740f285f3023a130c36586cd11721b742ec82a50b2d047629189850aba07942f8836b005e17cc0f0811d090a148c03486290d0e1b24551c4a70c5e1bf42eb46c986d60abc22782ee83cb148c48341e18aba148c0f281e111ba1b242cb4aa1824a030254fc499153b126c3714a098b82282254dc00f002200ca54cc56709a118fe1cc84068a6318fc2984a978dea19f42014a958cea1c02549c6310b792a461cb87b88b33) (q (ReplayFast.packedGroup 6 0x2bf4607842701da003c0fe8297142220d427c8839103e20dc414811d106529c600b8013187e16fc25782e7050201345388422987f30fc27b84f30f8d311e2fa85f3184615746124c45954a1ed2621c1fd03ea146261fc55106260c2c00b82cf05ce0a04620804d187e004c00780f103fa109c28b8c4308520eb423b4c43802603c4213800f03de07f42ff84290b6228441ca85e70fb2058c41b89990e8a207c3db821700d530fe61f8c41825e049c2134c3f8026003c46980f103ea10a42e1815a987b04040784c3b862a0f2a2a8c5511873018c030829a986f1ffc1cb880e986b1f941cb87e298670c5418583e2985f119c21345518aa213e46178379185930be61783a708460cf441a4c2f8aa213e42a884ef185d30c62fa87090d3a0eec4004c2f850230b2255c4ab104530b657e8834983f01c430a85b08b3326643a288331072307c2cc4c2b9086113c4094c29984a0474613c44f10113096227880a984720f4227880e984308440ed49999332207a60fc70918231b0c60849df93be205260ec2270db515462a88c169837113c4064c19889e204260bc063182b01841504bcd8936171246bc6190bcd15462338bcd11ae13cc2338bcd11ae089c0098c15142a0e9c12a824901ce108c2e2832f06f6054430184ff0aa130562338bcd11ae0a0457e8c1389fe1f0a5e6cc0f065e2f32607c427049217b246bcc0f096a1254233822700c6186c46b84f7031e056c12a8c15084d303e2338c0f0492109c50a8280981f119c30d88d70a02305c6078c12982f119c1d38423182b0dec3014c1385022bf43ec4c11894e207a607c163044e08ba606c27700a12b3e56786b49817014419b8a0c9813088428c853713ca2e0657c8b80961f0ecc5874bf1801e2fc2603c2790a9617a2602c3a7142a265c2144c038b6216ac0f581c709e201c2600c93b07760e644034b6982c62da25ffc5c50446089401b4bfd8b8208ca11bc16d046d2f3e2478bce952b2a541204b7f87da2dfa5fdc303006d2fe600886e297ef29042694bf583de16c25f9c32908052fc600680110dc916ce2d985ab03a601c25f7c65f0c752fb619f8a88860b0c0c182800d006d2fae008800d001e1bb25f4c61b0c0d2f9e0cf819d039e083a5f2c49b093200ca153c2a711b51546031806100a203cc19e8be3042215440ed4be38b5216940ed465b933a196c086835d00a12f7e5ef842497c30e9c4928bdf8846039c19b805097bb16fc28f86f114992f6e1f7896c93c309d44f04bd987ee13e44c54bd782ca12ea5eac163045d2f4e2f585e70a93152455241b5836a003a5e8c25f024e03ca5e7c4dd12292f362f68bcb84ee2f2613a8050978b12a440740f587f20f2417083cb0b0e2f1416b86e1014e035c3e680f501e21ddc4d880610846265c24f885d035e17b428c82630ab61f7430687e110b21c1c5e3c67113692f16049863c971f09545c74bc38ad615b40064bbf977e2f0624e849f0d652efe28b851d03ee2ef62b58a5c8c7b0274599405780ae18f257dc05715f52bbe02b8aee95d7015c5754af780ae2bda003c057000d2a9602b8aa49177015c45d4aab80ae2aaa4f1c05713c5242e02b890a9363015c4d84a5980ae2962441c0571105283e02b8a0e8aa7015c2a94a0d80ae2832007c057001d003602b800c8023015c00849ad80ae26b24f2c05713c9265602b89949247015c49148d180ae2342432c05710c9223602b888c8077015c01d488980ae2222028c05700a1218602b886090bb015c42e486380ae218a56cc25f04b2049c56c485387360e744294bbb80ae16240068011001e00dc26a4bb98a6a146a5dbc057086210b40284bb58b860ea41d5823302c600ca084c0a90212042c55485c307952eae0548baa9767015c55285e91763075c11a41c180ae00440e0499b80ae119c234899a975f16fc1ae835f079d2bd602b8171054a12ec1ae8af4975b0ec40604af980ae2be25d5caa904662ea60ea8ba782220a0a5d2c1d903ae08da5d1c05709ce0c8418e83fd00752e8602b885d0a312e7e1f183eb07e603025cec05704ee09d4124805110ca0cdc2134a5d80ae004452e4b9b820a2d525ccc08301812e5e14b825903ee182a4f3c12f13cd2e562e084d30e9e2e4e0fd818a928f15744a388dc9513147428b81f70375080e1018a889723145c28d849f171f07d40dd4b8d80ae10cc21a8aa513c52ba602b8ae90bcd2e2e087823091fb015c17288fd096e12ec39e835f03ae0142535c5c10b7e04b45354b8986ee0b0c1a048a389d6228a5c3c229044e1b825c2c5850c152d560928b54970713742684b8181ce097a5bfc2f907c52df60bf816096f715d43014b79817e01625bbc12b01291a5e22783970e121c1c386869d0d4e22e435e893b126a0f542eb85db15aa0b4c07f82ed0a5e1a5a5bac51308552dce149821704752dc605c805896df175c482c90511fd2db608e87da96d711a43c34b69830a06725b3cb13120a1dca5b2c2170f992d8e1a9834296c3111c23d4b5f890a148c1cb80cb8196175a5aec12b05352d6e2158423020a03c25acc04b08852d5e3f685230fcd2d5604580f0954f015c3038aa70c052a6e02b800d15352d4e5a8842b084604141ac844296a30dc41a78072969f0a042158423020a0d6c2214b4d821a0a125a5c1fd0b152d2602b800f002200343744aff8646) (ReplayFast.packedGroup 6 0x76c0d686e684ff0a5c108829906b6031c432827504fe076a063c4430f36042c0634c2f88c631ea151c4110a2e0e042c740d3876630ba048c2a3012212bc18a831909ee310c14d8b5d0242034c3cd4c858b8a1d8c1128058985f005419f8c2e9907088c1128a029903016c4cd4c778d3a31da62ac10f022208d24fbc1fd0c050a8e04884b5095e0a8a33bc15b00b50a8e53e883484570e040084091845601241518411012204bc14d42a385460a722fec823105a121433b45a9835e003c24f89f6854701241158c5505ae0f1c18c8315054616a464084ff190617f42e64c83976e10c41d38a471906016438887b4990704e414d80d51886024402d80c50b82106404a4c81885e0e9c30d860303fa0a6c093842b0a1e1f7439c8c7f8ec6016263ec09500b12fd62428aa28b530124115831306320c541ad856910960b9c1e3842f176e13f42d4829b16ba0484066879a8b5313f42b481f503de310c2d8849f00b61c442d442a386160eb4151846317e90a8e115804918f604bc2088091054531ee1d68c3297eb0c541f1491d83fa2fd2115c22b053918061f48b55085508ae024822b085e0f0c167891d025e17fc30084670616234c1898c7b0b9a119c30085ff025e31f462dc011001e316a63ec1ef0b6219da63dc48309ae266248ec22b074e31e448e829a98f301840938c73932e10aa48ec049045610bc21883a700c6017c0fe8997085603c4301891d09ce138c30d4677904620fc551883a845701241ad828100522c1400a83b30cee31cc215829d0766005c00a85ff0bd22a9411546c78d8e18c463bc80112762042639c2cf106a13e4632c4e7182126a64d485da98ab00a41d98281002a30be33b842a982320dc6268a7f9332175c60886fa8cef041409380f08aa3163c53f851884ff09442e24049809219dc2578c4304fe1544639812f18de13cc16c86e694ff0944479489f95f208d233bc27f185e0e9c33b85ed04ea09dc1248a7f00a119de33b8c2f18aa09fc639889f18de154416b86b500ba1b943748c6509f2139c00c811d168d319602e81c08cef30bc62a827f18e6227c63780490aa218044258676913f31cc6178c55074e09fc024855100c60a5c6328315061618f41e58b99113e11da639c551009209fc4378b0f0cef19dc3734c2f84fe01242a88281188221d46178c6518e618041c0801100ba1b9c63ac4f909ce163a639c5170a3616fc12a842898cb07f4425805a985f108c21385bf04aa1472505c00d0dcd09fe024827f095e310c2a88c2f141613cc097800d00221b9a617c04904fe12bc6218551161e13cc39886e713f30ed44fc800c8e63049c02c83b5084909fe2a880490e62315413f829a97f30e9c617842484ff1544024873118aa0e9c03181fd0122212c19b805b062a0c2c1e58c3d0106249444f827f08ed1e0e4118841107e1e0c416427f814607bc0fa85ff0bce09fc0bc84ff0fb91cc61408c4101221cc462f842314160e04582804f17211cc61408731002210a417385bf009e2a22048c1fd14362e42024c04909e6154402484b5012231945fc4c7190de303e61d842297f32fe460782a098cb018c0fa81ef18b2265c43a842900b6092407382dd18c931be006837910eb0ed443a4bf9852e266c14b8c0f10de30ec5fc4c6d905215744194955844a2552635c8390bea1c1c45c85db106d31a62c68b448123024414e427f8146028413f8c6583b60142048c04909e6024233ac269048219d438088be91eb0ecc1da86e2812323d402484af181e119c4cb8551189e1714214809105360b6402d4c4f87660ed43734c0f80c2265c62048f58aa223d41d983b518b2016414d48f5884a108c093899700c60a6a024c049181e154460280ef1876094c62a8c4f0542016c16088f4989f0a5c5fccc6317f130ee4cb82bf00b930be61e8c3a981f01246028127187a0e9c61d45a98b5213f40bc827f03b501261408c41185e313c0248c0f0bce17fc1504049989e30bc2a8828718ca20d46348049088a312a4cfc4e9133d0126140886f08460ecc37486e500921ad2634c4f91069319e12985c498cb0a046208c6318b9313e61782810aa2316421480ef04a6016c16085c4985f1544627828118820a8c1408c630e6230ba631c46718c3108c62fc3b3076a0172617cc2f18b91cc6008800d0e620b9a62ec01118b700343714c4f8502154462c8423189e0a742ff85e6989f0a042a88c590846111414382cf18b6317441a84e7189d30f60428c3c98bb0c542ff85cd106901ae253806b0c5e30d437e8b1298b707bc0fe83130b6217fc14e4c5987660ed402d4c4b907217d438388b9106e1d142eb4a718e8a17623c1c11d10750a0e026804f050515462a8878318aa003c6258a710aa21e0c62a800f180a092407381ef03ea1f64170805118af059c0ed4a718aa21e0c62a8a71001d315609781271249314e30b85cc94e329c4625c49f188529c602f8783074e004c6028c3d18751e0e2a88a710f06125425a8c3f1896003c076812f084e265c0dc851909ba13bc2c74c4b844e07e4624c1b302b530fe14b8299001d1e0e53882270aa2005c14382cf05ce0a040278afd061630fc097800f11a606cc14b8c49185a13fc27c8c5111da312c3c14c51888a313e4cc8839103e17d438486c3094e31363a28836989716fc2f68249085131262738834987f)))) (q (q (ReplayFast.packedGroup 6 0x2b1619e8ac48cef146452086770b1d31ae212842908ce265a618c00d01ca2ef663580509423170c5098c58819b12bc2e24087810e2ef404885e70c32284402f8bbd019a16fc1d38281106a147456d83b500b2054c04883190bda0c2c043804918ce140456f819897df2fbc0b04a11819a0e9c173804f009a0a041da85bf177a024441a85170a3a324454440f5968a284439440cd977a024404385e70c322ef404880cd14d20a0418a8a8300c2265c19b85ed154a11a421280f514cd03365de8091062a0c6406685ed05c22a943ee4be9810600ca066c09105ce0a0402684290dae2d5409c80cd0f5d2ef60438049059e20d45de85bf074e0ed401482e70502013402785170a3a323c5448c9100c230c42c7846917d130c61d683a7072a15e442087ef18320a4c6184c9181e206d41c08426991f145c0fb851c98fb31f42ae87730fd931f63b987e8959f00345a48b47001e2b3c5f84bbd977a13ac04382cf0bf931e62c08a1a98e7017c2c74c6b8b0206ac28c4c6581d601625dec835010e14045de8c6498cf319c4e44bbd8a02125c3da8bbd0e721b9a633c49713e61c8c23485fb15ae14640f98b4498cb125c4f9802905ce0a04027851d14d206d45444c4582da08ba5dec223179926d61bd89968377072c11a4087906a021c04889b509fa06ea4dac5bf074e1e64140875a837720d41858315010e024433d87990bda16840dd82e1188906ee04882e7050201340278423085229a40dd4087906a021c2df85c3074e0b9c140804f09fa1474544814f0f6a0a0c117496d87ce020c5014767893e06d428c41bb8a2e146c3bb808b093e06ec1f3806308ed021e04388350ece00a41e38bb709fa0c4c4da8bbd12da307c02c80eb085604b43da82250129307e24f81af0a392ef630a85b1038e073c0e885190b8208d43da49b58c2a26d42b68bc30ad6003c35949b58b62071c104851b067a31e23b3c4fd0ecd055e534833700be23bc492812d012a055c60f48ef81c203ac0ab80508ecf20d4477876714d225b62878c850f691d9e477883506260c54043896d05c21d9c1e5496d80be0b9c0278c1e91df20d4477856d17862ef2477c83509c6021c1858315009223bc17083cb0dae0cf44b6849f0a2a26d463c818d00a208240ff48ef907e0b9c140804d084610a428b844501ae25f45aa8483093e0f9c632884116ca23fc38487070c9623bc61a47678ece1ed24b6c519036a25b40d58c7892db01440dd80a100b51d9e05580a300a2291c35946d7884625b42144087906a021c185831313e215a40148bb709fa1b5c2348411143631e236bc0490ecd055e5238058810f0c5427e8049106a15a430286d70b821d6c28c828102ae0f2c04386b28daf012441a876708d213f418a85c5093e1f7463283cb058e028c36b4c6585ce0a040278283085205dc628cc3d046926d602682e70796029c3cd40c7901a031c46d496d825230f2477c67104d226d2063c28b0fd502462178028809301241ad809111de0ecc15f82c10456247406384b512da3144150828703de098c1248275085611146354c5180a2043c2a887d8818f0244477822b0766247416082bf018e01241ad82cf09f213fc27383b312da31446088275054207bc0bc85c498a30a1c432805101ce3144215496d8766319c4b648ef818e31cc632804906b6031c27c8091050e0c2c17383a7085e2edc18984ff09ce06c463e8c8b0b82127c477841108322f6c12f82630f921f2c4ad8c4691df146c0fe8c75070223bc02e4c7d852e0a644f88c79801a2972632c0c718ca31ce25784b514f93196024835b018e13e416782e7085e319253fcc4d14fe1f220bcc22102f107be0fa81ef03b5031e04880c7106a08ae16082bf07661474621884b04aa10ac097822a98cf0a5c233801092db319c2154967906a16a60d8851c84ff0e0c00840c7818e0b9402480c70b5209fc27e83c7062a0244167830b09d610bc5db8431074e3044645849f0b82259c4b682a1025603b463e496d9822017c0fe8a1b00b604e420c809513da03124b3cbb7192207f450d841112d909fe06382e504fd24760978c7884ff012404880c70b520c54217827f074e0a1c1858501123a259c24b8ad305421714114822700b1259e41c8c1b189524761438967192211145698c4a84ff0124063842f0122323c25a84af0b522edc1d38615123a0a8403080ed025e09fc639491d86262472647c04906b60c4c2d480c7176e10bc1e383a70122185448e8c8f054204ac076812f18f2324c2e2827f02f3089c0bc4c938b82127c63e427f8362171428c85a304fd3246150812b025e0fa2647cbb704422be42a881c902ce097c505c0ef0dcd16a602480c7012210c414c8139052e2edc1e3831506b60c2c18c83130b52282c3ec80d513e22262505c1d5044208c22d4c299052e15443ec85a9141627c6233857f13e127be2b48518913f118c4f745518442227a063c049012200a425784dd09de031c2a84c8d835a1b8a645cc430362146428e833d0b1d15460148551076a105441a8c4315fa145c02e858e8aa320d462182a30aa20cf428e82550855154662185509913219413a861914b1321e30c8006985f219413a8a58818f012401484ef09ee0c6425a84af062a024461780c698f700340e0427f84a209140ed40c7852e084414c835b04fe0ed4063886504ea) (ReplayFast.packedGroup 6 0x103c13080cd03622edc0144019803200541d982bf0582168c03584228b4717b42148a690b8a093456e406b8cee006415f82c1036a168c1d98017002a0b3c4cf896d18d611a423186d70eee2b74025867505ae13fc27381771332313440f87b5046a085403587c88ceb0ecc63580d7019a20dc10a87eb194619d24f9c46108ca00424e5c3810b19267e00c82bf07660b040da897f92e21f624b6c019057e19dc22282c1036a0b64370c839051a312a35fc2c1057a005c4cf8839195e1c1c45c883705b231342eb467789f2168a316cadd18a116c62f682db179105e60bc8be28b47006415f82c1036a20d2210caf904b105e60bc8258832706a40c981da849f0dcc1c085b0836b0ecc5348ac7191e004200cc0191395056630889a282af05642e2401982ae108404380490dc200644378423084a2f7c658888101da093c0ea81b5194e182a0dac4f9067a021c2d1849f185a06d22d1c4f9067a016c63a8519095e27ca00cc6e102ae10840438049197a006413b82750bce014430685c706a221d453840198092021c65e85a30dc2098c0ab82cf12da319c33b86bf00321ba427986b5090a148c31684a692db01240438cbd084225b44bf8875195a27ce24b8ace92ff01240438cbd02ae10841bc897f09ce2c7c2e2496d8092021c65e8157084212bc26d8ac7163e23ca370c087126601244e285ed12da21bc370496d8092021c4e2893312da19dc370498984ae14724b6c5a30092021c4e28157084225b44f9887508522b3c24b89890a3927ce20f825b09ce08a4567496d89e6055a2d1c4f902af20d44f98421010e01242d18cbd02ae25b465d8cad06a232f45df8c2892db012404388350b4632f465c88350092021c2d18cbd083e32a412d415789fa25b40248087106a168c65e8a1308420c4c0ab4cbd95fa107c4c1415782ae32ee4bf8cb990ea1b9a4bfc5c1083e25fa0abccad06a20a045e58bbf195a107c6548261036206dc2898051021a1b9c0ab8c6e92db20d40438049138a13f44b649c5844e27124b6ca1306160c542d188350842021c024896d177f19dc373496d977e107c140825b079608a44b6875e985332b420f8983158e2c7c13081b1036e014408686e7185231ba58fc2290496016c58f4cb7991a107c5c3825a942713bc5094bbf90ea29a45df4cad88523206127851c942712d425785a3106a27cc210808700922b1c5098c8d083e32b44c1c227130530a60968094942711a433b8c81044e284a33bc469045203bc55b8c6e8b4720d44f98421010e24cc0248423084a2f7c658833d036230a42d184fd0cee2e1c12c4677836203b4437888103aa32dc33b849f159d32de0768af30381168e6148835010e10845ef81b1084a03b4211833d13e601242808cb704b223c40bc85a303b532de437888103aa1b9c24f8a138aa6284c0074c29810e20d42108bdf036221bc0248c2904b232d611386e6985320d4043842108460cf421280ed17be06c42578519148212d4437888118521b9a657cc6d0be127ce0438049106a27cc5698caf044e06e40078cb381da0982658c421010e2f7c13a85ec995f20d40438497084232b659d86e698cf01241858c66995308a43734ca586fa0e0426b4c9f89362d02624c227185b126c6248189001d30a60d6815a9837089c4da4421810e24cc1d383b508420a044e58afd0dc1108627984208327064c0ff49cb92661f62210c421074e0a041da8ca5010d26d602d805d00b231a20c1c5c30b7e060a210c4af010e01241da86e7185a170c2108553106910862e189b50842260e0dc82609267021c02482211266260c1ad83c7176e2be44e5855093070c5449983a70796028c05580870092260a538ca030ebd260e11082e115f2014460d82589267021c024893306b600a457c88c901de30a2499c3151265060e0078183189124ce0438049126621d447682cf193e0c2c65484f909ce29c4567889f130529c657e8cad04c62664626881f094e18bc37e8a71106d32b611082591957053c11749838dd61afc35a80190dd21bb42428523130624ea654c087009224cc43a8ca5985a1b9a64fc4f3010e01244998221106a2bf462788f2989331240074c9195fa0174646c517191e163a614c4b504420b8c57c855104b223242c38c1b83623232499c22106a20a0457c84b504b223242a880ef0b0e06c40d68c3a810f021c4998bf589fe1ed2499cbf51942024404385ed04f62a941a88c9f04f229f427f89330b8a1b5c6528bfc9267139c27f87cb0b7e0e541d68c911332306c49987090c96085c3f54bf597ea021a3b5c0630ed5166641c8837106630a42cc4acf80b6017402c8ace9923139c27c8c8f12ba145c544851d076a31d40308c90932f0e9c36b8c05132e018461e495d991e2b1c4ae4a7d810e29f45fac4e717e929f6043860d1106179c2f4802910ca07542578a7c994f143c2e24bf5810e13fc3e4808709fe328427c82cf0f821f145fa87be994b05443874c218822182c4da85810a263082651c2890fd5263e1cb898e994313cc0434c9f8b8610a4534897c990f321c3ee4c9d9172327248fc7ef123e22fa64ec5db04d21f325aacb550849326e04580328d8b0eb43624c9985161fa260ccc191081031e45880c71071292e525880498fb31f42f84ac7867a2b1a64bc76300b5021e0438c9589ee1f1a0dac1b50ced)) (q (ReplayFast.packedGroup 6 0xd82066c2cf12960332363c1c916691686051872c835b1b1c36b416f835a12cc2d08835092214ec25e816f0f8d1b5e0b9886514c51b1e0ea853b092205ac5528337151106b60d688408cef10ac0828aaa835b20b42d0883b0aba06b43f7883f0966216438388b90f8e1f740b88835092212f42908b128ceb0fe4331c3a7108d0c361f5830d07c919161da85c48b4320d42998491035a12cc3ee84bd02e605ac544833f0dce0ed44b744b3896203320d6c1ad096620d429e8aab0fba039c1108af918aa097c28688750852170c1d9825f03721b9a278c28d1081106e5db8924862b31bc437427788ce2dea0d6c019062a20d424884bd096a1914278841b035a2194531827700a20cdc43a8c90835b12440ea8c8b035a298a278c49109e2168437785188c8b30bc2f3416f82de219446b460184522c3225ac8ed02e6219218ac01909de20d424884b50629106e1d9837e862b0c545628c8d066e107c19f86e70452180420d8af904b51806621812f18f512d6248822715fa06e42578337067a14640b480510b1e039c6218982862b313c1bf83150dcd106e5628c8d067e106c2088337185232da18ac22901de0f0c437842b1916310c19b833d00a20c54006437f867e0b3428b837f191912be57e81b902b60cf428c81fb0b1d12ae48385f283270884077819310dd10fe17a82cc88432fa41e6440f8766109421180e7066601421e1c0ef10de1b2412d842b176e04441a9844282eb215402e40498dde01240ba43158256043c04a40238ada008a189c9fd04b90c2e19e856b0a2d09fe3648bb684230ce40084207809e2d620dfc493092a1b8a0c9c42b06a62be40bcc8c904be07d40de406b8c4a198a024c1d504b9006606684e7019a01ac0248019139220d2043c3b3002203b42154019819a00642718c86803301ac0bc8019010e0ecc16b8b4e803300640358049037e0e9c5db8207057e106436486750b82064a103c1bf074e03340358019176e10ac07789670582125c54e41bf82f210820c9c1b1078505e626e80cd80d6012425781790c8a12bc0bc806b081e00641ad80cd05ce0ecc61984ff09f20a04215843510ca005c00a8b05059e064c078806100be32341084193881e00641ad80cd05ce0ecc257828110ca2c142d4897e82f3103c066828100320d6c17383b300d612bc2158865086a005c00a8319160a05e44b380f100be064c280883510be071c0e481910331064e17387770c1e001c3ec4179881e0334140801906b60b9c1d9806b095e10ac21a8015160a05e407880610326323441a4193881e0334140801906b60b9c1d9806b095e10ac00a843502f203c402f830b062a18044328b050326217c0e5867683270b9c00b82cf133206fc36387dd000e2a945f1815d095505e620780cd050200641ad82e7076601ac257842b10ca0c4c582830b009209d42d480ed02f2140421f83830022081c0c94179881e0334140801906b60b9c1d9806b095e10ac076886504ea0c4c185804909fa17a42d0827f02f112be20780cd084300641ad82e7076601ac5a740cd819a0b6465041c1923e2102066c4f3038213bc25a84af00320124210886504ea13dc0668c210b5103360248019084221942cc806b0cea106406645998b86105c36440cd83820b64277806b009210ac07780cd044e182c02e805b0b1510860e0840f00d600641ad8049106a110c073811115ce096c30585c316e9070627984ef00323224035801906b60124210805101ce0444573825b0b86089c114842b18760cfc19e81b700b20702210c019081e0d6c5ac440f8b3221fc207806b00320d6c185859900922edc1e3842106260b5c27f86d70fb203b40778af313e2297236bcb870d911666035801912da24cc2178431074e0b3c2cc8087002a0afc160842b01e201846468c108b33103c035801912da0c2c5ed8933085e01241678599176e1b5c0d8885e92db13cc207493389f2103a210c5510442072421047778ad2212a36bc42f176e06b42e0849f0d9203bc56741ad8b5206c420c833d035a1b2458f825c84ff06a413f46bf806e00cc1f4440f85ae00640248087081e20d233ac42b035a1b241148c3a881f2edc0d883c30b82127c50586c887872edc28e8419035a32a4364406b80d60064208835b0cea1afc2318461078613cc27f84e7160a32343e143c38d7e118c00c8413081e01241e18bb705ae021c36481ad045229c235fc06b00321afc36b88650c1a001c2f48275039629f442f87d88daf1afc234846700d619d400c841106b60b3c36b8777160a0b9c27f84e70022323c53f46d78d7e00645db804908261b5c43fc2d714f91b5e364822105ae2e1a35fc67500d60064209835b00920b3c35f8865085e1b5c3b5801705821ddc27f84e7054621fc108c1bf04221ed455281db02ba266440f87fd131e203243fc8c30fb11afe33a806b003211141ad87770ed621fc1738b0509ce1dbc15186be90ff00645db82d70daf006420980490dad1dde279806a8daf021c0d686c904521d7a33ac4f900d5168e13a887e80d720d403582c100321044167884b158a323c2ad89f30022168c33a46778eb617a233ac469088a21042f88c770e11168e16b806b80320124043806b06b6103c2d182e7019a08a465a45a388262edc0d686c904521b8a0d6c227035a0982035c0190092021c4998b870826) (q (ReplayFast.packedGroup 6 0xf24080801910ba265a05fc06b09fe1ed40c6806b017e18342a48b8d04251b6e2198865154a075c2f440bf80d613cc05f45fd94b207bc55240bf80d613fc05f87b4861b2a4c1dd40bf80d613fc3e0806b031a152405f88330bfa0eb418683f103320f8c1618377068601342198b548daf1c243618896817f01ac0c68549017e1f142fec7b706371f2c3df831b0aba21642428a308a93184c603886517a512062a485ea831b01ac27f818d0f810c7e06b8bc6831b06345fa806a83ff018463941cf86be15620c6c06b031a0e9c0ff84b3039e0c7c0c68bb703fe12cc0358173147e13d43e14473892a11ca0ffc06b09fe07fa18fc3c90e5a171c30341ff831a01ac2fe81cf03fe1f0a109c6070c0630e45a541ff874e1d8c0ff801905c20b5c2ac81d903ae255435941ff874e1d8c1fb867507920f3401d842d014607fc06986f90c160ba42ad87c90f7e23844af8b5683ff00dc02e831e839f06342fe806b07ee314a0c6c06b09e6120403584ff075a01ac1f8830d07c627040cc82f905ea17140c6849f19521d2a0c6cbe90e1d02fe1d6806b07e20f8c17a82f913820c3461987630b8a066405f818d17d2143c28a829d03fe084c0e781d10469120603584ff0f9201ac27f84808a03003464444818f6e1efc2fe87b90f8a148c58986fb0f7612141cb8480867314042f78be10ffe047439b879518460ce22fec4f900d5142632e85bc8a03309c53043398d2e1dca18dca910f7507be2a68c2e8333108c5cd842a80d7325441a81ef153a14040b7858100d60ce42df85c307660ed437384150fba058c610885d045e006448f8adf066e1b5c28e831b02a6066220ac865082a150c60f433980d607bc0b785810afe31ec4168823090a1fbc3ee8b8d0ec60acc21788650bc220045cf8019067e10fc42f8217051210ac36c81a301ae19cc12142b3961e319421241ef906a2a74280806b03de16fc2e183b3076a083437387dd16ba058c610885c83df05bc0f78423066e01ac212885b161e2a7428089b105660ce442e85e301ca1b9c3ee81010446058c11a433991de30c463d42b38fde05bc0358289042e035c5878bf9100220b44118485093e142430587310bda098c56e86d90ce609020f7c06b153a1f740b785010db607ba0a1c4810df5020610b826916260a2454a406b90462a7441d883f0a46175c2fe86fb0dea19bc41f8823105a20ec36188c70fde121413483390ee21cec10b8289048208fc3258143034a0acc040806a8db3290c40843398402158436c40f180c2005419c80f1085532b60ea810300a1248e19b8922973f32142878b9e817f0c3465680bf153532b621f803306192d7648f83370a2d1bc63ea84850fad08362df8865082a1bc20f7cb8d02de21942f085e502da006452381ef00c2083437c8059044a08ba0f7c16d0c1607bc14d46db971a30cc21f830d137e1d8c5ae8033044a022c36d84250856142443285e502da07ba5fcc3a7085e10945fc8b0f0846038419b885d11dd32a614183428b17018402f858a973f10ac60f8c6493eb15fc4fa4b0d85ea2e7a33bcb0f040e0cfc5878677161930c63b38c3100b530de2188bb7155628fc0e4851896af175c2ed826916ad28b661b8a2c90db0cdc4364ca7853201644b6c3b512d90c2e248830a95db0d4c215472d924a1cb40938c3c8a9721942a58aec97db0cf45f64ca38aee1812650c9e50615322600780110d6909fe209827e898f131c11c86488c130184031857505361822643c2970aa6016a5fccbf9074e109461e83ce836b127419f81b4930316fc07789810c01320e23186028df30ecc37c4c7788d21cc263ac0bb00652e3e2ff8b8f08552cce0538b3283bf1b3c36f85611656077c2cb416f82de1f72637c85d086a218c2f54add875a1094186808b15b931ae0d8860098cf10cc5e585e898af07cc0a9819098a321e446e4c4f85d621e2625c0ef00b930be21985e696670e9c5994c2d866e2f2a614c85d0bd905be54e816f106a18645c649eb81ce27ac4f94c2184f608ba606cc0d0bd93046110827311da303611880a510b92e365c68ae897db1bc44b34ba5974a2eda5f1c05717bd056e0dc815a82df05bc54e87829383270464147ff8ffe04744014be1901e04744094bc987f20b1a5dfc53714fd05460bb8151029e29c25c3c9e516092e060db8600932b089c12f493983ea096a491c4231272109a468c42f12461e642f388d1132a040c602872c96ef27942b68a1a9283250459d4b7590ca10442098b3496b321d43754b3584ea06c42d485c104bd1f363b987cc8303060459546958a721a5258fc3a707912c1624f830b160a003a586c017093a2fb2582c56d0ecd2bce24e833f0de12b1e45f87e8953b13f43e34a7f866e2bf253ec337021e01421e1c22907862ddc0064a7193e60cdc28e4a1397160142505c0e7085527ce1108b8100a11a56137820b036205b40ed447f950a11ec31183650d2a11fa4cfc3ad01de08a41e188bd04c2263e23281b70019154e24f82270aa525b611483c288ff213c1c5813508fd259e5db8be0929706bc62b443f893a0cfc21f43618a6e0cdc1c882e1085a0d82499c3650985235e46b89e11819247e55285ec920f2be411088d784b6096407388548df3127437c487f88a611544278b1d0c4521560d88050908f00bc01684c68eef21945ef46d7866e) (ReplayFast.packedGroup 6 0x2d1c0ee85010f221d944178ac70df61bfc34e86a70d7a24d45228a850a8a11ec03b83870ca108762a4874b0c22269c3e040c78426121406384730fcd031e10984850286031c10e831106360ce42798a3f041e1f0a19cc8210c9e1efa18dc143088a1cdc19c84850636185c24684f30ba21ec2188c1430f6a273c3ce421d82861114233846906220874280c60d171a17f44cc421d828611a42338485088a087440487bb17aa276a10ec21d178e1bcc246c48d091612142db82690bb61bec37f869d0d4e1af449d83bf126a2a3c522847b00ee011c517421d890a1fe4412878f0e5608740ee85008623120c38e87850fa21f3c37887d90f0e077410e87df0c1a2e6a10ec48d0b6e09a42ed86fb0dfe1a7435386bd126a29141ea854500ee28aa063c143088a08741888549018e1cda19ccb551025031e242831b09da120c19c82a509da031c3e443398a4214cc41b8b6710710c6e4128a61104d0c4644183110de1087630889a7043a184427685ca843b12143df42138286111410987fb10161fa41cb821d135220c210ec7fb0fd2050c222880b0fae0874417860d171a20a2109c213055f1edc46683fd0f3d084e5e38b9f055e050c10987d1102a203c3dd820f139e290a109c79502862f1c157833904260c6c2798a3f0f850c6e3ca8143178e2e7c15784450636174a3cac143178e2e7c15783390f2a083e0a1876b09e605c43f5819103362b7c107822f03a61704152479582862f1c5cf82af088a174c327c9cf12be1eca2e9c83d11fe28b43834339872e11143f08b6514521f32109cb9f055e050c30b8213139e0ff43e585d309e60ce43e442af97a618344eb88fb0f35087e34d88b90d5a24f43ca421d872e22fc37d86ff0d3a1a9c32586bd077e24ec49a8a8f055e087c10e8a850c3a193c04c4bd397a628c63e48a3111992f4e5fa8bd30f752fd65e988cd17ab0ff43d14bd3872e085c32486f5117d2e7e0a1844517a62f542a487e10fa21f341cb8b9e97ab084c47bc4f911ed084e10987b09107220c3f04bd38c2213e42e54bc78f421ee45d9c3fd11992e9e0728112973f1c245b2864a973714ec2c08c430c092e0e006801117052e563088ca2939f0ff401c84ff143211dc0968123139d2e0e00786ea96ff12442998c428623184c27683110b912dde27c83fd13152d56530881487430e84175893e96a72c3c37383b5056504660178118803b0e6400e4b4b8bde311a59ac22916952c7e2a18b3493ff127458f48d98732102a32dc0570cb511fe2bc8c83092e1c8c46c860308da2d140fa851f18860d544698b8909ad0466033847e803b007408c49eb93d601421e1c0ef07851176176845c803f007c4ff4b4b8b82306a0bcc22102f12d0e0278bb286d708841b54b33892230da304c60f0c1105d662f8174932f0f1c4cb4731825e1cc258fc5bf19252c4e00b8b949383170c4e04b0188622cca57bc04b16ed2b862c08c86887f0ecc21f40d381a62c3a56ec22317a9196e0ec865a8c7b0eac31e4a95874a2dfa549c48f1705283e24f8a0e952310bc58f4a118b7e284252ec2bf15c1015e0ec805682fb188c30f884f02fa1872527c0b5148926c61c3847a92fb14ec527454588a200920bec56102fa1312185c28f0aca17e2102c20505550636299830a828701ac4a4806b11ee01ac0a1897d136228fc0c685450f5a1e7c521c7a912bf1e843d1855d10b21c3435e87090d4e0e5c366855d089e295403383d50e2a0bb44af4a3f892214ec0d684b8831b063403589f191ee1eca4bec06b11ee1eaa4afc7a90f4e313c5954545828601ac49543118c2629642a285e710ca07540e884bf062216d20c6c14300d618342e54143831a0c1c0a147f386aa12da3f5c16b15ed06360c681430de72a043d840c78fd61bcc45f80c70a660a943dd47eb8922257a379c8bf0df6031c34e85331601155e6478adb0a3906360a1806b031a155c37987f30fca113c61a88ff121a12443f546f380d623dc0c682128cef185c2e5455791ee1e82109c7a304261eca239ca810f3d06360a1818d0de50a0e61c860a831b050c0c6806b07fa1e7414185bf0b860ed41d98b4315ea1aca141c06b08e62d4c14184910cee28fc2e28bff044a27c4018803500b62f9c52e428388e601ac5218a9305061704112897d009a012c08285571522108a549c4250856081c1a98443174e155c08782310b820894548cc3b096d290e030858b0c16049c48e84250856081c1a985570686124c25b4a3f892219dc642431d85d20e1418e4143828601ac2e78a3187fa1ec20a1c06b0b9e050c1fe87a6828701ac2e783fd0f521e7c0358949042e050c3d08b570df6121432583970f4526c603585cf07fa1e720a1c143031b18440c641438286185c0c647ff8ffe1fe20a1c143105e20c464c8ac70dea22c446d89b11015050e4d8814285071f8c1188233050632b24d8c06b129126a651887728287164403585cf07fa050a4afc9a9018f031c37a47e3810a04040574795842a16ec390c8770461050e3f187210f2a050a441c7d104261f7a3f1c7370fc5050e0a188428f2b1ec4530844f0f451cde401880504261fd2390c7210f121cdc3f2474b8fd220bc4188c2514c11cde3f987f10fce1cb634b89008287209c52588bf090a050a109c44f14c106362e5806b80d6063405f83a7110610bc2e383cb124a))))) (q (q (q (ReplayFast.packedGroup 6 0x3022188c5db0ba1006e2c8821306221b9402d80590035054603e807702fa08840a88473042608ac14886b3091a0b76006858900620b72359c473001e30fc25942dd8d6613fc5f3422b8c1a2e320a8c07d00ee05f40a885bf093a127c0e78617159e02fc07789d711f608ac2df8bfd15f6025c19b893508561a6422288b111fe1eca115c6c702ee075430041cf844209cc0e78c6b13c2016c11541cf90ca23b42a089ea82a301f403b817d05ba004c2ee861702a201dc11088fb135502fe05f87fa82a301dc0be807d05ba17740dc815d02c6059c0a889f30a42073c1aa888f0ab61dbc21380ed1572271413187c90bb21bec37a86c3116223944188897104d17760dc822104e6270c56e825f01ce21741178c8b02a10b7603b817d044206fc2ee82dd045d1ad6436805085bb2be4137833705ba2b3c1da80ef097e10ac5628c8c8bbb01dc11085dd02ee1b1c0eb81d5191609622eec077044205b416e8acf076a03bc25f8a71096a2b1423b8c8d13ce151e19b8af8897f15640e78884896b03bc1da822117be25b42158247066e284a1bfc09b0192025216ec33f07660a8c2ac81cf06ba2c3c5348a0508ed0a8e1d9833f12ba0dfc64782a3169d06fe1108273037e08ba115c059054106fe11081bf02ee075c64589e0837f09cc110816d0462219460888ed0fc615044f588c30766316439882a0832711a4653407d80fa01dc0be822b05ba064c0df8bfd01361eaa0c9c2dd092a16fc03b817d00fa08ac0df817300ee0884077819302f211a411680951502031216ec07702fa01f411582210b8a23d40b584f305b912be2ee883685bb12e425d835d15f508ae110849108e617f40c7822b092208840b5815a8457088447983b5092217f410986b280fb2a040be807d045613b403b81ef0fd61ad402782dd0b7e124c25782e3072205c4577877b032600da16ec547096e12fc25a82dc8d6b088457c8afb046205cc3f18178896b151c25a42dd86a20b741ad8b58897f0d4416e835b10ea1b9225ac397096e0d4416e835b10ea1ba44868900895f2bec2a382e3097d08ae03e807702fa07bc3d586170ded01f603b817d03de088424884af09da063403e8533004612e40b5817305c6241c57c805104560a844f38059076a027c1e144af82fa01dc11081ef095e12d233dc4910a7a0cdc6478c8d12ba0a8c196842b01de32422fec4f515e912d624888f304260e541da86eb0dd21b9448084f3121912be248822102d606e4257853f0a7a27ca0f7c2210bfa09cc0f7865d0cf6178425a822e8cf709cc47688bb0a9a153c07389f311860dac0d982a1025e0184164465d892214ec25a84bd003212e2318c80d092211cc32e829917d6119c4fa833d0afe180c29f86308cbb11cc56184b317d5194643281b10b52322c327c41904b918c6447851f18be2e3a2e9c6c9037917464218c2b1299152e3d681590c2209dc101889880fb13b403e417d82fa0bae540879c840711a414c860683df183452c81ef179505f60be854b0f0a1d4438e87d70fa21f3c3ea86f10fb61f841cb8a5b089e25e417586bb150a080a175c2eb05da1c743c286a70d9a314452a454b8a9601dc30685b718de1f62100c2010b2d16de63385e68a9705f403b87d70faa1f7c3ed811d0fc21f6423982910f0e140614c84b288e711cc11480ef156d12ce0768983091b017c2348ca709030cfc04344738b0206dc570849d06870cfc28f429188ce2b0c19e857f111e317c631842b040e073c12a851a840712141cb897905da1aec36e870907120c2c14886430406187a19cc207039d05f603b817d0637184c2a58aea86230cf42b58213111e017215cc22913ce1b245a6809482fb05f42c887850e3a1f5c3e887cf0faa1f7c39687e0843b17d42f882870ab6154a109c49d162d05f603b81590c2209dc5b5817c80cb0cf45058ca080372d240068b47170600440078beb0d6a006c032872c841f017c076842508560d4c4fe82070886097c08783c3033a0d0c00b81bc833b0cfc0dc805882fb18440ac8607120630fc14c8c5c82bf2f8440440bf8ffe201203bc0770fde02fc3ee8811108205bc60c87730e0e20041cb882d042e1f1c3d78039018e288441140c782e21fac0c840bf80ee1f744168811018e120c2428823106a02fc29d81ad147e12cc25e40bf905a121441184830fde200441f848d117e111437d80bf0d3a24ec16788450f8d031e03b87dd018e20fc0af85fd033a266c2fd8835092214ec0be8b5c833b01dc3ee80c7107e057c05f8a3f106906460d0819d03da06420bec41110ca178463c415f80ee1f7440080c7107e20440af8445072e1fbc10b85bd0c621f1c41a8877171a05f411282230dce2c3c43285e5046d05f65c682310bca05f20afc0770fba20043f780c7107e083c411883b105a1dc43cb873b02be20420bec2330462058c13d8aa516a6248a0afc397042e16f432083a1127e18c432e86bd0c5e1b3c1768a23148a2a1405a80b310f205f459585270ac2225c0af8a2a841f183c6038865090219ea063c07710021fbc45f86fb042e1b6203ec49114dd01de0a184450802084c2db80c70eca1fec397879110161fa43eb821d105601dc41887730e121c1c38686a70ce21af452a83d507122a1415c80b3004e207410787c0804f122401386250c3e1964132807c80ef1f5c222846708d2) (ReplayFast.packedGroup 6 0xc2e3eb87e10fbe2db43ea42a3809a012c2ac4033806e00cc1f5405380a613e44a4801a852712545a041919272097a066c3ad169e0f9421f8c74818316d42d581f100e102361138a6c80a70a8c3e582a30322033400d80530286119422283ad0f6a1f143e087b705261efc4ba82e907e20f9c0608b99011a004c38742c1864a0c8c1ab8072819b0a8c3e5801b07ea0a8c0298143088a2a043da85cf0f8a31f438486cd0d861f043e183ad0ec60eb43df88e3090a0332151c9bd00350a4647f8c9d0e0d033617483e7017600cc06686f883df06f412e415988562d8c212405380a6006c1d6819112820fc4029819100360eb40f78159088a119406083e705d220e465787090d9a31b44cc84c3105105661d683e502b22a84060842b084a01845b1423b86460b0457f41ef80a61f0c592801a83230c1c00d417d886a219445d89e882b30eb41f183e505862a84215405380360eb402982210ec623cc2e28213039e2b3c4cf80ef032222f4232800d157206dc3008af904de0cdc25f851a80a7014c00d81590baa05f40f7849d093e2b3c3e5823b130227f4437423b81de22f42228465045600341318b8083df014c0ac85d500360fc40f7823b183a2b3a0eac1d502f507be11481ee84ef075c0bd423b82fa014c0ac85d50546148419c8b0f0f9611145b741ef875a267c07788bd047611940f7800c847703bc45e83ad07ca21bc10789fd06722bc454d422b92b623fa102c1d9050907be0db8c430c0205fe0ec84be82b3006c0be87c9075a069c0ac81a70b822f04077817f117a097c4c7898082fb006c0be8617037f0fc427f85c882fb05f40d3cc6f0b6d05f600d83ad02fa170424e849f07e2280c077817f0c02260412d81b708ca0a820bfc5e517960cdc43a417d875a05662e283f1075a089c1148a03067e056442e85e1147105660da8b7512c9014e029861700360fc42e6405380a6124429d8bcb0ca217b20a8c64f0b51046605f881d105620bc291884d1269014e02984910a7a0cdc33d8c5f1919014e29e8a7e803701dc0be801b00a60464406815108e608ac14886b3091a2faa0a8c1590c2209dc1018bea8233006c03b805302fa07bc31840538036014c406407d82e208ba029c01b102a05f403b807d10260464146880b101212143fa87590f161c94110823d00a6175c5b786fb0dea1154229866b116217cc2b286470caa052c14685bb073a214c05bc0b70475052e34e864b0776086c10c8ab080a70474242852d0a5e054438487070d3a22e438f85db163a098c31d861f046208bc330809702ba014c1e0864b05a216e2029c6550cd60a342dd839b0c4a05fc11d814b034e014c05b4151851a17cc1b7829511fe159443f884f00aa1c0431186690c6604dc13682048233006c03b817d044212442fe87ba80fb152432e8119037e127403e41198cba152424f85dc80fb1bb41da81ce8037006c3fe8151003601dc03e81590c2209dc1018c5a80fb01f40be81510a92164400d80770442046441441678c22269a08cc999103e046441b85d70df61b0c34e8935012e258c1194119903e0e5c4cc8837107214b4297844f0e661e4c10f86970d4a1ae4185811907a9054600d87fd003601f403b817d02a2059c4148833189a088440f8837072e0c54131822f0462057404b88c70d3e0ef218ac81f106e12bc2ef80970df608cc3618b108623177c41b419787fa1eaa0b3c22104e618342f586db045d054600d807d02fa0c440a8807702fa08841398add02ce065c3e5416790ca059c117419780fa05440be807704e6006c40f8999044223b4290822f02ba053c4e182870d82065a0a8c01b00fa05f40a88311817e2664188890110710c461cb8707043e20da0a8c01b00fa01dc0be822104e6054411786c713860a1c3fe870f012e24d434c88b11072065e227831082a3006c03e8151094201dc0be8273044208bc118816d10ca05e420789cf0fc5054603b817d04e6006c03e822102a2065c117817703ae23b420b8970862331b42fc4197844205e412f804f0d8e2bea0a8c07704e60884117823102da05e45d987e2803701dc0be81510b22019c00d8b770a95019e110849f03721744604856b001e03b412f8bbf15f1006e0be81510a9201f403b82210c8a006c0c8876b02a201dc0be822100fa15243228067003616440cb8bc3032203bc150800d062a1b2412d837300ae01c427c85ae832f064422280ef0b7e088408a80b913ce29ac1318af9012e0d14188419181de16fc4c085470855019e32285bf02fa05442a4807d00ee088434a801b01de019c3b581b708560cdc4f9406780ee05f4110807d02a21524322801b01de13ec2e7849d0b7e16441b68bc30542003418a890712da096c0148057068a0e34222877b04c616bc375819703222ff41bf8097126a019c34c86a3149d065e0cb832086db01dc0be822100fa05442a48645003603bc34a85bf0b22018408a80b9096a1ba41178afb012e098c1a2833708561114188c7a100cf0c443798935005e0db434d86b90f66019c3d485650c861a4c1c58ad48c8b05f403b82210c8a1b62379c39710d11bae402880312b62402188c9350d321a7445886fb062112d607783b50442018405c86e9045a18044f384b48dd303bc1da809514020f0a05cc09b0172025236cc07702fa0544110854900fa006a2e8c56d036e)) (q (ReplayFast.packedGroup 6 0x163438b41b3801e06cc13082c989ce07ea0c1c17f075a0ed41d9875f00dd05fe00d8c9f003625c4043806f0592136c4bf817f0f0e03b415c8059067e29a419c85170032132437c417f95a615f40db851f083e0cfc0bf81828593021c00d82c90b8a08a401a82f705b21be40d4436d88ee2fec0b242c9810e01bc00d82c906da11dc0b281fb133e2fea1b6c2c9003625c403780ed057200d419f8a690672145c2ad801b05ee0db215cc12d025e0ae21b6c465088a1be416787db0fbe1cd437d86f50d3a22c42f889de859301bc22286e083e3174c13041a78afa06dc28f836f067e00da043c06f0036018c652837d0702133c2748b3700c601842e18c5f083a2c62039c1b10a721462037c01b00e60c6c03785bf0936125c54f80ef10de021c215820700c60cbc1c5408781de0dcc437406f803601cc270806f034e224460a81f1003601cc27081a71122089c18d806f050e07ec07682c9082a021c20b8af904de0db41c8807106ea13342d7437584c613442ad8374882f089c655825e810f004c0b18086882b089c27084cf0726134c2ad815304be098c1bac8390be61c1c45c85db0f910b260f887d884ef27f4164820f809a27ea0f8c1a7044e01cc18d801b09c201bc14380670ace06e4507837509a2146407381850a4214cc12f827704c60eb43f087df06ae113c3e841a7803601cc27082e703e215c40d384cf08560c0462541f180e60c6c037801b09c207ec09580ed03e20a1c4b8820f123a10ac10a822900b20b0c26786c50ab61f3c20a88390be620343ea8707072e002c41b441589c212dc2cf85ca83e30c6c00d84e103e2317c03241f1803607c40fd440f840e0e2e22181bd022218021bac33d0af6223a039c06f182e01ca1b9caed123101ce00d84e700e509de113801b12e2083c0078c4904ee2b4a039c0730ced083e4b8820e8627139c00d42e787660ed401a41f181da00cc02c83b503e107ee0b288d3111213420f8c01b12e2109421589fd06a60cfc2218035021e08a40bec191078501ce00d817d0036139c037801b00e6089c5e681f10422134446980ed03f508460fe858c83f7006c0378073044e2f340f8815304be09cc3ec41f1844e2e7420a81b90bda097c073885c80e705d4273807282eb0ed459d4073806a0ecc2e2817504a610d42158373058606a2037c06f063625b400d84e1153e01cc03080630ae224520f6cc2b03e2204a039c31b12da006c2708073044e2244048800f0ace03b4364825b04c2053c0f6804d02220b220f6c087050903d6061813d0261021e47b89aa80e70c6c4b6801b09c203d401a83b302ea01cc1618087085615cc07384d1088607b41af83590b5d00d601a803709a505d6211842501da0594161803681eb25b402980f50ace27945a2872901ce316435040738636081c00d84e109a6133c01a857314820ecc0de80ed12e20c4a037c01b00e601bc2e0849909360174077896d10de1b24432406f80e6018c030806f0036139c17d891506ea07ec108896d02ea005c1c98029174505d662f8b4f02e908460fd801b00e6018c03084e7122a15ec432859912fd07ee039801b00c60184273891506ea15ec2ad89af05f601bc43781fb00ba274c1c9826317460b9c1ae87d911da20e441b828d165907ee03180610766084421141f187aa229c47f40f592da014c5698011001e00dc07a407380e6185c512801a8353134c26781fb0b1903d65fb80f480e7006c039817d892e05f42198919153d05f600d886f153d01ce039801b02fa21940a885990b8a2cd4273818985ee2c4a0bec07300de006c437839b09ce05f42e183b3136a02442c681a91422096413a89c302f50246268818902a632cc5dd407380de006c27481f10b7e126424d8497071610cc0488073123200dc0188320871721bc2118c71006e00c45a8832083e3006c27481f110ca16642e28151166a0bdc1c584d3030e021a0a8c4331796219421a885d036205420f8c01b09d221bc1cd817d076626d41c9818509a216340f8819e873b2024413844f12d1067e2e7830f033d05f62e28423084a05f459a439b8736170c46b8541066e17b46408426873717143bb8881071b150c2f6438b90ca0b0c20c84cf0b4616321b9c85d12c905f616180ed02cb134c52084ce80df006c26d86770036136c247816500c2018c4d781a705f62f3c1ba817d00de2e8c43782e306e62f2c4e9417d891e05f40c28c60834f0dec1bb84ce80df10cc5e5806e82cb006c26d848f02ca0e2c32e81a68717136c247838b10ca050c2cc82d9166a17121c5c38b01ce22ec25b838d0bd9069e0d3853b12fa0e6c2f286ef0c9e14720b2c48f02fa0e6c1c580ed01ce31a445d8165096e0a4c638439b8a76298c25b838d85c62f2a1c5c42705920d443f9431186221ec20c1c1910c02089c02d416580be018c62c816503050dfe1b7805a86e705d416c805c86df08a4475436d95f2092402b8355084d0d5e4e685f4862b01c40e381d104b1008e2998491004506a643781b30352103c02d415f82be202a188c7a90f5a04743d341438976075c25b4053806603b44b6898300b100ce02f80610901006e00d83ad00a6118c0a183f1113e0f9417482f905ea2a9c3068611062a2a6c14b8473137e25b42ad8033044e0a4c5cb8c4d04c6207c41488e10d9622e4188431580c221cc14c84b30b15) (q (ReplayFast.packedGroup 6 0x20441f987ae883f16044df81f905fa2b5a20ec0151619105624b83df0b4a310a207c039018d0fb6228871a8717125c48942c985920f4c05c807706ff11cc41a43618aee21ea189c9d50f8d099613286228477005424c823b09ad0b261b0883484770ecc1618b5a830f02e42338469059208ec2c4800d001e00dc189818700350db626d848f02c90c4e4cd82c986020db405c801b06fe118c3dd83ed01721114231846708d20774180847306da006c24b82c9172a1c8c306838b062602e400d837f117e1bec37f869d0d4e1af449d847b059e0e1453c8ba286271d543c487ed0fca103c1748a770d4a1a9c34d88b90d7626c4189440f89ce05921f6c30106da02e400d837f05921c8c30687c8871702e41b6801b06021ee41bfc49709d2064a164c0b90036125c234846705910c4e1df87ed0fe22a1449d854508f60dcc36a831315150db6180847308c602e403b830106c31f1c24b84eb03250c4e542854516050c2610b893e860302e441a82098036080e4b987aa835313ac55d40b984122edc05c837f0ad210c44f28a4715e610741b083a7071606a402c88ef044a028c04a812b0c1506a61bf81a901722a7410182090ad22edc21889e518f60e3c19e83128567125c48a4209874e0dfc20e80b90ad20db4101885b04122f2444c4209874e0dfc42d8203083a02e42b4836d0f0d080e20e81a901722a741bf83610ad20c041d3805f08e6080c2188bb713ca0acc5798af704122c142e084190b5e016c18487dd014602545d580c486130fb41f183e506121082101c41d06fe2c3c05c805f04050f7e02f80631392125c0fd42b393ca2ef2101c2030c7a2c045c3805a840706a43d740f186ea10aa075c2990c1502e61bf81a9074e109c17282e10716107410182250566103c20a83df01e203ac05c87ae81e300344fc857f01e22eda1efc42705c20e2c101837f083a0acc1ef441588be1562159c013074e10bc15984428407109c1c582d706fe0e9c63f84270716107420a81a906fe080c63d441586fe0b5c170841504060b941d3805f08e6160402d8767044615640ec81d70c5a08d41e38424883b0e2c21382e106fe0e9c231846708d210fc11280a3001a160420e863d1402025420f80e500a2286c22fc1d903ae255220ecbb70822107450d4443814610bc48f8aa50c7a04ec5d3885c887f06a44cd837f084e0b5c1c583a7192d10561d3842f123e1d8c22f440f88e61052101c3a70406103a213c1a9071619d43d7441d80ae2ec220bc5230c69105610185010019103e030833d16b50f7e0d4858113210e8627b8bd6871706a43ee437f835220d21bbc4dd091e050a1bac377058605621b9c34b08f506ee2808c7a81e3291c1d38063067a03c402e851b1412028c56d81ba86db2c3c2118425066e03844f288ee865f12440a142038afe0cf444782028637122c1d043138a36071c2d74169892a05a425c401989620062180c60f11a10b1e110855104de072412f42b98c2228ca13bc56f110d08ee23384690021080e1d3820284231b0c463420388ce15fc19e8bed0856127462541398272041c08583ca83ef124447e41ef98720a6c4698aae835306a40d983fb119a1ed20d9c3fb074e0b1c0548ba507f6198c00c85ce83532c843cd41a789e622a20c9c57d095903d62be851e81e310ac211810501e1024600d808701220184234829901da080c4e4860d12da064c1138bcd04b60eb413b827112e603d20c9c0ed053211a402f8061032607c41d98221084a09dc10381ee8123006c2738090830f2b5c3714091810e069c2338463088a006c0488187001a161414b847306de07cc26a82e912e61ff40778229076a031404a80970de62032048c49b044e003c61f85850121061e04381a708ce006c0d4848f006a0b9c0b289710022223415e84d1030e1a0a0d4c087034e119c00d81a90b0a016c17b874e8353004401a8037006222641fe823a834f021c00d81a90366139c0d341b38036021c0d48013076a03bc437800d0856160c19e832f131a103a0d4c2971709069e00d81a70936021c00785831229069e043801b153e00d40d381fb170a00420d3c5830602133a043c01b00de021c24c849b092e069c076812f0305069e0d3801b09c2021c24b849b0b8201bc54f80ef0366018c2b9876b03ee135446981a883ef0f7c2e741a78626006c03781a706fa0bf423b41a78036021c24b849b0932170403781a700c6017407781b3854207c20d3c1a711a6084426a41a7834e2eec26a805b035307cc1b741a7939607dc1bf418380be016411481f082ff256c2f8408780de111400d808709c20c6c0ba817f002e089c448800f08ca03b409789e704c2260c048826302a6156c26982e903060e5441c85f10e0e22e42ed81ec830725c44fe820f125d05fe00d806f010e13840ba831b088a0b9c4b8817f0ace07840398c0b01ce060c15c8035067e145c29087e111fe1c1c45c85d70fbd060e0fd81a7177505fe00d808709c20b9c4bf417586fa0e04267408780de006c0438175044e2f3420e81b300be04bc4c1858d09ce02420bac17500de05fc1d983ad0ebd05fe00d817f02ea021c037818301da04bc02c836d09ce06a21b6c151118906a60438183003605d402c82f70351060e00d806f02ea0c4c1b6417f810e01bc00d817f0b8610740c181b300be04bc130898302a6) (ReplayFast.packedGroup 6 0xb721acc3c907960d742c3432385ce23b4139804f01a50b9e140860d029e0884139831315b20b9c4d681c9045d0b9e5c580af04610a0613985eb05ce0a040148313885e021a173c2730bd217ac1af822100262e2c4f1805106d602145a1428184e617a42f5835f04422b640e68a12829f08841398369045e08c404880a501360a040e48051029e17a41af85ea829f08841398231013608bc1b48091014a0a040a783390392014430683130646206c1ac805f037a217419a849d0a2e156c2f887090d3a08841398231014a0da4048809b050208bc0a781c90c1a0d6402f81bd10ba0ce424e805111da0d6c0308613066a145c2c783610b8e12dc19181731036025c1734361956a22dc3634359844203cc0c882a111910ce602e805b00b20032191c2210462026c052836901220fd4191805d00b211d435f432384420ebc2e28a17093a02f4079817885030884139828086272ecc306822104e608c404d80a506d20244117883910ba23b456c843d06b6053c36386e5092613cc25b42e785ce1fdc49a880685cf1c1c355822104e608c4052822f080e035c12f81910d8e053c0e481bd181a01441ad835907fa00e459742dd844209cc11782310e221b1c055828197a2270a0b5c22104e62b74622823101a6028c055854106d603cc02f8127037a270a01bca19058100c611082730bd217ac45588bb0a9e041462a816b02f100460068c7a801f2b3422c8a36801b0034007801105b90036008800f001a00c417383128063003c008800d006e00c427c818105020fdc5ec832305420b8419c86af074e04e41b68361181d0db6008800f001a00c454d83c715c622621b0c3a7124a0f2c61e89070f0d0ce6008800f001a0a0427c8031006e0fdc5ec8bf1064a0e1419c8bea85032fac14083fd11310a060078011001a00dc01884f915fe0c9414083850036262c3c68bf106731adc539431389f2003c008800d006e2a6c2c4889d07e2006c1f4898b08e90c061cc894514e50b9e1f783a514050b3602581b1174103fe1e6835b133902661f0812d02c9007600e85f080f72e4c269400391721a6c1cc85db0bae0eec0e280ff069a189c02186530d020264001807b16350b2611082b9814608c2133c04b088109961338264854b0b344b987a305720a9422787b2854b0b2415282cd87e22a32164c973006a24b438282b90f4e1ec43d98abd16de240434e87a10e0e24ec1cb84a5043d0a964b987a2853725cc3cd428d889e236c4538a768507116453b4277949600a40b941ed84be09640938ab882e707b40b987f482a30a344c24035806a13843f5403589c2054401a41ed82e626e20a8c2d905ee25ac0a8403589c200d42e54151891e054201ac4e1091e00d411285fd03da05463a9815083db184c270848f006a1ce411285c5076a09dc308839505d225cc40d848f0f421ecc58a81ec850305442b8836c84ef13842478035076225ba11dc6c9169a096a106c3ef119907f60c882a083f314945944141912e165c0a081c317dd07be55480a90bca2a9417083d0837704b40c0419980a222ec4db41878b82170c166418188e200a423b416f805205ba0b9c399072e201a0afcac9102104260af881481ab02ac1fd810901a9053655a801a81a708841188afb0156075c02840c989222aac25e817302d62a241a98050817327441ea406982e612e2022c4df054900a602280c90172006c26d83010af2125c268802901a6062c0a68917059e054c28c8521167221ac1ca806915021f244c387a081a702e4022801b060215e40648091030e272406980290536125c26d84d11766061402c82e712de1e72064c0b9008a0244014818700360c044e4857900d209dc14d8ab301a6125c27384d1019231042128c77066e170c0c28153029a14642ac81d9045e1ed2064c2070672293428c407795021e6a034c0b9008a061c306801b131a15e452487aa808b01a40c38835019201dc014818718f60eb402287ae82b303b40ac4151891e1364267408187e60f8a022c0bd008901de0c3883500d2032441a8069030e02e403b89c90fde2044400802918f604ac0908081107e22fc37d87af0d3a24d404b83128103125c4e48c7b024e0484069857901020cdc3ee8c85154a08345ae885d022602943d740eb8ac20602066c153031503262bf828281033104106842a80d320d40148187017201a40dd857f067a223c62f8c630856081c07380ef00a20324373406980d231ec0198299010203aa064c49d10d901a62bf80690c050206076898301020164288836e810305441cd4069867a223c62f8c630eee17840d8851a808f01a41df85970b2a011c31c4029830e02e4014801b170a07e4064808109ce0f7a064c0b9003616142df87168103018c05c8029003616140c38b8503f2017c048823b152626344438c4d02b2035c064897301021ec2064c9730f3d00a605c8199107e061c1648281052e1fbc45f86f50cde09a40fe89911022180c14383ad00be085c12080d70f5e109406480d3082a2dfc014806b0f8e0fcc01c80cd064e169c58240c9875a10ac14b81f903fa017c031815906ea08ec45783e300d603240f787c68503181c30585770c3506661648811106a16044df8199092214ec6214199830e0d84164881106fe20d420f806b075a02e421083e503322d4414083270f8e00e43d744218592)))) (q (q (ReplayFast.packedGroup 6 0x14ec2ab84b714ba0b8c16c806315b60dea108c211095111ce11485c488e313345d14189831200c2108c2110df50ea61d483cb0792029c42e85b088db02741e54469824e004a233c221065a06e4430818c86f7146428e837b0681118e4c681fb075d0df61be898c832f065c60985ce81ab0fec06a811e88b311640338287116a08e2230c4db1469117e22f8191084a10a41bc801088bf03b44384459874e241c03383370a6e10b421481b501dd11463018605052e0ae2164c10d04b907360e6825c8447088c16443e187c2181a221c8350f560ff45848744857311ac15c443f88ca118400840bb824a0f9c1f180bd01760592092c5bf10920c4a00ac015024a004a00acc9b024a005221cc4df02dd10c61748ad0884f1d8c02c442187f602b204cc4e7075a026220ec3f1119a00ec27382fd006d000e34d8003157d0ebe30686048283028c2e240278056009a020c04102810eae08e869686d712141b542b38af20aca0fbc3af0839060e0748182829f159c0a740f38af2250a051c3a901e50166051805881c7038c02c40e981d2016204ec09d00b1026e04d805881df03bc02c409381260162079c3ab00b102160428058802b00540794013802603ca063c0c705d5079e03b84f503ce07da0d3c41f0f59030e30b81a680db01b406140c7892201dc0b880c6876b0fdc1e6432d8e721d5c02c417d83261082072c0e500b101be037817d012101be03784450a420cb42eb86f5116200a442084f10be905f655580e70a7e05f2196c53b107d05f61d38bb708520cfc082c22911e501be55580e7005214fc29d8521083601bc0828983031a0a1c1318111084a0eb441f884118320d5a082caab01ce0674114853f0a7608e4082805900ae043c1da817c820b08e462f833d085604140778051065a0162114c22704511086008857b12290a8602f82a0883f2ecc3e24415882a09d443189ad0bcd10562f5843913c50fa613d8746817702ec5f241fb825e07ea08fc0a9023d0f961fb836e841308241fb8ab48133026446a40878f56021c4b9801a810f021c1fb8a90810f021c4cb8a8307f61eaa043c0870fb10f8614c801086230c443d943df88d62dea1e1c57f0b0200421d9c18511450ec6391897b025e020c0c043a189f224aa04ac09500b10e6e00881810aee221a112c12f0c0902661f884e705fa215c1c0809880f701ec26741d38fa2287c22780290fc105560aa82c88343123c0b880450342074c112437f8aa60c4a160c0a50e8508960b88740806f00dc16083e307d201845d640c994ae101a018c223044a0162003c0310a762ba445580070222032204fc09f00b101a62a78068862f0e040c040c789ea031c4ed8317097508a6114805886eb0df4096801083ef0fdc0fb436f8b9e173427c861686db15ac2b6801086d7157c499859486d31f4c3f087d108b22dba1b1c22104bd0d862df851906f6147219cc5bf075e0eb4191c5190a3e0d541a0431387620ebc02c42fb87aa111c3d242e786b60f32010c48505a20b4c01086cd073223742ae88e30c96211c2f881470e0e1aac31f840300fe0d9c34641418a4e050216ecbb30f390a8612f8259024e0a8206dc54508f6036c1b1868e85930edc5e642c585320a5c00842b988da0042140c44b12b10286050805884732c3c4378058833b0ecc350418d83722652011c491031a14cc01180730a2e14640088c0b033a0ed44378777021e0f0a106ca970bad079e1d583a900b216fc17283a08383070441f409987ce02641f1416582ea059202ec49706aa2e240f3405b876a0ecc02cc05900ba016c00841e78a0a133a0e7c567092e14dc2d7834f0a2d0386070842883530bec5034179892e2a620b5c4e50315053e24b8a0c81a711ac23682fd03520042057c399019502ae56588a71599023e33e86f4811717c40f385f48113124429d85e7096e0d6c4854083987218141c0860680eb0d741e4400f84e6088404782b9011602bc143828100ea021c04786130c1a053c110827302d61f8c04480830322003c15089e714a1003e260800f0f45022e043808f0026088413980d30156022c4798089046102ae13982210156023a045c22104e6097c0bc804b039d01d6047814f044201d41d885c50116123c3d4408b80ea088404783b10b8a021c009814f04e6022c0b587e3013e097c0e78179092e1ea20e7c04f039a10f4476416b844209cc118408b815e023c1d8808705021834110827312aa0fbc106829f0d8e0a8412f806301162c1a03ac14f00ea1e8a069c08f044209cc15c407585021834043808f029e09cc057828700ea1eca043c08f002a004c140860d010e0e9c189886f10ea16840e789b2815f023c1108273118602ae042823080eb206c03a823d059205cc3d28acb0e121c1c38686a70d561af41ea8a8516c21514203840306ca036c15b86590d0a0bc2047c2810c2618340a7822104e60b9c47685210156034c1178231015e1f8c2aa825f03222324285850703720ce4143815d01220a844f3812b02d6171c2e283af058a1d3c047416b82ba0d840b5808f8f52003c403881510121b5c539400f8f52206c3d987a70f4a1eb44a38485011e157411c800e82d70ebc1f240d385ce23b429d8273044201f43e140ab85ce23b413980ab0a9a034a055c32305ce23b4110827307ee05ac02880ab046105ae1ae8a9102d6) (q (ReplayFast.packedGroup 6 0x175404884e70212175406141f1805205d422384ff0f7503463038603053215d406841ef874e10bc61480e714720b8c1ec41e985fe26ea08ac2e5022a239a0e6c5bf0795062627e8391064d047e01c82c1023d060e4098bc51011060640c81758f7a2ecc3d2416f92f605d43914169830e08a2031c06300be06020acc3b70ec5055e087827b046105260a3814903d1050e2dd889b0d460bea024c049065504b61fb88fb005e07ba078c46b15290386027826681a3060400889f70c0d029e05483f900722f245da80d080931a2c2024019814e044a004c3a700be03b402480170012006411081f1025e10ac16585c48033002400c80871069006602f80ed001204b40788019106e00a403786f51162038417840f1874e10fc0788bda825b20d4004c049074e00cc19f849d14d22edc0d885a903b20022037c4430bad0126076806f124a10bc114841b0d9200a40968615009206c415081d100ae04ac1d3842b003202342e28095092e143c04e816f0b5a0c42096c0ed00de2494217841b005208a4364804903620a84137826302560e9c178829f011a025404e87b103f2176a070c9010fa101be0248229074e04bc096827f00de29a2024c3a7045201840ac812f01da09840ab818280330e9c0b4801900920732037c0ed04b61b2419b898301c20142024c04900de217c0da81b1176d012616f8493002e05a400c80ed00be07c411080490312106a024c143087201220c4c01700be0e9c5db81bd14d20f3c004833317962d320b4c0ed00be0e9c1498169176e106c534812f03120f3c0e68333067e01440de810d001107361498105030506261d382df020a30120b4c0ed074e05a416f8229020a24743644169874e0a4c07681690d921704110814309ea012602484bd03b207320b4c02901da01841d3812f124a0cbc26d84ed03fe2ccc0ac849312fd0066076812f08360e9c0c48019065e05bc09780ed083606241bb801981da04bc20d812b074e006448e82df00de08a40b48094831303b4097892508360e9c1e38189065f01840a1832f09260562100c5610401125602d80ef085112360be864888bf204460c8447005220621ecc3a708bd0bee26383d88087010c17d44778fa20e7c3e942d585aa202a216c42d04390ad623b82b484cb11dc298400388ee000a020c477008100ae23b8264803b00ac23b801c804f11dc013414b8056052a245c02b08ee18e2240c477005621fa1d5c4770755118e0158a52800b00ac002445980561882216c02b0c3910160158477109d0f9e01584770c8d0e7623b802b0c850dfe01584770c510156015847700a9010e23b8042858f11dc311421d88ee187a0fcc7030fa106fe57e8353017d04a6302826102520c5a0bec2170fdd047628f8379064502ee1bf897080b313ac24b817c802b00541f3402f8062170c1fc80a9073900ae0158770805b13ac17e83f3017500ae015876512e61d22015c1f90eb21dc401581bf0e9900ae3b88463080a1d84016802f0ea204743b6876911be1de4016802b0da61b3c336870b00b22dcc3aa405983f21d6402c8313075a0874225875c80b30884260808d0b8a127402c8a730eb9016600d845901de016421682c7176d04762318779080a1d84016811d0aba23743ba86cf001e1c2c42c875488c710143b0802d005e183430887750eda12a437d86cd11bd10163a681f90eb213d447c874883f307e43ae839f098200b4015802f0ee2111c1ee86a90d9e237c3b080c70ed10f6e5f9851683f300a43bc8b2300521de4227802b005e0f6a08ac5bf092a124c08c40e58562287206fc05b01ca0252023c29904b6096423189c501d2127406f885d0a2e279c2f4860d0ad2156c0d880d7139200a408a88190bda20b441d849d055a26b440085c50626204423b844707321cec3b88051068a1204411848512f20bb402380eb1656213c43c868b07ae0cac20686a4808f11dc22383990d961b44366869b0d561af436e8405150a011c195892703f1120664a819888c706e40d880e901be0cd402842fb8d220caa0d0c97309d215e424b84cf09020df401487a30f621e743d2839f05d213a455a82a5034e0bec35288b909521e9c18781a086fb133c1be84628903125c2bc8a7488ef1df43cb8bb30f0105c627b8171045e17044888030879b0b5c1e441ad92fa0b6432e81ac873b0b5c1e6438790820bc64f884ff0f950b8e19f822885ab121440442b58ee21cec42841fb892227ba0bac17503f506ce15a840314ee0d2415d836705aa19fc178414d8052053417181b30fc105360a682e380521eca0a6c0290f960ff40a6429b8452097a111c387089211ea0c4c4dd02dd0096226802481c3016c088810d01c20cfc04a4119813a0f3205fc017093e0dea049c05b01de10a4616845e80f701dc30b807b12ee253c188407b8536206c03b87cb00f6139c3e287c902320c7411580970442098c118407b8536206c03b87cb012625cc03d87ac812702fc08488ff0e121c34188869d0d4e1af41fe82e280f70a6c40d80770f9625cc3d8831d032e25cc3d8817310361f2c24b89710446024c03d855b05d217c40f2839c8127125c0c484cf09a20bdc049818b032206dc1388860863b24145ab429b8536006a08cc109103604644b081730e0e22e4384869d077a200c25487f885c724ec167847b063a29da16cc49112fa) (ReplayFast.packedGroup 6 0x17940c140a1814611cc0828229034e028414c8297002207540e18611013b031404e879c818b28c424180a3012a03c43ed80c507f6046416781e48387028414c81c3014608a40d384510306076c04a8a5f0189079655187d483b70f142e6418383061e720eac60d082902860e180a308e608a460b81d3163e26b40ea8011025627fc050885d1852091c28d41d583ea0644431851a83a7069c049879d0452028c04e8183012a038409581a103f9070e0518473092e08a4143855b0a2206d412f829903fe098c17883a1165a28c20dec0a301fe03141fd82e7030503fe1f780fe834f024c0c0800f14620a1c0d385bf072a028c1d2818d04c609c4233855b036a0a6417885f30e0e22e435581bd15fa0ca40008402837b23a451841a784421d5c0468971084e025409581a7036a06f41238230837b0d8c28d8baf15f106d61e18ab8834f14541b18af906a60d441e7409380520e9c046809307c9068608882848077081401d418381460fec236417b830607541c6817a8307127c09441758df61a9c56687a28107020c3d1416f892e15e41be416785d204220afc49d0a16038c12f408395ca1c24386869d0d4e1af449d82cf0105056e1e48421079d056615787ee82ab082c0ed414b858e2c2a0a2c49f1661050e20a85e111e206c44d640c78ad2183c0638604804f121c01340db81460f3406d411f85f20e0a053c3f9023e029a09bc4f7081d04a6113815a822b0ecc17e831307d5036e05183c907960b8405080508127105421780db0452024a07ec49702dd036e21781ef0bc606d2069c3f9022903461278608818f0a6414b80110aea14d443e83790a36091c2f440c193da27541f980b102bd02662eb85db163a07141a6826480f7160415c406f80ce08e2031c13712ad00ee0dc89c5041e02fa005c03b0016069a01bc69d0e41002e0058063137a1e6a005c063006e002c014817507ea23e403d84a90df61b0c45688cd00de1f0203dca8100c60fd446687be80df121404c406381a21e8c0688037007601bc0d382af018e0304031800b005205d401d8001034e128c0b8826300f5031e0688037007601bc0d382af0182031c3e140d1801600a40ba803b000201bc1cc83fd150223345ab87bb0df61bfc34e86a70d7a0342060c7a9042e2d7c3d3406f818201bc54087aa80df0004005802902ea0e6403786fb0dfe1a7435386bd0f560ff440680d195920ef423e80b1012e04cc06740c180c6002c1108001005205d41cc80d301820344390803b0d3a1bec3d384a9034d034e01b80c681a308f41cc826315f2176c1a286fb0dea1bfc34e86a70cfa1af41de83bb0806101c3d18a8507460ac406d40c18772002c014806302b2088401d83fd083e2334387809701360ab401d85d5001608f4000802902ea0e641de86990d361a74351867d0d721bec07e8403080e060c294856301b5020e23d87a3070a24dc53b403b80c600dc005861102ce2ddc27c88cf0076020c11080d11346034c4f3812f15f209bc3028129072203042b481bd06ba005c3bd83208107002c30888cf02ce1f0c48185690c22020c112839a81a718444d180d109f20e6c18b838f0b65018e069830700c504964d183df05720f82069c063006e002c01481750fae1c7437887d5013226943ed4099873212a429182110df61bf40658aa3028a1b3436f81df04360b44169800508b20dac3488405089a0cac1064063806e002c01481750732000417580630fa21f5c38e86f10faa12a42918b5f0df61bf437a820d0d4e052c0ef814306ce0fb41f340638f3a002c5bb841e806f139c0698973077200dc00587ab005215e424b806301321342069c00b0342080a01bc037001613a44bb83f105fa04941f185fb01a500de00589730076139c4bb83f105fa184401b40638052018c268818b16722cfa04cc155134102461a480da80f70e642ed86fb0dea1bfc34e867d0d7a0eec201822306e60ac4344400b80160bc41dc801b02ea112c01ac8ff0e121c1c34e88a10005002e005807709ce2524273800b05e217541dc8001006a0c7403d80910faa1f6c2918368806b0bc41dc82a50fa21f541488397012205d400e828305d207842218368801700d41dc82f11766070c00d80910412125c15780990002002c152879c8017074c1cb89530f4e085c005870683a7203c40481e50ee5070e5d984ff0baa1e742e5861705e205d45d98035054a0e643d48a730e0e087c24287a6806b0bc41dc8a81038600d40e98174806b006c01a879c83a72a0453987071172176c13181710f39070e2ea861713ad04f6083813c803b1a94353869b0e1224ec1de82d100390586074825a8213156c38c8196819b1c1c35587090d3a0ef407c8406816f0d0428d406b83e60332031c0630c15007e24982bf096d00060f881d30002205c13380c7021100060e98175088e074c0ba8449089a01ac40d8611101e148c13381f9094617540c186fd0dbe08041f3865f0caa1c0431986fb0d9a19ac3618211090a111413f855b0c160a1c000826b0386166c23c82aa8003058400f8b7d000202da13fc4c50a562df2133c1d31036068408441d380d61754014861704ce0a940e9426783e22c8400d41f98186202a0f8c0c30f750426061880c80d701ac2e540c3889e111c178802902e901ae0f884f91036111406184e700d5030e178844f1036))) (q (ReplayFast.packedGroup 6 0x362e0815e8013005c006855b00120e541d38181014627144c1810301ae004c0ea885d05e229ec57e8909065210343834013802e002405183a70032005c00480a3138a00545188001074e06044c180d704c60e5400985210bb21bd433e840680270fdc00b80090146260c1d38afd138a040c009806114ba16fc04e805f001a0f4411685cf0252132c466818e8033260c4e281030075002600a800d0ab6005c0468019001208a423980e301de03a428883c304b2015c13182f1103601b421b817f146101b65e5844080af02340048019010a028423940098032005c3ab849d04ae015c28e82bf00122b9c532400980321d5c12b849d00ae147415f833506520234004822101ae056c0c08015001a156c22081d505e2206c2048a570be1015e00b80190eae095c02b8ae710ba0d7c2908015001a156c5188001088225640a640578eae088400c82d7079e0f2408084208033003400b80930eae088400c850704ba076402b886300da0b6c16f85590b3e16742e5406d879e0f2408684208033005c00680930eae006403a83b505b601b40284075811a005c00680930012060400c87570442085424e82ad002a156c05683fb00ea28c4000807b016e06c42898051068a0b6c0b4886705d202f42b48579083e1f5420b87d6817b0ba42ad82f1073e28c42f887090e0e25640bf86a70c961aac0e287d507ba101c2448715016603ec21640b7893a097428e8895057e0f22004c00910bd01ee00a875704421f4203ac415075217944e389ac80330fdc00b800d018a024a00ac00d002e0e9404680150032038c0494019874a0fbc062401580320e94046800d002e005402880ff00ea01ec049c22912a211ca03dc3a5011a006400a805101fe00342ad8757093a0b6c19a822102d207a44338c8f015a0ba41818011017a224c222807b05e217c438486cd0faa23843eb4075810a1d5c24e83351311005600c83a5011a0fbc00b81b1002a0f244ce80b700db170411482bf0b51005600b83a507de006400a82750362013c03686c90452217c220406d802e0e941f78019002a09d40d8804f011a09340498440802b06c412c825d0b8208a42d4885f0586005200cc3a5011a0fbc00680170a0601d428385050cb60504239825d0032014442e89e500da02fc17a8168817f0fbc1d282bd07c6104c070406d87de0e941e482bd07c601ec629401980962b9c1ac400d802e154c0518019036202fc2e08229001a0fbc036807500a2031616b873c80eb0d7c03a406d8a2e212c19a873d00a1003600c80bf0452170400b85530362028c006851710960cd402883f70e79003600c80bf04ae092c11485c1002e154c00481b7014603c400680db057a03141d7814310ba11bc1e78119020e01b409840c5817e08a406d82bd0032170400b85530012028c1fb80c482330fec1d440db8032143405f80db045103c600c850d017e08a417980db85ae061a062c3c90e7e0d7c1a98516817f005c2a98019036202fc1fb80da817f005c05f825b04c6154c0518757003200240c081b7036204444d680511462031400680f1012a03fc0588b710376182c17881750bb504161cf850907ad03c600c80170aa606c44d680bf01461d5c07840c5802e154c00c81b1135a02fc12d811100a2028c3ab8061018a03c6213823a818b028c0de8094817f006400b855301461d5c0d880e3010a014405f835b076902fe00b855302821d5c04280a0801306dc0d8800912ce2edc0088379142a125412b82128033005c2a98019012617041a1822881271d5c07782608033005c2a98019012602de3ab808504c1024e0498019002e154c05185c1044208a428f82bf07920fec0568a670591024e00c801715ce02dc049885d0881024e2a988f10a322be45e585c1093a021411d40198126006405bc35f06a6146a00cc01701262b9c00c4093802e154c0518a3a8033005c2a980a300a200642398ba100e61c4c22083ce8033005c02885c113c211040504017802e094c12a81270eae006407780850282038c0da80a10126075442e8437182e02da049c01704aa00641298757010a050409381b50142038c077809308820cc45d7851a81430fdc0e64093802e095412987570032028c077808501c6049c0da80930282125c4798249014202fc28d8baf00a2075c11a830a8127279428d8093017f0d0452e8353079d024e60b8379110d006600b8255011a0e9c1298757093e11a4026837b024e06d4191811d182e240c0ea80f0802f024c0d38019011a127c0dc818d013a005c05f8afd028a310c1b0804f06a20d3c61f820f07422b042c78461018a11c40bd40c587260614274819e802f00640c688630a42098c04683a50372127c00b81a701260a1c10280c5187e15fc08e890301e3079c15140c5946200041ab82f0813b06e402b81be8033024c04e8757093a094400c829f036a147c161833b17b6028423a4019813a1d5c1288245093a028c0d3809303020a1c062841503aa206c17885f50e0e1aac07880190bc2147419484770805006661480190f3903c6090813907f604ea062c09d0eae094424e8093030228c4062851f0a3a156c0da852105320a0417840c5813a028c0d38093066a0afc39f83fb0f39028614c82970019027605181a7012608a408284730142145412f80c503a6083c14c834106f2240c04e40c5882a) (q (ReplayFast.packedGroup 6 0x14404f801501bd00761d68023004e08e400f801d040e06840ce822904b5009e24f8145141e06e4113807301ce2f8c12f401d8472007c10381a1033a08a400e4023875a08840378067040e007c2158337120e2be400e401f81ce009c077401d917a06440ce801d0021006e0008003070e112c0c08445001a20fc39d88bf0bb61f740ac826b044201bc0338023040e208c4c9848103ba006c008805301da00cc00e400f80060e1c47f87070e1a22e435e85db055211f2006c001107e200400183870e761644408845f072e013c5308159001a0604115826b001e01341a28337043a053c416845d003e1c2438383ab0d3a22e404c893a803f0a54045839c801f000439d87dd04d6241c14385f5051a1c24386869d0d7a24ec1b9847b06ca052a006c003006a0e1a001c0010b2217bc0148181003e0124007800d007609dc009873b107e208c416881108be2004001804f00960b3c02e893a800700042f78277005206042c8873b107e208c416881108be2004025804f09fa017460082d100061aec35c86a711721aac22b8aad0086015a001c0010e7611ec1c287af000600e435284310641017634c869b0d3a1a8c35c86fb08ae11ec556814a8077019400980010075013e1368062809714b4315820d0d72045a017c0011059003603280010052012400f88230026003c0c0800d000220fc017803b814e1eba017c0010fde22fc37a882d090a20041cc848c801b004c00680490ad200a40a288730d2a0c4c01784450c160b1417c8a95071e07dc01d83eb08760e0c09d8be919360cc40288af9022500be0008569001a05141898221024a012441f802f0c160b1400b803b85f20202017c02903020ae402581b7156e098c28d80d70bb60ca40478408802b31d400b401380021f1a007c00d0ad200a4009814515a600544398305001e13940c58ad6802b0004006801315a615a40a280f3092e012401481a91226138c50382b305ee0b1452e8b89045200bc30581cf041e0d3c01d837502460654196818907fe026c4ea4013801a03cc2b484970a3200a41c58a4d03e6054c0278b8902d60782006c0290a72003400a80130b4a01740bc8a4d11150056000800d0a42012400f80290302005c41f8823105a175c24286f5091a1f1c1cc8065014e2002007c497001d003600089e50a6e1484024801f107e208c2eb86fb0d4e003400a8483090a20b402f84e3000215a422f80b91021017e000801f104615a44f285370052003400a8485105a120c43981250b4a003e007890f002100361ca805f00ca08843b1800d0b89019600087dc80bf000457c87dc802b0004024883f0052060429085d70dea19f429b89e50ad2032c10a8015024a169c3ee8af90096182c162805f0a1a047a02fc25f01ae102c194888f001a147a025c2b90bfe276200ac001009220fc00f85210052032c0c085d70dea19f422f840700fe015c37f86bd0df61b0c411823d13ca03dc000881108be005425340498a6a24c43078799009214d406385690052044413e81d1039603445d0849d12362ee2024c5350c1e031c2b48c070bd22ba4552860506a62e4200fc0010f5e000439d84910ad214cc28b83290096128c014859100922004032801f00be20fc02b86b10cce1a7437f80991801007e2b485330922145c2778029003d0196277802900ca007e1a78371003e0d02032c3f30b5e07ac0e3807100720c9419382f914b9017e02585330ad2183c6014057800200a40c08811073e117c201404b8a6607ea024c53301a500ee18a85ae805f08a40b04027893a2bcc35a401d80b604bc095842b14fa025200dc05b087e22f4032849d01dd00660008834802f00043d7400b8636121408286ad0b7a0c3405a86cb0cce0b4c075804908050006005800105b9002e00087b4801300a40c04001832e006400b801b0002002c00e818100120abc3d0879b073226f44eb860d05e2206c4d487a7090a1ea200ec00909e60b62005ca3100161e8200bcb210f360006000801714be183405483fb167a0354004802f06322aa41198ba907a1005e0008bb311f61834518800b0f7100065408bb3002e002415782f1003a28c40008a60803b00240a88019002e0abc17883a1025a2d2c00d87090e1a06040b9881b0d3a1af44d487b905aa02ac49a847d0162025c09983fd019d005e00482af05e200644a783f5002e185c0a8812d042e006c0c0844b11fe1c1c33886ab003a21743dc8399080626a41948483191a145c28e83811382068c3638929047d007602580a507d100664b98019054a107200cc9730f461c1400c8a31001625cc3d040198032136c2478069033209ec0b8807680331c144b987a10e0a139c2e783d300120abc00c818102e6030c260803b004e0c3c2e581090c1a0bc400e8acd0be21c54059870713520c0435581b2807725cc3d340278032060427383d30e0a25cc0b98027070e05bc3d5402789ce030c1e9801d0106059c1ea401992e600a415282f10186002415787730f5a1c3435e87070ce21c24353869d0e0a00a417884010186002415787a100160efc1cb8a4507122a1451889a90166009c04387a709b606b200bc3a107e20dba009c47f076100260048bb30025002600487c2802700243d5400f892e06dc569805d01e90026004800f1462002c5e3400f801e0b74009401585620242009c00f0f69) (ReplayFast.packedGroup 6 0xc8013000a000400184eb001603f2001c011070e000c0048b2680070014001800d0dea1bfc45886bd000d003600885d70013008c00880050a42148c00f800e800b00640098011000a1244006801509ee00740108521059e005c00d8008802f008c008802f070e00d42ae84aa801b00640098005092213dc1728020800b000438a8011004600bc00780170a461214004803b002a02bc55185d70436086416882d30df61bf437a80050d9a1b7c0ef867d0d220dac021832b0732003446c40238002008a00dc84d150d001e1c3801b00960a9c0034001803200ec0004021908a019200fc04500c9000e0168002803b2304032400d8236100a000c0010019005e00080328023000400f400b80020072003c001070e007c025822a8007125c00184eb05fa01a40b240038082014c24b811500b22a845bc80630099000603280130032000400184f70359000e0088001800e002401d8015001e002c1e983990e2a009c01784850032000c011802102b201241448641061a192c3568649002618bc36782d305a219cc33c86bb0d4a1a64075802504460ef41bf8055080a023404b80170d0e1994015800105de069409988e10b26225a010c0130032009c0108016804f001c00580190026125c2bc877e8017001c00b800b003214ec0138090802309cc110807d0025002e009800f0036001c004803b002a0e640258017002200bc24280190006008c01081590092002c1844021800e002401d8273044200840238c0d046208bc29083c302ae022c0b1808301350086017800f000e002401d8015073209cc1108231045e025c0ae83bd0d3e225a008c0070012005c01c84eb16d200642bc849700b2015c268863700c20bdc0108c8500222b6c5ee851906aa0212013c4910af2011428c806b1525004613980070442011c004803b092e21ac02c80a1010e05da003c06500320044003864d002500460088007003214d401d8065004e0e1c00a800f089622cc1cc89a90e0e1aac241802907b5009e008803b070e00540ac839914e609cc11080370e11004600c8011000e009c03284ef035900460088064804f001c00c8535007e0064003853500de2f2c0c6805b004e00c446581b70132310a018cbcb04ba06c401885ec804f14d40378bcb007a01340d880630535004601a800f070e001c00c85350022009c0178159090a004c00b805100da017c2f68263009e17d44d48707072a0252027c445009601040274051815214d4552891f00ee0144105807b02da252c11781550136170462b80630eb6066a01fc06d00be01c457e805a807b013c040803180ee0142013c53500de09cc476836300ee01b442a4011800e006429a8567092e019c393809d0a32017c0188aa5123e01dc03c8075012601cc0d781c903560a7411a801101362fa409e8130804300c404d8232800f009c00c8021000e0192010c03f005e02ac01d801500461c541c3800f011201741cc85f1114a1c24383870b011e01fc361869d0d9a008435586df11ba238c1e08403147a00f40a380a701f20adc1a3405d8032009c02e40898032009c1c3844b00b9013e036804e80bb02a4032403f8032009c0448065098202ac007803b0046006401383870152029400b803f005a004a01fc0150732112c38386ab080618fc384869d0e1a1af4353870b0e2a006c02e80a3004a027c4ee847d0776088c2b1848b057600fc513864b051e0522052c387004e0064054844b15ca17dc00d80a502b102ae032801900460e1c2ae802f092e156c01d8015004e2ba40548399089602ac38487070d4e1aac2018329002e145c42e810f0216000400940ab94e602a2044c4dd011102a6574807700da2a944f140a788b60d9c20140a5892e08841398971014a0c4c0dc81ec814b25c405d8313182e06e419c40a38732288a049c85d0125020e24e83350a2d01c602f808300df01c4037836c8143088402383c30599027e23d84470896205203dc279046d01c6038809d141e01ea04ec063093a145a04cc5c1093a01ec12f400b85da002a04ac31f0105019e24b857b00cd024e049851680e7145c039809380be0142027c05f009d019e03385168123019409b8012811f16ec22580c90be1023611f824300560364202403f869604d423c840501ca100a01ec03f0079022e200843c810f10041db408588020d02041c42903010206212818080f703bc0c040798822060203bc435030101d620c818080e3039c0c0406f81da0602036c433030101a6232818080cf0cf40c04063867e060202fc3370301016e02d818080830eb40c0403d807a010202ec3990199015e24b819280a7126c1d94045891e0112027c42303010136215818080030004060404b8002117a024c00102f9010e00082b4806b0004278403380021e0a014c0011241009e00086188047000441d401f800220fa00ec0010c35006e0008810802b0004400400f8002208a006c001001a20fc0018387001e11142258181075a00542ad836d038203b42158425066e144c10389f30fb900560008003107e2004006800f070e112c0c083ad08aa114c222873b00361bec37a869d0cde00743f781c1051609a4032801f01ae10ac2128015066e081c09f805101ee008c20281e302fa08fa011c65708c6037403c83bc803f00043f7817d048100561d6842b033a109419b8031040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4120 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1172 32),Z2276,Z3257⟩,⟨(R u1 Z386 1),(R Z1530 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3641⟩,⟨(R u70 Z664 70),Z1784,Z2695,Z3879⟩,⟨(R u27 Z916 27),(R u71 Z2004 71),Z2847,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4149,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1249 121),Z2320,Z3319⟩,⟨Z454,(R (R Z1585 u91 91) u96 96),Z2537,Z3713⟩,⟨(R u71 Z720 71),(R u100 Z1848 100),Z2753,Z3911⟩,⟨(R Z1003 u92 92),(R u57 Z2078 57),Z2890,(R Z4021 u12 12)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4166 u60 60),(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1451 u61 61),(R Z2379 u112 112),Z3380⟩,⟨(R Z521 u91 91),(R u65 Z1676 65),Z2594,Z3775⟩,⟨(R u1 Z795 1),(R Z1900 u69 69),Z2787,Z3938⟩,⟨(R u6 Z1063 6),(R (R Z2142 u46 46) u58 58),(R u121 Z2943 121),(R Z4042 u20 20)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1480 u125 125),Z2419,Z3517⟩,⟨Z610,(R u100 Z1730 100),Z2678,Z3830⟩,⟨(R (R Z866 u20 20) u26 26),Z1952,Z2813,Z3965⟩,⟨(R u7 Z1118 7),Z2214,Z3198,(R Z4062 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4125,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1193,(R (R Z2300 u46 46) u61 61),(R Z3261 u125 125)⟩,⟨(R u65 Z403 65),(R u32 (R u27 Z1535 27) 32),(R u57 Z2497 57),Z3661⟩,⟨(R u70 Z673 70),(R u100 Z1826 100),Z2732,Z3883⟩,⟨Z937,(R u48 Z2025 48),Z2854,Z3987⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4153 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1261 121),(R Z2327 u125 125),Z3328⟩,⟨Z463,(R u32 (R u28 Z1599 28) 32),(R (R Z2563 u52 52) u58 58),Z3721⟩,⟨(R u71 Z727 71),Z1852,Z2767,Z3922⟩,⟨Z1032,(R u121 Z2098 121),Z2903,(R Z4026 u12 12)⟩⟩,⟨⟨(R u70 Z276 70),Z1457,(R u48 Z2384 48),Z3386⟩,⟨Z562,(R u65 Z1684 65),Z2626,Z3784⟩,⟨(R u1 Z809 1),(R u6 Z1912 6),Z2793,(R Z3943 u12 12)⟩,⟨(R u70 Z1089 70),(R Z2164 u122 122),(R (R Z3099 u122 122) u123 123),(R Z4046 u20 20)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1485 32),Z2424,Z3550⟩,⟨Z618,Z1746,Z2682,Z3839⟩,⟨Z878,(R u7 Z1974 7),Z2834,(R Z3969 u53 53)⟩,⟨Z1132,(R Z2221 u123 123),(R (R Z3206 u122 122) u125 125),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4129 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1214 u96 96),Z2304,Z3295⟩,⟨(R u65 Z411 65),(R u32 Z1544 32),(R u121 Z2519 121),Z3670⟩,⟨(R u70 Z679 70),(R u100 Z1836 100),Z2739,Z3901⟩,⟨(R Z950 u91 91),(R u100 Z2049 100),Z2859,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1318 u92 92) u122 122),Z2362,Z3337⟩,⟨Z474,(R u1 Z1647 1),Z2579,Z3737⟩,⟨Z735,Z1881,(R Z2776 u53 53),Z3928⟩,⟨Z1039,(R u121 Z2106 121),Z2909,(R Z4030 u12 12)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1465,(R u48 Z2389 48),Z3413⟩,⟨(R Z577 u92 92),Z1701,(R Z2642 u123 123),Z3791⟩,⟨(R u65 Z828 65),(R u70 Z1938 70),Z2800,(R Z3947 u26 26)⟩,⟨(R u70 Z1097 70),(R Z2169 u122 122),(R (R Z3103 u92 92) u123 123),(R Z4053 u26 26)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1513,(R Z2430 u112 112),Z3591⟩,⟨(R Z627 u69 69),(R Z1769 u36 36),Z2686,Z3866⟩,⟨Z886,(R u71 Z1988 71),Z2838,(R Z3973 u60 60)⟩,⟨(R u71 Z1146 71),(R u100 Z2257 100),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4137 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 (R u27 Z1231 27) 57),Z2311,(R (R Z3315 u96 96) u112 112)⟩,⟨(R (R Z442 u12 12) u26 26),Z1576,(R u121 Z2528 121),Z3707⟩,⟨(R u7 Z700 7),(R u100 Z1841 100),(R Z2748 u125 125),(R Z3905 u20 20)⟩,⟨(R Z998 u92 92),(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4161 u53 53),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u27 Z1336 27),Z2374,Z3373⟩,⟨Z501,(R u1 Z1656 1),(R Z2589 u122 122),Z3759⟩,⟨(R (R Z789 u96 96) u112 112),Z1889,Z2783,Z3932⟩,⟨Z1048,Z2117,(R u57 Z2927 57),(R Z4037 u20 20)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1476 u125 125),Z2394,Z3445⟩,⟨Z596,(R u100 Z1722 100),Z2674,Z3826⟩,⟨(R u65 Z837 65),(R u70 Z1946 70),Z2805,Z3959⟩,⟨(R u70 Z1103 70),(R (R Z2194 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4058 u26 26) u53 53)⟩⟩,⟨⟨(R u1 Z373 1),Z1525,(R u48 Z2444 48),Z3616⟩,⟨(R u6 Z638 6),(R u100 Z1777 100),(R u100 Z2690 100),Z3875⟩,⟨Z895,(R u71 Z1999 71),Z2843,Z3977⟩,⟨(R u71 Z1153 71),(R u100 Z2264 100),(R (R Z3236 u59 59) u64 64),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4121,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1178 32),(R (R Z2297 u46 46) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z396 65),(R Z1531 u96 96),Z2488,Z3642⟩,⟨(R u70 Z667 70),Z1786,Z2727,Z3880⟩,⟨Z925,Z2005,Z2849,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4150 u60 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1251 121),(R Z2323 u125 125),Z3320⟩,⟨Z457,(R Z1586 u91 91),Z2541,Z3716⟩,⟨(R u71 Z721 71),(R u100 Z1849 100),Z2764,Z3918⟩,⟨Z1004,(R u57 Z2080 57),Z2892,(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4167,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1454 u61 61),(R Z2381 u112 112),Z3382⟩,⟨(R Z524 u91 91),(R u65 Z1679 65),(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨(R u1 Z798 1),(R Z1901 u69 69),Z2788,Z3939⟩,⟨(R u6 Z1069 6),Z2154,(R u121 Z2944 121),(R (R Z4043 u20 20) u53 53)⟩⟩,⟨⟨(R u71 Z313 71),Z1481,Z2420,Z3521⟩,⟨Z612,(R u100 Z1731 100),(R u100 Z2679 100),Z3833⟩,⟨Z873,(R u7 Z1962 7),Z2823,Z3966⟩,⟨(R u7 Z1126 7),(R Z2217 u123 123),Z3199,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1202,(R (R Z2301 u46 46) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z405 65),(R u32 Z1538 32),(R u57 Z2502 57),Z3663⟩,⟨(R u70 Z674 70),(R u100 Z1828 100),Z2733,Z3884⟩,⟨(R Z945 u91 91),(R Z2034 u36 36),Z2855,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1263 u91 91),(R Z2328 u125 125),Z3331⟩,⟨Z466,(R (R u32 Z1611 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3722⟩,⟨(R u71 Z729 71),(R (R Z1875 u5 5) u53 53),Z2768,Z3925⟩,⟨Z1034,(R u121 Z2100 121),Z2906,(R (R Z4027 u12 12) u53 53)⟩⟩,⟨⟨(R u70 Z277 70),Z1459,(R u48 Z2385 48),Z3388⟩,⟨(R Z574 u92 92),(R u65 Z1685 65),Z2627,Z3786⟩,⟨Z814,(R u6 Z1918 6),Z2794,(R Z3944 u12 12)⟩,⟨(R u70 Z1091 70),(R Z2166 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4047 u20 20)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1496 32),Z2425,Z3575⟩,⟨Z619,Z1760,(R u100 Z2683 100),Z3840⟩,⟨Z880,(R u7 Z1976 7),Z2835,(R Z3970 u53 53)⟩,⟨(R u71 Z1139 71),(R Z2222 u123 123),(R (R Z3207 u122 122) u125 125),(R Z4085 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1215 u96 96),Z2306,Z3301⟩,⟨(R u65 Z412 65),(R u27 Z1547 27),(R u121 Z2522 121),Z3689⟩,⟨Z682,(R u100 Z1837 100),Z2742,Z3902⟩,⟨Z981,(R Z2061 u112 112),Z2863,(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4158 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1319 u92 92) u122 122),Z2363,Z3339⟩,⟨(R u27 Z490 27),(R u1 Z1649 1),Z2580,Z3739⟩,⟨Z739,Z1883,Z2780,(R Z3929 u53 53)⟩,⟨Z1041,(R u121 Z2107 121),Z2910,(R Z4031 u12 12)⟩⟩,⟨⟨(R u7 Z295 7),Z1466,(R u48 Z2390 48),Z3417⟩,⟨(R Z578 u92 92),Z1710,(R Z2644 u123 123),Z3792⟩,⟨(R u65 Z830 65),(R u70 Z1940 70),Z2801,(R Z3948 u26 26)⟩,⟨(R u70 Z1099 70),Z2170,(R (R Z3104 u92 92) u122 122),(R Z4054 u26 26)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1514,(R Z2431 u112 112),Z3593⟩,⟨(R Z628 u69 69),(R u100 Z1773 100),(R u100 Z2687 100),Z3868⟩,⟨Z889,(R u71 Z1993 71),Z2839,(R Z3974 u60 60)⟩,⟨(R u71 Z1148 71),(R u100 Z2258 100),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R u57 (R u27 Z1232 27) 57),Z2313,(R (R Z3316 u96 96) u112 112)⟩,⟨Z450,(R (R Z1581 u91 91) u96 96),(R u121 Z2529 121),Z3708⟩,⟨(R u7 Z701 7),(R u100 Z1844 100),(R Z2750 u125 125),(R Z3906 u20 20)⟩,⟨(R Z999 u92 92),(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64),(R (R Z4015 u12 12) u20 20)⟩⟩,⟨⟨⟨Z188,(R Z4162 u60 60),Z188,Z188⟩,(R (R u27 Z1348 27) u59 59),(R Z2376 u112 112),Z3375⟩,⟨Z504,(R u1 Z1659 1),(R Z2591 u122 122),Z3760⟩,⟨(R (R Z790 u96 96) u112 112),Z1890,Z2784,(R Z3933 u60 60)⟩,⟨(R Z1051 u69 69),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2928 57),(R Z4038 u20 20)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1477 u125 125),Z2396,Z3446⟩,⟨(R Z601 u5 5),Z1724,Z2675,Z3827⟩,⟨Z840,(R u70 Z1949 70),Z2806,Z3960⟩,⟨Z1105,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z4059 u26 26)⟩⟩,⟨⟨(R u1 Z376 1),Z1526,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3619⟩,⟨(R u6 Z641 6),(R u100 Z1778 100),Z2691,Z3876⟩,⟨Z897,(R u71 Z2000 71),Z2844,Z3978⟩,⟨(R u71 Z1155 71),Z2265,Z3245,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1186 u20 20),(R Z2298 u46 46),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z399 65),(R Z1533 u96 96),(R u57 Z2490 57),Z3645⟩,⟨(R u70 Z668 70),Z1789,Z2729,Z3881⟩,⟨Z928,Z2011,Z2850,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4151,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1252 121),(R Z2325 u125 125),Z3321⟩,⟨Z459,(R u32 Z1589 32),Z2547,Z3718⟩,⟨(R u71 Z723 71),(R u100 Z1850 100),Z2765,Z3919⟩,⟨(R (R Z1027 u5 5) u53 53),(R u121 Z2093 121),Z2896,(R Z4023 u12 12)⟩⟩,⟨⟨(R u70 Z274 70),Z1455,Z2382,Z3384⟩,⟨(R Z525 u91 91),(R u65 Z1681 65),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨(R u1 Z800 1),Z1905,Z2790,Z3941⟩,⟨(R u6 Z1077 6),Z2156,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4044 u20 20)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1483 32),Z2421,Z3524⟩,⟨Z613,(R u100 Z1733 100),Z2680,Z3835⟩,⟨Z875,(R u7 Z1965 7),Z2824,Z3967⟩,⟨(R u7 Z1127 7),(R Z2219 u123 123),Z3200,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4127 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1210 u96 96),(R Z2302 u61 61),Z3291⟩,⟨(R u65 Z408 65),(R u32 (R u27 Z1541 27) 32),(R u57 Z2503 57),Z3665⟩,⟨(R u70 Z676 70),(R u100 Z1833 100),Z2736,Z3885⟩,⟨(R Z948 u91 91),Z2040,Z2856,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4155 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1312,Z2360,Z3333⟩,⟨Z468,Z1640,(R (R Z2567 u52 52) u58 58),Z3733⟩,⟨(R u71 Z730 71),Z1879,Z2770,Z3926⟩,⟨Z1035,(R u121 Z2102 121),Z2907,(R Z4028 u12 12)⟩⟩,⟨⟨(R u70 Z278 70),Z1460,(R u48 Z2386 48),Z3390⟩,⟨Z575,Z1687,Z2639,Z3787⟩,⟨(R u65 Z821 65),(R u6 Z1924 6),Z2796,(R Z3945 u20 20)⟩,⟨(R u70 Z1093 70),(R Z2167 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4049 u26 26)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1497 32),Z2427,Z3579⟩,⟨Z622,Z1763,Z2684,Z3854⟩,⟨Z882,(R u7 Z1977 7),Z2836,Z3971⟩,⟨(R u71 Z1142 71),(R u100 Z2251 100),(R (R Z3209 u122 122) u125 125),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1216,Z2307,(R (R Z3313 u96 96) u112 112)⟩,⟨Z417,(R u27 Z1553 27),(R u121 Z2523 121),Z3690⟩,⟨Z686,(R u100 Z1839 100),Z2745,(R Z3903 u12 12)⟩,⟨Z983,Z2064,(R (R Z2880 u52 52) u64 64),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4159 u53 53) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1320 u122 122),Z2365,Z3341⟩,⟨(R u27 Z493 27),(R u1 Z1650 1),Z2583,Z3756⟩,⟨(R u48 (R u32 Z749 32) 48),Z1884,Z2781,(R Z3930 u53 53)⟩,⟨Z1043,(R u121 Z2109 121),Z2911,(R (R Z4032 u20 20) u26 26)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1468,(R u48 Z2392 48),Z3425⟩,⟨(R Z579 u92 92),(R Z1716 u36 36),(R Z2645 u123 123),Z3816⟩,⟨(R u65 Z832 65),(R u70 Z1941 70),Z2802,Z3951⟩,⟨(R u70 Z1100 70),(R (R Z2191 u44 44) u59 59),Z3158,(R Z4056 u26 26)⟩⟩,⟨⟨Z368,Z1516,(R Z2432 u112 112),Z3596⟩,⟨(R Z631 u69 69),(R u100 Z1774 100),Z2688,Z3873⟩,⟨Z892,(R u71 Z1994 71),Z2840,Z3975⟩,⟨(R u71 Z1150 71),Z2259,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4147,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1234 57),Z2315,Z3317⟩,⟨Z451,(R (R Z1582 u91 91) u96 96),(R u121 Z2531 121),Z3710⟩,⟨(R u7 Z706 7),(R u100 Z1846 100),(R Z2751 u125 125),(R Z3907 u26 26)⟩,⟨(R Z1001 u92 92),(R u57 Z2074 57),Z2886,(R (R Z4016 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4164,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1428,(R Z2377 u112 112),Z3376⟩,⟨Z507,(R u65 Z1670 65),(R Z2592 u122 122),Z3762⟩,⟨(R (R Z791 u96 96) u112 112),Z1892,Z2785,(R Z3934 u60 60)⟩,⟨(R Z1053 u69 69),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4039 u20 20)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1478 u125 125),Z2399,Z3481⟩,⟨(R Z602 u5 5),Z1725,(R u100 Z2676 100),Z3828⟩,⟨Z845,(R u70 Z1950 70),Z2811,Z3961⟩,⟨Z1110,(R Z2196 u59 59),(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R Z4060 u26 26) u60 60)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1528 u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3620⟩,⟨(R u6 Z647 6),(R u100 Z1780 100),(R u100 Z2692 100),Z3877⟩,⟨Z911,(R u71 Z2002 71),Z2845,(R Z3979 u12 12)⟩,⟨(R u71 Z1156 71),(R u100 Z2269 100),Z3246,(R Z4118 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1190,(R (R Z2299 u46 46) u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z402 65),Z1534,(R u57 Z2496 57),Z3651⟩,⟨(R u70 Z670 70),Z1798,Z2730,Z3882⟩,⟨Z931,(R u48 Z2019 48),Z2853,(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4152,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1260 121),(R Z2326 u125 125),Z3327⟩,⟨Z460,(R u32 Z1590 32),(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨(R u71 Z726 71),(R u100 Z1851 100),Z2766,Z3920⟩,⟨(R (R Z1028 u5 5) u53 53),(R u121 Z2096 121),Z2899,(R Z4025 u12 12)⟩⟩,⟨⟨(R u70 Z275 70),Z1456,(R u48 Z2383 48),Z3385⟩,⟨(R Z526 u91 91),(R u65 Z1682 65),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨(R u1 Z806 1),(R u6 Z1909 6),Z2791,Z3942⟩,⟨(R u70 Z1086 70),Z2161,Z3095,(R (R Z4045 u20 20) u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1484 32),Z2422,Z3540⟩,⟨Z616,Z1744,(R u100 Z2681 100),Z3837⟩,⟨Z876,(R u7 Z1971 7),Z2833,Z3968⟩,⟨(R u7 Z1130 7),(R Z2220 u123 123),(R (R Z3205 u122 122) u125 125),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1213 u96 96),Z2303,Z3292⟩,⟨(R u65 Z409 65),(R u32 Z1543 32),(R u121 Z2516 121),Z3666⟩,⟨(R u70 Z677 70),(R u100 Z1834 100),Z2738,Z3896⟩,⟨(R Z949 u91 91),(R u100 Z2043 100),Z2857,Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4156,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1317 u92 92) u122 122),Z2361,Z3335⟩,⟨Z469,(R u1 Z1644 1),Z2570,Z3735⟩,⟨(R u71 Z732 71),Z1880,Z2771,Z3927⟩,⟨Z1037,(R u121 Z2104 121),Z2908,(R (R Z4029 u12 12) u60 60)⟩⟩,⟨⟨(R u70 Z279 70),Z1462,(R u48 Z2388 48),Z3412⟩,⟨(R Z576 u92 92),Z1693,(R Z2641 u123 123),Z3789⟩,⟨(R u65 Z824 65),(R u70 Z1935 70),Z2797,(R Z3946 u20 20)⟩,⟨(R u70 Z1095 70),(R Z2168 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4052 u26 26)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1512,(R Z2429 u112 112),Z3589⟩,⟨Z625,(R Z1768 u36 36),(R u100 Z2685 100),Z3861⟩,⟨Z884,(R u7 Z1978 7),Z2837,Z3972⟩,⟨(R u71 Z1144 71),Z2252,Z3211,(R Z4087 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4133,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u27 Z1229 27) 57),Z2309,(R (R Z3314 u96 96) u112 112)⟩,⟨Z421,Z1575,(R u121 Z2525 121),Z3696⟩,⟨(R u7 Z697 7),(R u100 Z1840 100),(R Z2747 u125 125),(R Z3904 u12 12)⟩,⟨Z989,(R u57 Z2067 57),(R (R Z2881 u52 52) u64 64),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4160 u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1321 u92 92) u122 122),Z2372,Z3372⟩,⟨(R Z496 u12 12),(R u1 Z1653 1),(R Z2588 u122 122),Z3758⟩,⟨(R u48 (R u32 Z755 32) 48),Z1886,Z2782,Z3931⟩,⟨Z1045,Z2112,(R u57 Z2926 57),(R Z4034 u20 20)⟩⟩,⟨⟨(R u71 Z301 71),Z1471,Z2393,Z3443⟩,⟨Z580,(R u100 Z1721 100),(R Z2646 u123 123),Z3823⟩,⟨(R u65 Z835 65),(R u70 Z1944 70),Z2803,Z3958⟩,⟨(R u70 Z1102 70),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z4057 u26 26)⟩⟩,⟨⟨(R u1 Z370 1),Z1517,(R Z2433 u112 112),Z3613⟩,⟨Z633,(R u100 Z1775 100),(R u100 Z2689 100),Z3874⟩,⟨Z894,(R u71 Z1997 71),Z2841,Z3976⟩,⟨(R u71 Z1152 71),(R u100 Z2263 100),(R (R Z3235 u61 61) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4148 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1235 57),Z2317,Z3318⟩,⟨Z453,(R (R Z1583 u91 91) u96 96),(R u121 Z2532 121),Z3712⟩,⟨(R u71 Z717 71),(R u100 Z1847 100),(R Z2752 u125 125),(R Z3908 u26 26)⟩,⟨(R Z1002 u92 92),(R u57 Z2076 57),Z2887,(R Z4018 u12 12)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4165 u60 60),(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1450 u61 61),(R Z2378 u112 112),Z3378⟩,⟨Z513,(R u65 Z1673 65),(R Z2593 u122 122),Z3763⟩,⟨Z792,Z1895,Z2786,Z3936⟩,⟨(R Z1056 u69 69),(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121),(R Z4041 u20 20)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1479 u125 125),Z2401,Z3491⟩,⟨Z609,Z1727,Z2677,Z3829⟩,⟨Z852,(R u70 Z1951 70),Z2812,Z3962⟩,⟨(R u7 Z1116 7),Z2201,(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4061 u26 26)⟩⟩,⟨⟨(R u1 Z385 1),(R Z1529 u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3632⟩,⟨(R u6 Z650 6),Z1783,(R u100 Z2693 100),Z3878⟩,⟨(R u27 Z913 27),(R u71 Z2003 71),Z2846,(R Z3980 u12 12)⟩,⟨Z1158,(R Z2272 u112 112),Z3247,Z4119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
