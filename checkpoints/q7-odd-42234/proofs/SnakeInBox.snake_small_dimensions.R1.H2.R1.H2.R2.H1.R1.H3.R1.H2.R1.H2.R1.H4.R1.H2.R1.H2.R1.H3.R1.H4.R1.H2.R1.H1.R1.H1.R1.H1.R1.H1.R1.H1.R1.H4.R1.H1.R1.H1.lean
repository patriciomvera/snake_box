import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2155707 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1572928) (lf 548883) (lf 548883)) (lf 33538661834773) (lf 51132995625029) (lf 130307430383788)) (node (lf 119307817394325) (lf 139100906021045) (lf 136904298930329) (lf 210015244501054)) (node (lf 106113677893785) (lf 14161633475) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 1044928033423917192) (lf 119860593524939) (lf 128108474425541) (lf 3473789))) (node (node (node (lf 1695903) (lf 126458199326806) (lf 1695903) (lf 1695903)) (lf 991285) (lf 990910679573102740) (lf 139654017433774)) (node (lf 120409073868947) (lf 4362592315) (lf 999920078253867162) (lf 1153061708313116862)) (node (lf 12013854883) (lf 15369674949) (lf 140202699579551) (lf 3424597)) (node (lf 12684992683) (lf 14832738501) (lf 13208364209916567371814) (lf 119856968712216))) (node (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (lf 33539064487979) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 12684894365) (lf 1144019871287689390) (lf 68725718556701) (lf 1157563659344150720)) (node (lf 125906229436579) (lf 127008023109831) (lf 141302345490593) (lf 3375461)) (node (lf 11745452199) (lf 16040730831) (lf 9076870067985174806694) (lf 1376296))) (node (node (node (lf 5838659603) (lf 139654889193596) (lf 5838659603) (lf 5838659603)) (lf 855786745484361882) (lf 136903762043093) (lf 208915598770236)) (node (lf 10671579287) (lf 1153027620231151792) (lf 8265136760400524181660) (lf 3260685)) (node (lf 127005338443943) (lf 15638077577) (lf 6913024067) (lf 3424627)) (node (lf 434227) (lf 6107603027) (lf 1117020816129425576) (lf 105565599039546)))) (node (node (node (node (lf 1597603) (lf 117661971955796) (lf 1597603) (lf 1597603)) (lf 103915996881045) (lf 12544200349672429731860) (lf 8523735143)) (node (lf 972861642219094152) (lf 106115557138589) (lf 12765570287955625001034) (lf 141304358953183)) (node (lf 864779649745649816) (lf 55531042021443) (lf 123710025195679) (lf 3350935)) (node (lf 102816082665643) (lf 6241787981) (lf 130307766132901) (lf 3383707))) (node (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 335897) (lf 52232641372183) (lf 203416228479026)) (node (lf 4093878299) (lf 69823216705583) (lf 1810525) (lf 141304359002305)) (node (lf 8338730055520019054755) (lf 56630687883331) (lf 9371954918371161129118) (lf 3408215)) (node (lf 15906250925) (lf 1695823) (lf 135805726957799) (lf 1245208))) (node (node (node (lf 117108257235091) (lf 136354743648356) (lf 117108257235091) (lf 117108257235091)) (lf 105016045559979) (lf 1777753) (lf 206716307046488)) (node (lf 14832607389) (lf 1581121) (lf 139103322218715) (lf 3219847)) (node (lf 125906229502117) (lf 13356277897) (lf 9445746397716005191888) (lf 3506533)) (node (lf 16040452263) (lf 14966972615) (lf 66527500754985) (lf 102266661453876))) (node (node (lf 118208171548823) (lf 68723570860085) (lf 123709622509721) (lf 141304224653533)) (node (lf 14966579351) (lf 1153027620096835744) (lf 1826911) (lf 3244303)) (node (lf 126455515512999) (lf 1044953874094915720) (lf 15504023779) (lf 3375481)) (node (lf 417827) (lf 5839151171) (lf 1630363545496207402) (lf 125356808634426)))) (node (node (node (node (lf 630813) (lf 126458065109076) (lf 630813) (lf 630813)) (lf 846776247694688404) (lf 121510330785941) (lf 8523735087)) (node (lf 10404224882845128286226) (lf 139100905971885) (lf 122610379350171) (lf 141304358756543)) (node (lf 1008911880453062808) (lf 13758931139) (lf 140202833862863) (lf 3162439)) (node (lf 102266259734699) (lf 7315628109) (lf 1062977070778040484) (lf 3506559))) (node (node (node (lf 10403111059) (lf 1785946) (lf 10403111059) (lf 10403111059)) (lf 4362510361) (lf 12617996332616565440534) (lf 1859795)) (node (lf 4093878293) (lf 106115691405487) (lf 68725718605901) (lf 141304224751841)) (node (lf 55528894308389) (lf 13893165251) (lf 12986944728738600517664) (lf 3440987)) (node (lf 8707709976289488486564) (lf 5302214727) (lf 135805726941351) (lf 98967321215016))) (node (node (node (lf 117110136316053) (lf 136354877866086) (lf 117110136316053) (lf 117110136316053)) (lf 105015911276715) (lf 66526963769431) (lf 1153058410315186392)) (node (lf 4228128799) (lf 106115691323553) (lf 121510733455517) (lf 3416479)) (node (lf 1026919682631049378) (lf 15638143175) (lf 9445746397715736690848) (lf 3457383)) (node (lf 106114751783085) (lf 1712209) (lf 128108608659625) (lf 119858847760436))) (node (node (lf 117658348617879) (lf 68723839311901) (lf 15101272277) (lf 140754468831452)) (node (lf 53328528793625) (lf 6644359235) (lf 53332690001999) (lf 3277077)) (node (lf 92919941079177) (lf 6107537483) (lf 15504007331) (lf 3473785)) (node (lf 12550840499) (lf 14295916739) (lf 7315693613) (lf 138550948364346)))) (node (node (node (node (lf 1679533) (lf 139652204838996) (lf 1679533) (lf 1679533)) (lf 1396149972701069334) (lf 8117540287063797563540) (lf 140203773452463)) (node (lf 120409073885339) (lf 9298023808194401697948) (lf 122610245066907) (lf 140203773386943)) (node (lf 11208532131) (lf 125907840311491) (lf 122610245099679) (lf 3178833)) (node (lf 4094009381) (lf 15906480331) (lf 1892455) (lf 102264782405656))) (node (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 4362412057) (lf 122609976533143) (lf 17114800375)) (node (lf 10537361557) (lf 140200686117023) (lf 53332555767837) (lf 1157564759124410592)) (node (lf 99517145063587) (lf 15503843527) (lf 141302345490649) (lf 3408225)) (node (lf 11879702699) (lf 7449862223) (lf 9076870068535266394278) (lf 117659019165736))) (node (node (node (lf 954862087519248530) (lf 2064508) (lf 954862087519248530) (lf 954862087519248530)) (lf 855787295844221098) (lf 53332287332377) (lf 1153058410315186392)) (node (lf 10805829787) (lf 141300197728433) (lf 139103322218653) (lf 3383707)) (node (lf 6912548903) (lf 15638143173) (lf 827491) (lf 3285391)) (node (lf 105564995961004) (lf 15101206733) (lf 16712016101) (lf 1474612))) (node (node (lf 2214797335) (lf 106115557187741) (lf 14564368537) (lf 1153060608667254972)) (node (lf 53330676293657) (lf 15235326147) (lf 69825498701855) (lf 3277089)) (node (lf 128104447385737) (lf 120410416455883) (lf 13134568226422340206660) (lf 3375485)) (node (lf 12550824083) (lf 14430134419) (lf 139104127590605) (lf 119859653066816))))) (node (node (node (node (node (lf 141841429446674) (lf 136352327729216) (lf 141841429446674) (lf 141841429446674)) (lf 11363464594523139899412) (lf 51132995624981) (lf 138554371571884)) (node (lf 720660063086346376) (lf 139100906021037) (lf 16711884953) (lf 1720444884026638398)) (node (lf 123705863938201) (lf 15235375299) (lf 123710025195735) (lf 3440955)) (node (lf 1044931881915957384) (lf 5167996997) (lf 128108474425509) (lf 3506557))) (node (node (node (lf 1695919) (lf 1753174) (lf 1695919) (lf 1695919)) (lf 532521) (lf 1761367) (lf 811091)) (node (lf 837756402579759250) (lf 69823350956091) (lf 999920078253801626) (lf 1148553160883421374)) (node (lf 15235080355) (lf 125908377247941) (lf 9371954918371161194702) (lf 3473749)) (node (lf 15906218155) (lf 15906480325) (lf 13208337187768711561254) (lf 123155503644696))) (node (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 11584834534455804051498) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 14832378013) (lf 1144019871287689374) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 99517413531813) (lf 1035945575865442498) (lf 123709890961569) (lf 3391845)) (node (lf 12819226795) (lf 13893198023) (lf 1908841) (lf 136350717116456))) (node (node (lf 5838725143) (lf 1548349) (lf 119311441764505) (lf 208915598639164)) (node (lf 12819095707) (lf 1153027620231151776) (lf 9298167940976811344028) (lf 3326221)) (node (lf 127005338427555) (lf 1044953874766020804) (lf 6913024035) (lf 3473779)) (node (lf 3959857203) (lf 5704933443) (lf 7449976875) (lf 116560715481146)))) (node (node (node (node (lf 13020446866) (lf 119860995244116) (lf 13020446866) (lf 13020446866)) (lf 103366241173668) (lf 12544182333624451366932) (lf 7449927759)) (node (lf 972865490711134344) (lf 139101174472885) (lf 12765570287955625000986) (lf 141304358953151)) (node (lf 1008894837821505688) (lf 55531042086981) (lf 123710025162959) (lf 3547567)) (node (lf 102815948431523) (lf 7315529805) (lf 128108474179749) (lf 3408255))) (node (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (lf 991273) (lf 12617996333166656897094) (lf 2023651)) (node (lf 6241361947) (lf 69823216705567) (lf 53332555817045) (lf 141304358969569)) (node (lf 1351717) (lf 56630687948871) (lf 9371954918370892693662) (lf 3424599)) (node (lf 12684992677) (lf 5436465223) (lf 131407277777095) (lf 136349643374616))) (node (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 105016045559963) (lf 53332287348821) (lf 141303956300009)) (node (lf 8117414157133615939732) (lf 106115691421873) (lf 123709890977949) (lf 3227907)) (node (lf 810742502202319010) (lf 14564335815) (lf 8302034753247350751392) (lf 3359079)) (node (lf 16040583343) (lf 16040714439) (lf 66527500738601) (lf 105565196386356))) (node (node (lf 118208171532435) (lf 68723570860077) (lf 16711885015) (lf 141304224653501)) (node (lf 14966841503) (lf 4765294659) (lf 53332690034775) (lf 3260687)) (node (lf 126455515504802) (lf 1044953874766020744) (lf 15369789635) (lf 3408249)) (node (lf 417811) (lf 5839151123) (lf 1630362445313294378) (lf 126456320278586)))) (node (node (node (node (lf 147339658756124) (lf 1736788) (lf 147339658756124) (lf 147339658756124)) (lf 103366241058964) (lf 121510599237829) (lf 69826438291535)) (node (lf 10404368998033204142098) (lf 139100905971869) (lf 121510733439131) (lf 140204310388959)) (node (lf 2885984291) (lf 14295802051) (lf 140202833862815) (lf 3227975)) (node (lf 102266125508770) (lf 14027432139) (lf 1044961022799544484) (lf 3539327))) (node (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 8120705077) (lf 122610110881991) (lf 1859763)) (node (lf 6241361941) (lf 106115691405471) (lf 68725718605853) (lf 141304224751809)) (node (lf 55528894341157) (lf 14430036163) (lf 12986944728738600452128) (lf 3277149)) (node (lf 1433647) (lf 7449731147) (lf 131407143297191) (lf 102265856147496))) (node (node (node (lf 117110136348821) (lf 138553901154406) (lf 117110136348821) (lf 117110136348821)) (lf 105015911276699) (lf 53332287348761) (lf 140754200477928)) (node (lf 6375612447) (lf 141300197744817) (lf 139103053766861) (lf 3449251)) (node (lf 1026919682631073957) (lf 14564253833) (lf 9445746396616225063072) (lf 3506535)) (node (lf 106114751783081) (lf 184723389923404) (lf 16712016103) (lf 123157382692916))) (node (node (lf 117658348609682) (lf 95507501207548606221221916) (lf 136904298930389) (lf 140754468831420)) (node (lf 53330676293663) (lf 13356277955) (lf 69825498701911) (lf 3244315)) (node (lf 128104447402149) (lf 6107521091) (lf 1035953273856082082) (lf 3506553)) (node (lf 12148170915) (lf 14295916691) (lf 8389501005) (lf 139650460008506)))) (node (node (node (node (lf 13691617436) (lf 119861129461846) (lf 13691617436) (lf 13691617436)) (lf 532533) (lf 990910679573217428) (lf 139654017630414)) (node (lf 102815008776339) (lf 9298023808194401632412) (lf 122610245001371) (lf 1153061708850118878)) (node (lf 11476967587) (lf 125908377182403) (lf 140202699612367) (lf 3342673)) (node (lf 7315365933) (lf 14027432133) (lf 61029808365639) (lf 105563317338136))) (node (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120705065) (lf 135804116066455) (lf 16712130791)) (node (lf 12684861595) (lf 140200551866543) (lf 68725987057741) (lf 1157564759124410560)) (node (lf 125905424130211) (lf 15503909063) (lf 123710025179297) (lf 3440993)) (node (lf 11879702695) (lf 14027448523) (lf 8781695141208057757862) (lf 123156577386536))) (node (node (node (lf 954862087519273109) (lf 2080894) (lf 954862087519273109) (lf 954862087519273109)) (lf 855787295844221082) (lf 66526426865689) (lf 140754200363224)) (node (lf 10805829783) (lf 141300197728417) (lf 139103053717709) (lf 3178765)) (node (lf 6912532515) (lf 14564237449) (lf 6778806339) (lf 3482023)) (node (lf 105564995961000) (lf 123159329751244) (lf 136904835899561) (lf 136351522422836))) (node (node (lf 88520954929301) (lf 139101174472891) (lf 136903762026649) (lf 2089087)) (node (lf 10625612834976808796184) (lf 13624729795) (lf 69825364451415) (lf 3227941)) (node (lf 792726454291169416) (lf 120410282221763) (lf 13134568226422340206628) (lf 3391869)) (node (lf 837768498751226002) (lf 14698569923) (lf 139104127590573) (lf 123158187999296))))) (node (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 103915996995733) (lf 51132995510293) (lf 1135037413527748780)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 9150593986187843240088) (lf 1720444884026638398)) (node (lf 123708011454621) (lf 8338874188302428700867) (lf 123710025195727) (lf 3522875)) (node (lf 1044931881915941000) (lf 7315497035) (lf 130307497681061) (lf 3539325))) (node (node (node (lf 13825851550) (lf 136353804124246) (lf 13825851550) (lf 13825851550)) (lf 532505) (lf 52232775721043) (lf 811059)) (node (lf 981871590655615122) (lf 8523358271) (lf 990912328639266970) (lf 141304359002361)) (node (lf 12013887651) (lf 1026937276964839618) (lf 8265145767599913156766) (lf 3490133)) (node (lf 11879686309) (lf 15906611405) (lf 13208364209366475784230) (lf 125354526933016))) (node (node (node (lf 10182836931263069331474) (lf 126459138850916) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11584834534455804051482) (lf 9076798002144061472918) (lf 1144050661371723990)) (node (lf 12684861589) (lf 1144019871287591070) (lf 123709890978005) (lf 3187075)) (node (lf 125905692598437) (lf 14564253893) (lf 141302345474257) (lf 3424613)) (node (lf 16040452267) (lf 14966972619) (lf 66527500755045) (lf 138549740404776))) (node (node (lf 87421443301523) (lf 35738222026805) (lf 15101272279) (lf 1711436585126035516)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 9298167940976811278492) (lf 3162383)) (node (lf 95668787273890) (lf 972891882010476680) (lf 811075) (lf 3506547)) (node (lf 3557187619) (lf 5704933395) (lf 7315677227) (lf 117660227125306)))) (node (node (node (node (lf 11342651529) (lf 123159530176596) (lf 11342651529) (lf 11342651529)) (lf 103366241173652) (lf 12544200348022960848916) (lf 7449927727)) (node (lf 972865490711117960) (lf 139101174472877) (lf 122610379350227) (lf 141304358887647)) (node (lf 1008911880453079196) (lf 1459212463857246274) (lf 140202833862871) (lf 3178821)) (node (lf 102816082649251) (lf 6241755205) (lf 130307497435301) (lf 3441023))) (node (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (lf 991257) (lf 12617996333166656897046) (lf 2023635)) (node (lf 2214830101) (lf 8523341871) (lf 68725987057755) (lf 141304358969537)) (node (lf 55528088969251) (lf 1468220762757849154) (lf 1843297) (lf 3490135)) (node (lf 15906218149) (lf 6376005711) (lf 131407277777063) (lf 138548666662936))) (node (node (node (lf 99516339658901) (lf 139653278580836) (lf 99516339658901) (lf 99516339658901)) (lf 103916399648923) (lf 66526426882133) (lf 141303956299993)) (node (lf 1302559) (lf 106115691421857) (lf 121510733455565) (lf 3326211)) (node (lf 1026915284316102818) (lf 15638077639) (lf 9445746397716005191840) (lf 3408231)) (node (lf 8781505959783715651750) (lf 16040845519) (lf 136904835916005) (lf 116560312827956))) (node (node (lf 86871620378770) (lf 68723839311925) (lf 14564384921) (lf 141304224522429)) (node (lf 8191210140627843104918) (lf 5033730115) (lf 69825498701915) (lf 3326223)) (node (lf 1384489) (lf 1044953874766004360) (lf 15369789603) (lf 3424633)) (node (lf 3959840803) (lf 14430150867) (lf 1941613) (lf 1523770)))) (node (node (node (node (lf 1417373) (lf 136353669906516) (lf 1417373) (lf 1417373)) (lf 4228276247) (lf 121510330671253) (lf 69826438291503)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 121510733373595) (lf 140204310388927)) (node (lf 3422855203) (lf 15369543875) (lf 122610245099727) (lf 3342663)) (node (lf 102266259726498) (lf 13758980293) (lf 1062975421309026468) (lf 92369177608216))) (node (node (node (lf 14161207443) (lf 138553095848026) (lf 14161207443) (lf 14161207443)) (lf 8120606761) (lf 135804250415255) (lf 1728691)) (node (lf 6241624093) (lf 140200686117051) (lf 53332555767885) (lf 141304224555201)) (node (lf 10773132750418941878306) (lf 15503777987) (lf 12986944728738332016672) (lf 3342687)) (node (lf 4228243495) (lf 6375989319) (lf 135805189808295) (lf 105564391079976))) (node (node (node (lf 810733705035423890) (lf 139653412798566) (lf 810733705035423890) (lf 810733705035423890)) (lf 105015911211163) (lf 66526426882073) (lf 140754200477912)) (node (lf 2080595991) (lf 141300197744801) (lf 139103053766813) (lf 3482023)) (node (lf 1368103) (lf 15637995657) (lf 1859683) (lf 3391851)) (node (lf 106114751766697) (lf 14027448525) (lf 136904835915945) (lf 125356405981236))) (node (node (lf 1253401) (lf 106115557187765) (lf 123709622493337) (lf 140754468700348)) (node (lf 53328528777241) (lf 13624713411) (lf 53332690001951) (lf 3277083)) (node (lf 128104984289447) (lf 12175256455500821782594) (lf 1876069) (lf 3187075)) (node (lf 12148170899) (lf 14698602707) (lf 68726792429645) (lf 116561118134336)))) (node (node (node (node (lf 148439304618014) (lf 123159664394326) (lf 148439304618014) (lf 148439304618014)) (lf 434217) (lf 972894631594852500) (lf 139654017630382)) (node (lf 120407194820755) (lf 9298023808193998979228) (lf 120410684874907) (lf 1153061708850118846)) (node (lf 15235063971) (lf 14295867589) (lf 140202699612319) (lf 3375445)) (node (lf 11879686315) (lf 14832771277) (lf 56631493189671) (lf 116558433779736))) (node (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (lf 8120705049) (lf 9076798002144061571270) (lf 16712130775)) (node (lf 14832345243) (lf 140200551866527) (lf 68725987057693) (lf 1157564759124213952)) (node (lf 99517413499043) (lf 127007486173379) (lf 141302345490641) (lf 3490145)) (node (lf 12819243183) (lf 14027448519) (lf 9076843046387410583718) (lf 125355600674856))) (node (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 855787295844155546) (lf 66526963769369) (lf 2072701)) (node (lf 12819112095) (lf 141300197630113) (lf 139103053717661) (lf 3195149)) (node (lf 96218610196643) (lf 15637979273) (lf 6778806307) (lf 3359091)) (node (lf 105564995944616) (lf 1728595) (lf 15638241449) (lf 138550545711156))) (node (node (lf 119307280507029) (lf 103916399665325) (lf 16711950553) (lf 210015244632158)) (node (lf 106113677910169) (lf 14161600707) (lf 69825364418639) (lf 3424565)) (node (lf 1044931881915957412) (lf 120410416439491) (lf 13134550210374361710628) (lf 3416479)) (node (lf 1482805) (lf 14698569875) (lf 138554371768524) (lf 125357211287616))))) (node (node (node (node (node (lf 1597587) (lf 139650862661696) (lf 1597587) (lf 1597587)) (lf 99517816152213) (lf 12544200349672429731908) (lf 1957999)) (node (lf 972865490711134356) (lf 106115557138605) (lf 1794139) (lf 141304358953199)) (node (lf 123708011454617) (lf 1613893) (lf 140202833862875) (lf 3277117)) (node (lf 1400875) (lf 5436448837) (lf 130307766132933) (lf 3359103))) (node (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 991297) (lf 52232775721031) (lf 679987)) (node (lf 981886983818403986) (lf 8523341883) (lf 999919527894007962) (lf 141304359002337)) (node (lf 15235113123) (lf 1630279) (lf 9371954918371161194654) (lf 3359063)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 128108608643239) (lf 126454038577176))) (node (node (node (lf 99516071190675) (lf 1867876) (lf 99516071190675) (lf 99516071190675)) (lf 105016045559987) (lf 9076798001593970114710) (lf 2039929)) (node (lf 14832345237) (lf 1144019321196232862) (lf 123709890977997) (lf 3195139)) (node (lf 125906229469349) (lf 15637995717) (lf 141302345375905) (lf 3457381)) (node (lf 12819226791) (lf 16040714443) (lf 57731273498665) (lf 139649252048936))) (node (node (lf 118207768879251) (lf 68723839311931) (lf 136904298930391) (lf 1711436585126035516)) (node (lf 12819095703) (lf 1153027620231053472) (lf 9298167940976408625308) (lf 3211535)) (node (lf 126455112851618) (lf 1044949476048404616) (lf 811043) (lf 3252619)) (node (lf 483379) (lf 6107619411) (lf 1630363545496207434) (lf 123157785346106)))) (node (node (node (node (lf 11275534473) (lf 125358553464916) (lf 11275534473) (lf 11275534473)) (lf 99517749035156) (lf 12544200349672429617172) (lf 8523735119)) (node (lf 1269787) (lf 139101174472861) (lf 122610379350219) (lf 141304358887615)) (node (lf 1008911880453079192) (lf 1459221259950268482) (lf 123710025162911) (lf 3342661)) (node (lf 95669055742114) (lf 7315497029) (lf 1062977070778040516) (lf 3473791))) (node (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (lf 4362510377) (lf 12617969311018801217558) (lf 2023603)) (node (lf 4093911069) (lf 8523341855) (lf 68725718605909) (lf 141304358772929)) (node (lf 55528357437477) (lf 1468229558850871362) (lf 12986944728738600517712) (lf 3391835)) (node (lf 15906349229) (lf 7449747535) (lf 135805324288167) (lf 139648178307096))) (node (node (node (lf 117108525703317) (lf 1884262) (lf 117108525703317) (lf 117108525703317)) (lf 103916399583387) (lf 48934106603545) (lf 141303956185305)) (node (lf 2214846487) (lf 141300197744829) (lf 139103053766869) (lf 3350935)) (node (lf 1026919682362613922) (lf 14027382921) (lf 9445746397716005126304) (lf 3424615)) (node (lf 97318524526761) (lf 8781650092566125297862) (lf 15638257893) (lf 117659824472116))) (node (node (lf 117657945956498) (lf 68723839311917) (lf 136903762043033) (lf 139104127525053)) (node (lf 1318945) (lf 5033746499) (lf 53332690034719) (lf 3178773)) (node (lf 97318121824421) (lf 1663051) (lf 15504007363) (lf 3449251)) (node (lf 3959840787) (lf 14698586323) (lf 8389501029) (lf 136351925076026)))) (node (node (node (node (lf 1679517) (lf 138552693194836) (lf 1679517) (lf 1679517)) (lf 3422871575) (lf 990910679573217476) (lf 140203773452495)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 122610245066955) (lf 140204310257855)) (node (lf 6644129827) (lf 117111747289283) (lf 140202699612375) (lf 3162443)) (node (lf 7315234859) (lf 14832738507) (lf 1062977070777794724) (lf 98966247473176))) (node (node (node (lf 12013756563) (lf 139652607492186) (lf 12013756563) (lf 12013756563)) (lf 8120606745) (lf 135804653068487) (lf 135255098540210)) (node (lf 10805813403) (lf 140200686117039) (lf 68725987057749) (lf 141303956119745)) (node (lf 95119098552483) (lf 14430101703) (lf 12986944727638820388896) (lf 3375457)) (node (lf 7449600047) (lf 7449731143) (lf 9076870068535266394310) (lf 116559507521576))) (node (node (node (lf 954848893111279762) (lf 2031736) (lf 954848893111279762) (lf 954848893111279762)) (lf 7010609527555859234970) (lf 66526963769429) (lf 136905708339416)) (node (lf 6375858207) (lf 106115557105825) (lf 139103322218701) (lf 3514795)) (node (lf 56628003282983) (lf 15638077637) (lf 6913040483) (lf 3457387)) (node (lf 97318457409704) (lf 15101206735) (lf 15638257833) (lf 126455917625396))) (node (node (lf 18143619768341) (lf 106115557187757) (lf 16711885013) (lf 139104060407996)) (node (lf 53330676293661) (lf 14161584323) (lf 69825498701903) (lf 3178785)) (node (lf 128104984289445) (lf 113813212455107) (lf 59930162520133) (lf 3219847)) (node (lf 12550824099) (lf 14430134467) (lf 68726792429613) (lf 117660629778496)))) (node (node (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 434201) (lf 990909030104334484) (lf 131407076245678)) (node (lf 120409073901723) (lf 1564735) (lf 999920078253867210) (lf 1153061708849987774)) (node (lf 11476983971) (lf 15369609413) (lf 140202699579599) (lf 3391829)) (node (lf 11611234469) (lf 15906513101) (lf 13208364209916567371846) (lf 117657945423896))) (node (node (node (lf 46732801122323) (lf 136354475212896) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 10805813397) (lf 864796144299262110) (lf 68725718556749) (lf 1157564758855778496)) (node (lf 125905692565667) (lf 127008023044291) (lf 123710025113761) (lf 3514795)) (node (lf 16040468655) (lf 14966989007) (lf 9076870068535266164902) (lf 126455112319016))) (node (node (node (lf 5838675991) (lf 139654620758136) (lf 5838675991) (lf 5838675991)) (lf 846779546229620890) (lf 14564384981) (lf 208915598770268)) (node (lf 14966595743) (lf 869299194305052832) (lf 9298167940976811344076) (lf 3244301)) (node (lf 127004935774371) (lf 15638143185) (lf 843875) (lf 3391859)) (node (lf 1466419) (lf 5839167571) (lf 16712016041) (lf 139650057355316))) (node (node (lf 119307817394327) (lf 103916399665309) (lf 15101272217) (lf 210015244632126)) (node (lf 123708011454623) (lf 15235342531) (lf 69825364418591) (lf 3424567)) (node (lf 8560081976655523119240) (lf 113263389532354) (lf 13134568226422339960868) (lf 3441021)) (node (lf 4094074931) (lf 1744981) (lf 138554371768492) (lf 126456722931776))))))
set_option maxRecDepth 524288 in
private def p2155707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f2509c5170d45284611087cc941f0fd431b4a0d81b202dc0854a0b8bb6194a4dbc3e7101517fe18f858e8bfb17f400c85fe807300e44db4775940e19da388c7750e2128260f382a70489281e00b80150c01281624f81af0176229c00d48b3867216f2161c0e701d622ca160c2c3003e0b02483c77f0e7612f433180af0a6113fe15784ff0d011d3e483874e89bb137426d801a9407005c00c82949403112c4c649ff841e082c06280568ebf1d7c314496f87da118420d43018942128c180837e8e3f25bc38f89888dcb1dd437249fd85ea0dfa4fdc6290e3e10aa4fcc6a30d360ad43604747880e1d1c2be49f78d4a18e434d47218ede1c823a2c76f0e8927d6356865493c7117c4f149f38abe182443e49f1809608324f7c14702f527b601b80a293d7001c018897e919f233c33e49e983f618da461c6290cfa230c3b049e7935619f24f2c5d30cad278e1f68643110527863248941080d277e320843c93bb0fb421e49db8ad2051c2e8859293b30a8c33f49d78c821a6a4eac5590af51ba6374801c93a71db432449d1921614c239ec73f0e79273e189841c939b063c12e49cb866a0c124e4c007014225fa4e3c2690cc51cde3c48736938b22ec3bc49c383e2096a4e0c1f7031d26fe49a8662937b197c4ddc9350cf926e63bd87388e97012c10846d98ed21b643a5887c936f269431b49b588de19524d9c4570c91236e31e88da936317b42bc49af8676174c235836a935b11644cc46ff8ede1bfa4d5c78d13531dbc3a749a78bb2194a3aec6d90eba18a24d2c005000e15ca38fc7290efa1d7a368c6d10e3d268e17f82f906cd26861838364933f098c33149299252261a4c8c44f1321267602f80f9085a1c9e39386d90e6e14c24cdc44b07be26424ccc0f90a61265e3c48768932b0c9c1b24993889e0f7c4c449918082261c4c7c71d00be1b64393842c931b0f7c203498b87fa028a4c4c05f0859261e1ef840881e303c429a4985929e15ea4c1c4c90ce926062e1836692ff0dfc25348cb8c82232a4bec6090b3d25ee279867c8ccb0f7c25b8409122e19924bcc97110f721ec3a249778b8a19224bac6090b4125ce25b865e92e317bc330496f83ce18a24b6c6a50ce11b7636e801c92d7017c21748f9808223e24b4c1550b4121f60ac85a08db71b6c009476d90fa1db24b3c3df0d8b010420446c38d8a1b0a4b2c5ef0cbd258e136866286e30dcc1b8888c8e2f1dd438b429985ea0e5419242978532005414b496187de12823c3c6d90f0e221a4afc03300d91c96147872489af257c26b85f90ce1257e47886710ce613643924605874a006c26c860492bb0e841924959851a17e42fd895892b715a42c949599126006c4abc28f0ce90a363388673051a224e26a889292ab041c0454953851608324a8c3390b6d253e44f86488da31b4439c8530929b1dac324494b82ba06024a4c5ed0b1d251e006808a928b13ac2984943854e24424a0c8d70ed524fe0d5801a927b0034044493b854a19fa49cc46f0cad24de32f8935919a1de2499c5d90cad24c6279892f854a1a02496c8c508551cae3b7872a9257120c32d4929912e10aa3c4c7890e4d249e2418654924b120c32b43af8356083a1d6c3ad075d1cd60f8827504151bb639a86cf803a1b3c376492384d20912490c71f0efa1ce248fc0a104c1247614586749237184c33e4919919a1d0248bc87b0e4124562ab85a29227157c2d0491189e61a02487c6170d35243619d85b69217233439b4909838e009244ac8950f0d0ebe1d7867c8e871df43a14907918619fa482c6090b49240e18e84168da71b4c3b649018c1219f21dbc42b076e19f247fc28104b523f6104859491f711f432a48f987be102a47bc2670cc523d62ec865091e70c5c20b48f18bf6006a477c333088523b62ea865291d7177c46d48e98ed61dee3be877a91cf177c46a48e5856a2222471c5df0cad238628c844691bb0fbc46e48df8bbe194a46ec4c50941236e23586588e4b0a3400d46d78dae1c9246cc6b30ca91d1e3a3875b0e45235e3be871e91ab18f4469c46b0cad23460a3817c919f1da4466c7890f0d232e28b8446919312b433148c78d5219c21dcc32b08560ee42cf48c58e56230e3b7878c91830cec2de47138ece1c4a45fc6090cfd22f6145867291771e243a548b98742006a45bc5570af522d6143801a914f0e5c45348b387da118422048b1879622a2457c15f0baa16f2456c63b0c6d22ae2ac85ef0bcd22a60e58024914f0e6433848a58c6a093425048a383120972450c2bd0576009244fc7430efa1daa3a8c75b0ea11b1e3638002913b00f4204489b8c820af429086a29133028425046d58daa1d1a44bc727112b1b6438e489389a6006a448c1f7111f07e400546e78c721a9434f46dd8dce1b2600986c90db91b0e3618002911b000c00986c30eea1b6a445c7270db21da4324488983e209d412d4887854e19fa442c26d0cc1220e19d843c91030cc43bbc37d06091b1e00e86c70eee1b9a43fc6e7003921f632f887b8da61dfa43cc3f707f2002a43bc15f0b7921d609c820e90e7014420e4871844e2002435c86910d608ac11381470f6921be224886310db0c8420b486b841621a611082270f95219e42b88470b8a213a432c81f08a220e2431c86310ca2024228880c90cb115c226881c90c72054412844b107d) (q (ReplayFast.packedGroup 6 0x21fa599ca8f11692cc62c4858b074d2bd61f0848a8e07113457a40ab8156130a2f1c7030f1a178a597c7050f0918a636b862895b30f7c3db4957835e0a52376c6b70ca914061f784c508351366376850089af135c26c89568a1f143c28580248dc31b5437048f18bf223c2441c0130e35119623288828f632b643d844bb8976271a059c0f7016614c2596c3ed08be105a595c3ef099e106a594c48312652c9e2ec8590964b12dc4094b2387d210aa4dcc9c7137214ba590c3df0855279624189e4963f0bc41974b1d88d6220a58dc2a30d011d6631d87588df32bbc25246f794fe129207dc6f9093d004637286f70e3203ec00883d296330f7c4614b178ab221222b2c5650e592c5630488528df30394252401d81f6007437c4b1393fa129236ec0b9005a0152155c0b9005a028c135c2f5072a00841bf419784d619840cb824285531a0415482ab0cc6197c2978aff04d60e2c36e4b1188a220a251fc4b7147d035615384ad09da271c049c9350d0100a606a802901251cce2ab85c70af9130e26186cd0e652aa61e9853489771e0c39e8530875b1b2443f84f715fe0eb425d8aa90a690fae1f5802908592c3e18d84168bc7090c2f1867e807f0f9401f8408876f13f41db492d89fa24b448d4aff89ee2bfa586cafd0fb12bb626786710cea0fbc5768a04961718ec2e04b098cea19cc2fd8892960f13cc57a4b05845e1fea47ac48311e92c0e1ef8828960318244284aff875a14ba57ec21d0f812bee2358ab095f3233453c4af789aa255a4dac63d13692bd61ef842c95e70f7c3714af1826215fa576c28f0e4a229c1d184a515da107a502c6750ce228142504aef878a27f23c9c79304892bb60168a7e95d70fbc267847708351e4e382879295d31c84183840a896b12e425a86c895cf11ac32a46c588b21b12572c5930b1e06b40a54ae38e2e1b6a570c67d15bf18244274abb88960f7c3c687910e421cac55d86e295bb0f9c4614adb8192138256cc2230f951ed610e87b495af18ec3294ad582b22412461c55f0c12230a569c4770cb52b462b485cd0c7616da567c2350f892b363ec821d15321f0a565c7b9043a1f3a564cac314e52b1e1178806958b26243d74911854e2444561c78d1583079c3714abf88f61952416c81f09d620b255ec8490f7a08d43ea4abb8e7a10ac388852e9573157c4224003861e000c387471185e20eac2048407007e0e1c3884ab783ce1cb255ac7bb043a1f4a559c1e30e592ac631d8654955f18e434f4aad8fba08743e2455d885610b42ae80d50e5a02440f28aa78d961bca2aec5570aba2a9a388c30f0e1a1c443618563065d2aae396878a954b229c18283a3074219c22adc55d0ab6155c4c3803f15492aa607d86cd0df12a9e1d88aa5865e000c38a4aa38c76174c3294aa18abe1cb254fc80d101613ac4044a9d90be1f1c11a87de95372a6c11d82330f612a6e3da82350f952a6611582210f6120de41b8a99105613ec40e4a9989da13cc40d4837908620a42758836952f147c2908024952b0efc1e4836a9527002c17f844295231eec22887b8951f014c144820c951b08b411587949517037c0854a89838a07240944a8782c61702542c3c9078a0c12541c0e900e12a061e4834292eb157c4ba4a7994e629e253eca7d0bde213253fc0e5014529f653b884c94f715642f7857894f324bc3f04a778ab215e253ac5ef108d29ce153868094e3007c295452783e618da291c5270042148a537c31306c91d963b7876494db03a40394a6b8ade16da534c1f30c6e04741054a67841a084c0f9814c94cb088c11287948edf1dbc40e84550f4522be20e80c7082d1df60fa83f30c6d1dbe228845d0f3d1d8600281f50ec11d9e2dc83510b811d9641f882508a61eaa3b1c7d30f9e11443ed472f82361cba3b0c04b0ebf083c10681ab02991d6623b89e48e7f11dc499472f833e052a097c12f116d1996225866489af1ad426b47098c7622ba009c7090025000e3848002803b1d6400e46cd8eb21b32365c7670d951bee3b386fa8dc71dbc371472d8efa1d7a385c77d0e5d1c063be87008e0b1c2c38246eb8e7e1cb2314c7650c511b8e3b086288dc31d8c314401d8dd60072009c6e300251b7e36f80128d9b1b8400940038d9a000a365c6cb000500e601b803893d70ff44f549c987fa2722437c64710dd24162af890491ff07c447f48af8ae222ba531c5d911a928be0cf8a2e858718f41614a358d6628d24fec39513f929862ed865694bf04e40a1818e94bb11544c44a5b8192139c52cc0190539295e13d898294ab050c00d465988fa19623adc9890f391d5e3ad875694a7119421e4a51801a0232486c643121923b631d88ec8dfb1dbc37e47558efa1d52527c0b705c5293631f869c949718e434e4a49863e165a523c0e504b51b96372801c948b068c0c74a438c82143434f4a41855e13e4340409b8136002a51fc4ad101528f63bd87289477155c4074a399022182440c4a37803e063a51ac27b0ce528ce2ef892a924b177c4924a31805a02e402c4a2f82360542516c00d010528ae090811f04b128a600684830115289e256865e944b017c3ce4a23926a1982510c19f04b121de321863110ee21e20adc15b0ac61682475c63d11d510fe316843e943f07c412c4a1d8c7a238a50dc63d0cad28660a38734942f098c1704a158666) (ReplayFast.packedGroup 6 0x13f430a852f120e198c32f887f0712066c3644cb9864221b42c78593115e0e9465bc1ad00352e1e31d8b8693eb18e44fa4cb58c7617542dc48c18bae2302659c13b151132c60fb800a995f18643514c7581c231d2656c0bf021132ae07580e3094132a604c825e994f0cdc21e4ca5801a2fb2651c1070aa132860068484993f21a43ed4c9d801a0d9264dc2b918a1326625b84f308960f7c3c6878b0f221c84395877b0e7a26344c3842b0cbe198c446830b01620cac2fb8882992f197c49a892e992b057c0c04c9388ce10f2648c72d0f161a12647c9bb12c930562258c14991b2ffc645c93516353226304874e990f0bcc4ae4c8583ce1f22641c44b09d614ba640c3df18ff2d5c32f4c7d894e127c05e80a298f70bec1a14c79802a139a63bc01f0c3d31d601880a2989f1a7c627869a98e71f2c638c2250f2d31be10d87fe98cb155c6324c6d8fae1ffc11887a698d71f64634c80104621ea2633c2310f4931962cf85c70f8128fe51f880d095e20aa1a7c349069e0e9a631c39706fd31860c6825898bf316c253849f017a31761ce84e698b70eec1c983da98b30a64253849f017a0e84273493d88b203e436886c4821f043408780bf1279315e0e5861e98ab0d0c629c36906d60e6c1924c51856e0092627c0e7116131360068184952700340c147118392009230ec2310f3d17c63118710826717c4099461b8c562a4a2dfc0b9003516ee2df85ba89c7186c011861c89bf137c00b84e28abb0fac2ae497d8abe25f2549c6311525279631d89e4950f15c45434b3580622cd2625c3c90ba616da4a8c9510049312640b8861160e209a623c27b0ce913c6278842a988b079c5504c43807a0832620c4b7140127fe002814113fd30fe0fb8636987b19041f686369877001402a459b8b3625ea61cc2690cc130de31f8636986b173c2dc4c338b9a18ec32b4c318c721ab455f4c2f8daa1e044b24c2d82360532615c2810ced30a623c841a984f11e420c48cb87ea232a612c47900a22942611c45d12ed308615a869c983f1aa448e4c1d8d520afa60dc609110d06d630a867f036a304a60cc00700a9305e31d85d31735305627983df096e10ac51e865e9827155c2d04c1182a604a2583c44b160d303e2f7855912e215ec131812b04151d3e15285570b8e05643a785a0981b13b4497496992d204a2605c4b711ed2e363958b8c981311dc4714c0787be27822bbc2710982198a187c577061d301602b820c980711f432b43b78f1223341db489987fa2262600c78d0f161c843bd84071293197c183894897ff099c3304bfd85fe0d0a5fdc649113e15f25fcc0a104bd2fde2f7857a9107220c1e94bf5895e197a4e8c0f913a12fce17c832497e302842524aab87ce2aac5d14bef945605922dfc62b0b7d2fb6045808d005601ca554c0130d921c6c43f80d115512fae028841a97d30dac5a4836c97cf0a943414be58502287a5f1c9f30fe52f6e107820b018a2f6a5f0c1f104162f7e13e827f00352f760f9856d041e082c2c88593018a0e8c5edc1af00352f66317825b04c203240d0801a97af003c1b34bd387da2f4a5eac56d0b292f4e230841697a30e94064801a979f07c45a84bcd816e02925e5c3350b792f2615c869e978f1aa430c82b70d392f160f981f500152f0e19a800a9783012c02980a496ab0fbc5aa89609243112c02180f71242261a07bc0f7097214c2591c2eb16452efe06480bd04b92ef627d867c977711e402a4b7996f219225dcc0bb01452ede2af86e2976b051c1094bb3817e0b925d8c0c302152ebe05e80a4975b031c1064bab8c861702446c4f30a5d04be3538670825b22dc097812d11192ac623e8ab09283250420544fd89fa246a5d4c6b905c52e961f38ba4974f0c9c1e88366974b13ec2164ba389f61a025d0c3e709d610b25cfc3cb0d412e7625b898c97371acc32940d3896e198a068c0d101a61a025ccc3c706fd2e5e07f854a972b07ac1f2872c9727113c4c44b91895e198a5c7c3e1095e10225c6c78d12612e2e15d8258971312bc27d809312c52e1e2ea8656931f0c24365496787c2113c4b384fb131d2e16394872b0ef61c2c3c6866304c60eca5a3c159168d2e0e35b8b8188fa196a5bfc1650b81265e1c6865e885f265c21740af815e0f4c29b471387de107a1d9c4ed0d02122c14f808f04b50dd61d982ed85da0dd2197c713065d2df6316869a96f718e446f470780c610b2139c6cd0e0e09ca5adc01f16b52de63ae876896ef0ad413d825896eb06fc0eb4389870e0e244c64b73816a02c44c34b71820e11fc2a64b6f8c5e0ad43578b6d8a0e1a7a2bbc77b0cbe235c3968577080d03d607a853696d7139c24f4b6981d6039412e4b67830206140dd81d896cb1adc32c4b638d6e23ea5b0c44b01f21b444b34b5f8ba616e25aec1cb057e2d6e010861e96b30ad4356869e96af1d743bc455b8756156a5aac3c509492d4e0df82e693ab037c0864133826627525a8c05104191b1e194832b0d8d2d3e1488293003522e6339867105220a4c45c493f8ce619c42c880c9127d2d361f08b4b89561b125a4c2f306852d1e3a685a0968b113c4b34b43900e0a843f94b4184b606841304b3f900e088c3e34b3d9386097c0e18a449677051c2c846e18dc215e21dac6c907692ce6320851f166f185c3514b3581c201b21dac3b501ae))) (q (q (ReplayFast.packedGroup 6 0x359627183ce9ac7162c2b681f700460fd431b84a10c86095455ac1290bba05a21c4c17507122d546b1849b07760d6455a8d5d8a92152c16a8d5c956b05d41c483ef16aa09541258d6309360de404c801b1ae219dc0fb829f060e170c6bc85e11aca04dc0d881d510ae2ad46bdcd5f0fb92ad653a885b104620f42798ab49af3175c2d78acc959f2b3c3ee4d73904a13cc41f4d71804600844f185e1058a04dc0ea81b09ac70e245aa824b0cee0fbc0ba8307093e216414f84e90b8629d455a4b1190862c4442f45af8ae204f42d74ab590b6211c2ac8681123215e2205c82310ae20f42288d70871305d41838299068e0e2431883dd0c5a0fd420584e9093214141e68ab5188719dc338827b0d7d2ad642c88631026008414f8d7303ee0a7c2e185d70b82047c12f8d5704ea1a3c20384b71569102e183817505320024192801906b20e241fa83dd0c620e6c0fb85c31a0e128c6b182550496181c27185d70b5a04a40958153081615242a582d50d75102e42c8863053e208c62187410816233440c897b1019310e53a8c4314fa15fc696c4f31071102e3a486d708150e2624f84a50a2a141412a824b1a5a19dc42c81f70b860e2408e8d76871313a4409886303ee0e240918d778c8a18da1c4ca7503ee0a7c09485550d1e0e244118579131a35d625b883887131b543a287710f021924428885f104a0e2441f4d7390b6213c4238823107a32643404d2d90c6170c696812b1ae1310e431881314ea1a3c205862307be20944c2881e8817310c2054d71908e215c2ac8bfa9a5b15c40fb85af825216bc31b468f8e3a1c8c46686d50d0229f20bac51b1a0e05d42ec851b1a0e05d431c82b503ee1a3c5aa83ef04aa092c04c849f0c6e0de408e85df1a591a3e004851b1a0e05d431c82991ac60d6434786549adf35bc6b8879d08a620326b8c44b089e1e8a6b7c81d101211643cf4d6d909e211c409883d0aae12dc3a34d079ad60de46834d6b8946092c33b417582ea162c2b6851b03ee008c6b5890f0bba05a40948255094612841e38b7c9ad7162c2b6851b056a07dc01186c106b20d5c2e785dd063e152c0b481290492062c00d80bf042232b654d885682eb146c0ba824b09462d5414c41758a360ad401085c3195a243c2f0835d06ae05d41ac85491aca35aa0bac51b03ee2d541f7831d04aa026424f801b078e04dc34d81b10c5605d40944d6b801200141928c59002e0fd4086805900e602146b3c863193e35ac6b38d5f10b9359e53a8d669ad71dac3248d69843e1eaa6b3c77b110b221432f87f5096e1fea6b2c13903ee082a487c63f121d32b628d80090d1e32b46b1c49f07de0c941cd8347079d32b615a86c10a3600841dd829908e214042a58cad00a2358643488569abf08cc4024d5d86f207dc0048d5d0942095412580990cee1aec32585d90bbe18dc08e8d2c9abb0fbc19285d91a0e1aea6adc643088532a65ef8ca89ab3039c07082609aaf071c1624d5581c200c403946e18ab21b826a9c457089a210c281882882af055c30685a096270fbc5aa8b129aa30c441b383930609353e00d88b50889325609c8c949a9b0e8445a4d4b87ce13ac228842a9a432f1431b43f98c66083a035c3f900d6111a231cd2108c62faa6a4c143042502b6056801c99e301446784d4785320d9a684c5691a112cbe5978244851f19d414788f0994f117c6534d45883a22bc02a4d4383a605ea67ac61719e9350619f800a9a7f2a2c17248a9879a03ac4544d3d99d2170269dc289021534e60d281d691d323a447b4b31841e08343af8b31116934de19b843e9a6b07cc0054d338376075a4e0c6b305c20e940d4801b017a2efc12d81b9138134c617082e303aa030c00d442f889a0f7c2178cea888b0134106443f887e1112697c2270ff934b6011801b03b634ae2fe81b0916b0a2445a49dd8c7a11844ee4d29845a089c3cd4d278ce619c426d8b4e9a4b0a2c317820b0ce624740d683a50c01279e09d859292eb18244f389749a4704e41054d2187da0fcc1f8800b0c6a0884116822b0f9e1e7c3dc805110e9347e00783649a3b1ee411c879e9a37079c3ae4d1984421f3a68bc635027a0a441084d158c5a344e30c869c9a23097c07180a49a1f12b41d94d0d8d46173c30f4d0b84f209dc00d4d098b9e2542683c6771a0b0a1459bc283003514463168511166d340e3dc823b0fed34063eb88110f7e30943d34cff8316096267ec20f153130a60248c2899f7212c2e587c499f320fc255883299ef066c1394baf84be09640718bae99eb0ce42dd45c58aae17142bc4cf389a2133400d4cf187da118c20e4cef8c6a0fc41f98ced841e04e40054ceb889a1922599c05116652fde2ac8bf682a306ac0a84ce98ae2339e2b7800a99cb15ac2b6800a99c72d3c3398ce1835a084266fc51b19bb14740124cdb89ba180a5edc1471676164c1d18bda99b3216c152880099af056441d4cd58c5618b465c4cd387f201b2599cb51041e2ccc0d58cd181920a6a441c1af035a084a059c52f0166220a667c4b712c933362e98ccb86ce0d8c241800e999310f4223846d00d9331e1fd801b11260dec24f4cc5844e1ffa661c3c719830fd425388cb093e32fe05e8c74997b00ac0364a4781d6291a65dc62f0c6616f453586158392059227ec6831356304a1c4c78d0e7613cc4bd84b71482) (ReplayFast.packedGroup 6 0x13a46e7c5df1b7d373653a866090f721ec5ff4dcb825605ea6e4c817136621026e3c2210fa9370e40b8ceb104d1bde53e8860853726cc41c4249802e006414d417582ea36e401286f7049215b42c58c1084931bdc0ba82491b72009415d8b13049619dc1f789fd093e13a404c81f7056206f40e1829f060e370c4568dc71572170c42c8a7510b61a043c6878b0e8a1dec2bc86610ffa09b43ea4dc7863a006c09e81b09b8b192c5344dc38dee0924589824b0cee0fbc0ba89fd093e13a404c8db9004a0aec0de81c3053e0c1c2e18dc31b7e0c7400d81370361370e37b8175049236e401282bb1626092c33b83ef13fa127c274809903ee070c14f85c30ae23044095831d0bae006c2d788591532212442f868112322fda37bc1751b721bdc0124db981d6038c6dc4dbb8cc21fa413487d49b47217c11087de8def007c12483ef000a368c589424982ea1bdc124856d0b163044012809f01d636e64fe84a2982307dc0e388a9831a04a233cc2bd0049092637b81f702ea002414f83070b860c9414c801700320e6c1ac835d068e092407588a9004a24240c682bb1b7219e42ef8dc1185636ec6084dc189d236fe55c885b1b6a1a043c687450af236b653a88588cf303ac01281bd05760ac448480051b5a30ac02c867900e602246decd29100608943d5467987ea140c25286bf049619e26ddc6310cee092c2524dad957213a414f85c3162217844098dbb0d021e3436989b319d6208c0bd8503025636b441c4dbb844e201a6dcc18d09d207dc2e185d3150e15c44098643025204ac6d38db78d021e34369882319d6215a6d3c84d10be15646d6424983ee0a7c2e18d6b0946127c04f82550c6218b41fa80251212072c15882bb02522a1c09582490bbe216c55c8da71b6b1ef442288bf1b6726ac4f94da78afa1d044668d6d917e213a124cab90b862c441248bfb10c61aec2a446f7801200146b686310b020c9414c80170dee127a6b6c1751ada162c2ee85d913fa369a6d8cd710d01369e6d38db101d6009448481c3025207cc5664db1894602540128909038604a431a849e9adb05d41a3835d06b200241838325053236a400b8da70032001401280a30396128c6b684a50c5a0fd4543852b1b621bb41604db19b6219dc33886b50bc204e45014db182560a7c2e18daf95722c441248dad89d215f45fd8741119a1a046a9cd5310312c46588885e9b571f1c403823b10bd0926407881f109a09242268b109adb001405184a3004a072c2e182b70d221a5c2838517094a29b4543810d07ba19c46b6805902a602142ef8d669adb04ac2e181390bc2249c42c8d6f1ad9369e6d38da981d6038c2514da7800a009448480a30386129431a81289b4b00845aac023058d0b5605c80a282eb0b541f78175004200145aa8da3814602e46c5c35908352bc653a8c390f662bc43f44d898c7e1704090863685ab05d40118021060e170c6c4856d0b16362c1e183c707760f14593835906ba173c2ee82c71b220b542a486af057d25064a086489b43215c6cfc7c10476200205fc089011602fc02c42d5800a01cc0b482d50c6a07cc2508a310112365268cc3df1a3220926cec81307be208a6cdc55f10210b5615f80050252064400a81a1014612845be82d517da082c6ca4d9990ba365e11587c49b2b218c42b88230c921dac46b8d9299af335c3dd4d9390261f6447c87a89b230fd44ef4d8b82ea00840118d8b058d363e3f283df0fc536361ac83470879362e6c4858b0ada05d40118021000a146c6c2849f014618d400a85cf0bba06446ae4d8982ea008c0108009000a0c9414c8017014636141634d878af2197c6bacd75101d361628d84a29b07008c01082c49af322fc4294b119092214442e88bf123229ea44fc85f10c22c44324889f14f92c066bc867e84932ae41248d7917f62c026bcc6091089358e09e8be096e3217c43088191af2210a1c4c64910a1092633f878d0e8a1b4c2be8649109105d60fb8023071209245aa83ef04aa22b40ba856d0b1613f62ed8d5c82eb07dc1c4824907de22b40ba829f0b862dc427485df09f92dc60fb838904920fbc4568b550496026412a817500460084002829f0b86127c1bc83c3003627741ac835d0bbe106c6b1811d027a18dc02a864b058a2dc46b884fd90b6213c3e088470c12056427e4d8190c2209c27988409a5b34b440f4d7f907613cc4104d7d8f8e08743ef4d7190b6208c279883c9ac7008c01081b103b60b4439a8bed00a922b62b888ac84930e242ec8248958f1ffc3df82390f4d1a3e42d8975109d09261c4817503ee002414f83070b860c9414c801907360d1c2e985df1aca13a428a85050d1e18c46b18859146a30ac33b8153049204a40aa8ac7109e211c30484fc958f1f1c56387de9ac72ae42748d7c9573156455c468f8a0a1454274829f094a09541258d630256054c615885914ea1a3c68386810f1a1d144d4857f1ae1358e27480231ac6155433b88591afb29d414f868f1a0e1a043c68745135215e46b8c84513e61ef26b1c1f71abb05a40944d079afe20a21c4c38906420e242b6817503ee0c1c2e18d070a2a141462185cf1afa0f746bb4d07871215b40ba83070b86341c6b18359068e0d5c2e78d651ae20f746ae8d7d90b2218c6be4d7f9086310440c4d7d9026215c41e8d79896e27826b8c1f71aed)) (q (ReplayFast.packedGroup 6 0xb34317820b00b50a5e14b8817104e381442e42978cc61dfc390840d102a1edc11d87f4824b0e8471384cb0036049431a8dee824b384c14b82bf0d5e154408382d1059a084c0d88195024a33f46b487da852f384c01181c3037a0adc4fe81b1094e0a5c0518037041d389e1d084e710ae031c05e80c91532084431a81f303ea376c2534e2583ea083a711c005025201cc0f98d95810a3652710c26904ce1f2a70fc7e911ee1ff26d3c8b504192dfe45a821296ab2d542748b7f02ea369c26784a9053e0c1c2e18dad10b2197c3bf87790e8a233434086f696ab369c5bf83ef16aa384c1634b5582ea369c262802313fa007c1a383ef09a2104c5bf8b55099e12a41838e210bbe387a710c01f07de385455c85d71c3f129c5868761014538562e18e1696ab383c21f89fd01ce2d52707c43f18ea129a5bfc1751b4e133c20984c509520c1c2e18b7f01d61a4434c86970a360d1c4848e0f0caa385270ec80504461f1270dcdad0cbe1dfc3a285791c331ff411187bc9c2b145c70b4e0f8aaa170455c4b7f9b4e0fbc7098175099e104c26884c5060e0d1c7078e1516fe18e42e982bf0d5a1a6c1e384a70072028a5bfcd910952170c70b85551572185c2eb8b7e9c2f36b442b8e010ed6192443285790daa1e0432f884108a2209a700cdad1c012dfe31f8d8916fd38560128e138042038c4fe84a69c1f05d46d3835d19e6133c26884c507de008c00f81cb038e06f415b89fd094e028c707869b0072174c3604e0f8c7e18e42f08d611c07050c0bd4da782ea0e841838299068e25745f9800707f60d646fe8e030992129c0758e0f1b4e384c5aa852a9c2718f4221863712be0b04708c6b31369369e70780eb058e03ac26488930b86008c0e581c70a562eac2f084e90396071c07580230a562eac55c81bd03860a7c1608725036204ac0a18da70d021e343a2857d1b8e2122707c3fb0012001c34886970ce638365a789e8980f203c60388489c171d2436a86d70ee2192440a898d1049380e0ba83a106ba0d644ae82991c06382c049c85909d212a414f8dad0cbe024c42d4e0b82ea0a644ae80071bfa0fec2534b0195722c02704c817104e2174703c3df1c0b11344f04b018cbe1dfc3bc8745119a1bdc2bc8b009c07001c6fe83fb094e03ac34885170d2e146c283802509ce0adc03980c70186021432a8dbc9c031dec6ffc65f10b137f605e80e3014537a65ef82109bc320046dcc21b0fb135ae1f78d6b094136de35b8db6953b19dc1418285063e006a0bac175153a162c6f08de91b7237ec1e28de69bf722646ec8df69bf31e3436989b29bef22646ed849e9bd3008c0e181bd1baa27f45f884a50016092c04c83191bd10f1601283c517e1341e683886097e30ff45f84df5916a1d2e0fa874a9be7214c4f987c4964b2c943314de5888e10f42378b349bc32a746f085dd161937860ba8a9d1bca37846dc82c7004627f46ea858b063e22d46f8c21305aa12925f1c7eb17c61eca6f0cde5153a05d415b8db90b1616046ea8de10c5e18e434b84a105aa17746f7ccfd10ad37b645a82109bc336e46f08deb8a3600926f2cde5058137a60d8801a9bcb379434b8a9d0b02146c4fe81751baa18dc25280371bcd29766c787e514ba1e626f3c315001537960ba8dd50942127c07189fd1bc7008c15f4de18c6e128424f80371bb5377e0a1820a957b14540124a9d953a2af40ba8b131b9f02846e74ddb85ea002a6e8c3591655227e55c8b11113e36c43c687450da621643248a750af221926e7c313001536e60108db89ad70b546c5487b94ea1fb4423880110f62fda55eca9d1626038c16a83ef1b152a7614c8da9153a374455e8d6b0ce21a446e786b30589373e54e8299157a37446e7827b0ced373e6b586710d2236a435f8af18a0a009255ecdd1153a05d414f8dcf15e22af46ed4ddd8baa18ec5bf4abd89d20c1c2e18abc9bb70a646ed4af19b9e0a646d4829f060e170c5788ddb9132127c6ecc3fb00152bc657880249ba32a7414c8175053e072c0e382bb1baa129424f824b0cee37426ebc8690436200a6e8c347060e170c1ac829b0ba6374214dc4e910260a6c6b388128c97192c31b4a9d82ea2a746eb4dcf853236a46e74dd7853236a416382991b9f00946e5c51b1b5f375424f4af189d21454282889f10c61a043c6878b0da61dec324881510922174667883e953b2a745788daf051936de16685529b5f0b3c33b4af1853205d46ea849f153a2bc41604d679b6e216a69ec0bb18e92bc63488670953b0a640ba8dd5094a127c274829f060e170c6b38dd7153a2af62e98dce953b0d741ac84e91baa06f40e381cb068e0a7c18385c310260a6c54e85e11b9636ba54ec01f0bae0c1c42c8a7505aa071c0e58347053e170c54e85c10c5e1d7c6d186810f1a1e2c3a2877b15322bc43ed42d5805a0b5254ec35705320a7c18385c30aaa18cc2b7800b005a2cc454e86810f1a1d142bc8abc853713a442c8a750a0634f455c8b1110b61a043c687450da615e414d4d3d9ab6190c0188d3c9baf0a646ea84a5093e0b046b3c359038e072c15b86910a0e145c34b8655060e170c4318d671572215c324876b0e861dec42c8a751b0d359e6aa801f06ba0d641a385c30b82175c319856f17e6002c00b8019049200b4086814d010a08446b34dd587f6374e1fe800a9ba3) (ReplayFast.packedGroup 6 0x3754543885b0c0e19f43c686d31c9e33ac4114c2f9b5a30ba722cdad0946028c06c854b185d371e3a285791b8d36ee6d686490ed61d0c3bd88590af236ea721c6a31cc6127a720cdad060e0a6424f8507185f218c42b8b170c921dac3a1885914ee35d20d0cdad060e170c0d08e41185e12a437b85d71c021e2c7218c1a985f39141ac8174923324646174e459c820c1c2e183250532005c2eb849f094a29fc01c894f0a061912588c81310b62b7c33e878d0e8a1b4c411857919d621224a7c4e91026253c7228b111cbf26cc41e4e53854e1fb2720c3070b86394c254835904a20d1c6c88e409ca7394c1ac8e609ca736b418385c312ba0a641a383590bae127c6c88ab90a0e354e43188570b5f385c324876b0e8621642bc8d7483430d6472f8d5302ea10546798b0d0bc206843b0800a834307cc2d7813d034105d60ba8b131ca6106a731c3c713f906860d082109aa70c1c2e1895d064a0a6400b8019093e129472b80fb09d229fc4f68005029a253c67e8e4e929f217c6a9894e95e314245784e5f868e0d642f083070b86364431f8e5f1cc212a412888571c2e155431b8e630c32185c66f89fd094e00dc00581f31531398e31f88571c2e155431b8d89001607d454c4e6182ea2c4c20d851d05a9397e2f0863f068e25741928299002e006424f84a51cae03ec66f89ed10ae1864543814d19f9397615287e09cb700ac0054e59900e1fdc4bd87fa9caf127c72984a49cab0b541084c8583c23212595cb131656394e07282d49ca3217c11587c69c9f1fbc424885d0bde29cc48c8a7692f325e453d4e4d8c9225043b583df0e86207c53d88269c8b1dac3b48743119a306c3408c2f854e391237bc84d10c230bc37b4e4786b20d5c2a44c1b8fe2306c4294e4594f61fa24a7c85f129e1bda70fc49f02ea0a626bcc7e905461ff2588c7ef054e2c42580c4cf12b90946262895c82eb127c1358d6a8127259470f405b9af20c5402d8d7907f6384c17c82f5012605d41d083070bbe174c2e183fb04a23914254829f1c8e2c02725c505079d2c0642d8dad160238043a68df29c8f28d414182c50ce61a54123864a9c8b0a7c449801b01323704253425187f6094431c84a704a618da6bcc0930bb205d41d0809300b612a418385c3064a105426785df0ba636b46bc8aad1c87197c717cab90efe1d146c9c579108d35e60f88bdf0419091e0f88e448127091c18a80928d2b070c0de81b084ab364c4114093848e0c4c0ba835906ae091c17c82f305ea0fec02d84a9060e170c709809304aa340c2718b170d2a0ac40128515079d1a56449828309921a52681cd91162d09562e18255162f204c4118e0710ad1a5635f867284ab0fec7178abc8127016c12383fb1c2605d41d0835906ae0be417982f509520a7c18385c31b5a024c62c84cb00361a5412a8b0110b109562e1869507f6129c129824b04aa175c55e8b17056200941e785a90c6d2c5e42b82c5037a06c40958dad108e15fc36a8e0b0f02340c32f844d102d2af6321843c8d2b0fec2538253057600941e786950c6d227e2bc86d50f02259442c40938126094615d8dea848f0944190817504a2131412384cf07422af420a835900b60a7c18385c3068e175c58b889f099e12a414f8e471b5a368c7008b010f1635e258bc4cf19e612a414f8e491b5a2c4464f8b011abd2af6128832100b6392c0ba825119e609dc15982b1099e105426284a9060e170c2f08abd1c2e390c54c8b16957b2af44f14e4b82ea0e8402d8251082a33cc6b08e4983e22f7c6f4819f027a097c050800a9c8f33cc13b81f11bd22d440cf825f09222cd421f4e1381d6384a722c1f7029d091e1288321048d385628b8d911162275a123c17504a2131402d8cf3099e10541f7835909520c1c2e183471b22091c7228e410bc238540a781f7186d39160d58e4383e20832123cd91048e38562aa8e14848f170c1238e418bae38fe55c8e16848f0ad415d85e103b6091c61b4d918a2e36426f4c1f11bd109460ba895d0bba162c02d83a117c22b32123c251048e06c271ec18b001538ee28b8b549597381c5654e3992f61f9271bc7ef138e1f6a71ac20b042607d402b4b5586b20d1c6c8405b96aa0c5402d49598d662562719c84310321f7c403893d0f5d38c6265801a9c5f03ac3218515121200940e585c080b72d54190805a9c4f38ac3f6405b80b603ac0ba8b550b1616041d085c3164e173c2ee8e271c5e224c16082c712b21c9416981c3036138be566848d1c5a2f146bb4e2d8a06139c702cbc51c09389e24684a9060e145c28386910d2e18dc71681251172218c54d8e269c5b145c283886310ae2784324876b11ae1dec5e28e2b102e2104500882680b72d5418a805a9c57271c3ec4e29916a082a713c8150fde209442887db07be26342af81e30c51381606380c90421016e5aa832100b537be45a8bb480b72d542c5858102ea170c1ac8b27068e0d5c2ee805b1bdd27863f18d8f13c137be1d082c11bde2c3445a820b005e34d26f7c857161a33f47128d349ad32bf43e6440d88b611343cf405b964e016c092829790e2215a092c6a912b1016e5938d9109520c1c71384cb024a00f402d83dd0c6a0ff402b8ca3052e366420687ef04ce200a651c6af1945103614b826310d5016e70982d5094e27f41e38023057e1abc2a8869b020e)))) (q (q (q (ReplayFast.packedGroup 6 0xfd40158a991c5a22d46c685398c5e082a015c357068e0d641d086bb153638b429c843f018e00ac273805700f6154229cc3f5074238b46c6840f8c5e083a206cd0710d6278429c89ab116a2dfc01e840f081a011c69a820a881f19243b588d7081e204a29cc8e90a7127863f18e070fc914e611d853893571fd470387f690d72b2c6b445a7806604bc2d3832110d51f263318e210f92258c3f0486b874212a42c583070b86139c71d886310d6217440a883f104a2804390877f1c0a38da435c0c9018e12a44f086491a0e1dac46b877b138e084c52e45a780660d64097858b00b6170c2838b5506ae177442b84c50a0e12a41838c1b1a0e26ac2a8869f0c5a18bc4358ca301fe2cac4f086490ed61dec2d38e2b1caa129a4d5c4a9098a1abc4d54d07902e381c41349ab9b3226ac656c7ed11ee200260dc4c50952098c6cc866313571dfc369822b0a731ee467587b6806704bc01985390ced25ee1fa8503093d1ece58d88008a73177418f8b4f0e4a32b223acdf31356306a01bc47517d500ce3d98037025e162c2ee8857006614e46838d1912f62b3268cc3f50a2a27f46f88a9890df0fd41ab834706b2140c2a5843f020a31d425045398bba2b3401986bb10de0fd42ee83211ca2162c4bd84e90a2a29e44fe878b1be21dec29c497b87ea0d1c1ac858b1b1a18bc2508d191ca921be2818e468067177442b831f0b16368458688b510de01cc019820a90df0c842e785dd1ca22b7c18385c31c7225ec4378e229c730d741ac89551ca22b7c2e18b2b1c4719243b887690ea237b6466888717c536862ee8da091c30fd44704dd18c5a03ea6dec7f10fce12dc3f14b978fd60a8c3ff47b3806e04bc19087b296e303a45b847b38bba1eca5b8c0e109452c0e58188188f6700844fe83070b860d641ab85cf0f662e5c07d897b87ba0fd443188570c922dc4411876915be23344bd883c8f670d5c01089fd060e170c07d86bb07ea35cc3d988569b2b39644ec8e390fcd35ce28484a301b2153a6b3c1d103611ece43187b29a7b02ec4f64d1987ea128469e843e9a0f177418f88b516192e5e2848b968f6719243b588d71a0e19243b588d71a1a1da44668db104760a8c3d94d0d8fea20143fd8b9d0fed2ece25084a50a3627f201bc12f006e19dc09285dd063e2d3c6564b798d46398c2514a4f8f3a1edc11c87f491f3203440e87d311f21e8a01bc12f00b6293c01b4b2b881a209440a844f0f551036206880908aa1e7252ec7cf0f9a2e743e94a4f8a3a007c01089fd093e18b46864037825e0c8401b4a098176293a01bc12f0b16160402d80370a0e282431683fd0d461afc52e84a3078e009252ec0a3016e0d641ab854a941300dc28384a105aa0d641ae83571c8e152c35780b7021231d40444037825e00dc1fa8863060e170c42b86490ed6235c2ee8d99104620f45ce88129247079c4fd46bf8c6a2a246ea45ad818a2eca205c1010109068640e84b7101100de0978857006e17745e28a98806f016c0978037060e068442b88630b8619243b5877b0b9e162c2c0835906ba177418f8d99107a2c94131840b13fa169c011851b02d2128416a8d551bda16b400d80a3000a06540d882dd1b2916b64fe8023002a025c0c881291bb5102e72b8cfc806f0c1c0d085c30b9e162c2c086c10b4e127c2528e570a36102c31789ed006e1a7405b87110c3e002c0e2835906ba388a205c1a110ae218c2e186490ed61dec2c5853906b20d742ee840b1b31169e4fe8e630a361a82205c49f094a395c274808f1aaa0844044840a8a73098c2ee8d99164a20f2205cc8510c619243b587690e021e246368a5d18e62a844918d190b41068628b86411b1904be0d08b010a720ff41f7835705320c9400b83590b4e39ac00583f50c6a18b4318812f0ce219dc1ee85c310c61afc1458dd10bae2ae46428da314122de46b9412f803e00640c8802100b60c1c2e1851d025e1a8c30f85ad025204ac20545a7834214e41f7829916020ff419280170146128c1ae83590ce2169c2a086b507ea2fb46de45a7834214e41f7829916020ff419280170146128c27483f50b8628240d0853907de0a6458083fd064a005c05184a309d20d741ac8671068e0fd431683dd0a36231c346810d0b4e215c5958bed00ad2cae43185c30c921dac3b48789104610b402e808514ba2ae455b45a7804a2a1c005453983422c0429c802113fa03ea2d0c2a10fe914e60d08b010b86387c27485a10a0e140c5048b2b0a7219c22d0c1a11602387c274805b0b86169c1ac8b2b064a0a6400b8019094a028c00281931cda1684504c81310b6394c6b345a189c6023c55c84e90a2a009433886770d7e098c16c828b039a368c0aa8adf0cfa1e343c589a90e02168450487ea9cdb028c33886890071169e2d381a11602175c6e8c6710cee1afc1458b0c8b4f06845808e1f00b6146c4fe84a51cae37441a3863f064a009400b80190bae2f1c30c89ed03ba2a1c0c981cd0b4e18da735c5091c9d39a625b883a9ccf29cc3f64e6584421f62730c827102e1f7447c87ac9c8b04dc0944b11804a027400541a1860e170c6d681a107de0fd41fe895d064a0d5c14c8347002e0d6472285d71572354c72784e90a0e2c42727c4a30a9603640514d539b5a354a722c3fd07ea0fbc31685c30bc239142748c2f0a0e142428280251026) (ReplayFast.packedGroup 6 0x98c14182771b5a327c42b8d5f160b38bc6e64a5d893e12841ca8099003526ee01581d91bee25b65778bf1001522a604f82608713062c09441d9960a0fbc192817503b2177c1ae8359002e0a642e983fd07ea00ac1838389115228d433886b113762dc405f896c93770164086808d12db35f456f8d6f1ae2095633e878d0e420952454c1d906b218b432a830707de0764582838912da21641fe85d3001636b40ba83250032177c0a9801700b20d741ac834705320d5c31a802b00b61af4454809f04b6128c13184e910b6198456f89ba91530fd455c83ef07ba22a413182db0cc202343bf8d6f0e421b8c0f08a5c92db0e241fe8b0507de07642e9800b09c60c9400c81750bbe054c00b834705320d5c31a802b00b62d5472588a9004a0a740c686b704c21264723438983b20fbc58285df06ba0d641928019002e174c316802b02ea016c183838912da00cc55c815307de0ff402c83f50c6a18b431885c31b5a002c52686ad108e04342bc808d0e9235bc36b8254960b17640ec48a98c6a18c412d8a2b093235944544a4d8d3e292c28d8a890c3d05ce0b981cc83b305d401581d90cee16be13d8d6083b328841f7829b06ba0d641a3829906ae0ff41fa81750056016c18385c30bc2076400584e3185e2d5472580250b5206340ae81770399076631683ef064a006400b83070712374c55c83f507de18b452685a90046146c34f88571b5a076443185ae83b31abc14e81d9145605ea526c3f507de18d40958a2f160a0964283829d0d5e1522510c17512f7175c56648bb854a1ffa3c3c9ab102516a631a863111750a6e2ee8acd02eb00ac02d81f102ea0a6c1d0841519e62f7c5108de88b4f1ff41528db485370d6414d451183e209d45a8429b80b600ac0ba83ef0836012c02981f1063a2f7c00d8e3d04b105d601581f102ea0e844ae8bdf0b16082a0bac3590056016c0ba8bf118560c1c2e187870536174c005851104c615fe55c8dad108e15e436a878112e22162288c1f104b2046c1054389813e14745bc429b8f0e0c9400c83470056016c0ba8bf1185607c4183829b0bae14441c486b9001615fc2d3827504b206340eb82e08b4f170c0ee8be30b4e0fd455e85150b51169e2ac8d528aff15c4010801f013e37443108261023e17021c4c787053600ac615851100b605d40f883070b86169c43188571b5a3904324863107121dac52687350e8604ac2bf45118f0e0a6c1928019005630ac02d817517e2170c5aa851112f6002c0f8827504b2046c39a497b8bae077435d8e470a0a002c2d4c1f10ae200940b1818d039a09842d484990c6d14464bd85111c812c161c488630afa2fec705881510ba12dc41f438990c6212c40f8d75180d0a6e1c48787005630ac1a3805b02ea2fc418385c30bc2002c55c8b0509c6354c1fa849f094a03ec28a8025031a05740e681d305352c1609c81f11b223904316873504161b04582869f1a2b12641304d0790421ee464487f699bb20443db8c890fe92f8e42487bd04761ff21c4c02b00b605d45aa878706ba0c9400c8c2b068e0d5c5f881f1060e170c2f08389001604e42718e4b004a22ec0c6815d0c62098439a849f0537336414d4b55813e142425148bb91520574012438992f630ac0f88507093e152431686af0d460e2409c8dd487132ae46d686070c621afc10781d9007a05ec0aa8b550af21d0436a88bb0ee2304c1c48851102211344104b559092203c40f844d1c992c16127818d16f2361466e48a991520092526c63f186e14443608a4d0d3e345430b8cdc8a2318fc2838511094632bc580c09f00491e1e015805b02ea2fc42c581f1063e2f7c6f48259138638f42df417583e20e5414c8bdf0b1609644e18de9014216fc0c58dda805700ac5aa8787160219c433b864f0d662c14501817506492c163c38b55160200ac33b8293169e0e5409786710d661ac45bf85df17c6192c72b8b0507f12f8e2e985df167e170c1ee83f5157235c4733878d13521b8c0f38be2983735e46da4b318f76088c3fd47878056174c3c34a71804629c23c3c02b0bbe2c3460d8787063a00ac2ef8b55116a1d84598841519e6084c09e800a983700ac2ef8b55060e170c59884a910b22ae470d440f8c5e103c0d5820c96630d643c383ef0556106a3c3c7870056177c586478780562d542e985df16fe170c598830710b636b455c847515be306c32f8dbd1aea15e43c3874099170a9c6da4c1b8efe1de44d48dec966300ac5aa85d30bbe0d64192801705320d5c4ae8b7f00b6306c2ef83590d6e1bb4723862d0c5e395c2528b31000a29fa60dc95d05320c9400c80170492077460d814d023604640028e6b1c9e138c28281cd00490aae1f78e5705562c4a60dc12f04152dfe015835913ea2dfc015422f8f82200411787d882eb0fbc0ba4b7f8bbe2db23dfc7bf04461ffa5b6c7c104462002582c11d0ebd04c64098b0516da212c42987c5104e1f742ab81310e8f0f7c3a34b6d8f921dfc3908a0110451d1e2258746960b1eec58287d296ab17640154acb91d220424f0c1a1104d26ae42c84b7107923a67348852825f18d425280fb13d900ce31c86ab16d900ae097858b006600ac2ee8b0d11260a44435cbc5041516ae11187b68b4f18fc6c885ab1425103664588f68057215c2d38033025e0e84254858b060e170c19085dd081a)) (q (ReplayFast.packedGroup 6 0x204c3a38d06851b1acc146405989d2170c5a088ff146a077c02c8a6d01122b1c6be85a710262c646834475810a124402d847494ff1b5c11d808509d212a418385c30ba61bdc5708e010f1511d60ba802a847729fc28b805b010a124411d88930b021b8426484750b86215c27488131cbe1da44668e6710b52cde72f8856960b07140e08baa94ff021423a88a38952221618385c3162d1b8614188a2847711d411d80850952170c3708315102636b442b88590cbe1dfc3a4c6d31cbd16be2d788568dc311d404284a9060e170c2818b168daf0c5411d4475862608ee042805b00560e842488bd9091a08ec1928891180d08ee2488cf302eb053c4478b40829f07dc0c58260810b05d400383fb05ea0be411d814f010a127a126c47b17d5053e33b8671094a03ec325824d177102160ba82f504760fec004800700b60c1c2e1814f08ea00cc5d9851d0a2e395c53f8bb9002a02dc18a835906ba0c4c2ef85d3029a28246d68d55010a1b5c10881df0dc11b5e6b78ab91b5a211c2bc87490dae1ec44428e60941318e435682e516ea1a7248cc787195911d60a784e902ea08ec18385c3062a177c2e9885b1b7e11d448c8ae08b03145428c80248aff050c7144319879a18820a7c58102ea0bd41fd84a5013203ec274823b00b6053c4ea83190a36145c01283130afd25e60f886368aff0c5400383070b860d641ae83110ba6006c2bf818904c609640f88d5500b202140ec4885910a1dfc3a2872114ee319c6864319829e05d411d83150bbe0c1c2e185d312f1053e0ba82f507f6129404c80fb0476016c582851b0d5a009450b85df063200240a78a08960b16040ba82f507f6129404c80fb04762c1459b80230a56177c31e831905f218dc1238a098622282259bc4e9004a0f342ef82f905e600246ee885b060e170c570878d0f161d144d4877b1be60c546d68ab91b0d2c16189817494fb087c3d44a1783e209d42c546e19b3a1b84423458182ea0fec17a80fb0a0a009402d823b0066129404c858100660c1c2e1831509d2285c526c64f10b5285e6d6878d0e8a29dc423497999b237022c0c4e9060e170c35b83190b0217540e98a1712f1162e12c81b905c1160618c80090b0207c413a873504b2067c0a64581863213a4004814f0ba60c6418385c312f20c4413185808633162c18c8a099a1616062c0801a929f282453f423b82ea0bd41fd823b093d13f65dc8e54847705d417a83fb000e13f411d84a501f62ee433b423b82ea0fec2e18a4d04751aee31f8d12881726243d1423b82ea0bd41fd84a509fa001c53f80b71cae03ec274805b060e170c18a840b0d760d641ab83130aa6204c11d85d7129d08ee6d68dab10ae29f422b87bb04761fea53ec8570c921dac3b48743119a1a0453b8d788817001c53f80b7002a2ee417c82f314fa17841ac835d081621bc35c82e516ea34cc5d5440b8816215a53ecba90a0a29f4012440b9aaa102c5464a7d83a60b7a27ec175062205d417a83fb094a026427e8b370ced13f60ba83fb0b8613f4526c517062a0c4c72044fd82ea0bd41fd84a5013203ec27e83130622170c183831517c6009402d801b0312175c56681f113772f7c12c496d8622006a452c2770b01193e66c86808b5f204c3c38e07104516060c48d6689fb05d417a83fb094a026407d84e900b60c1c2e184fd06220c4c4bc801b04c616040f8825903122f8c012458190ae2ae46d68dc70f1a2b846d144fd862a05d212ac2a51005093e49787fc82e706240b981b083b31f6441e882310261e1c4cd87a882eb16bc0ec802b02ea0c1c2e18a7d04c6095424f84a11bee297445289fd049e174c14181ab004613f46d685df160a2ab227ec58109f9095653e85af03b200ac0ba805b09d22bbc5f884a501f60264126824f12da28d414186710d4a193c358864b0016174c09184e304aa145401281cd0bbe077212ac28300360c1c039831d00b20d742ef80891ade35f456f825492db00ac53e81d915de1294127824d013203ec2d7817500b625b42e98b790c72146c0128c07149a048c55c8dad04c60c1c2e18c2f064a00642ef829d0d5a26ec5254c2f957236b413183070b86177c18e801b034e07344ddcaad0c0e37343bf8745135215e43dec9bb10fa1ef2526c639180e174c3258a4d0356177c0a94c078b0218da5bcc5af14fa098c2e984e9060e170c2ec897992f22b7c33e878b0ef6373442c4a7d8b5e0764015805b0cee29f46fb8a5d03ee33fa53ecaef17e203ec53e851b001607dc630802494fb2bbc252809901f613a418385c312da07dc515825903160634093801b004a0f241e68505161617646d6831d10b229f45bbc7870cbd25d64218cd712e928860ae81cc92f321344bc88609377214c53d88448b5f288414d8b77005626ec0ec817500b6170c5bc8aef094a03ec04c8c070b5e19da467cadf119d16be01581d900b605d4510829b13762ddc5bc8aef094a02642e180fb0b5e301e27481f7060e216453e8dcd04c609640c5818d0036009418e8be38a2a14146174a7d8efe1de43a288cd15c229f25bcc1f714ba062c12c82771ac12dde01581d91766027c4dd81f7053628840ba805b0b8617841ac835d068e36445bc851b004a06345f18b771ac12f8e5d9809f16f2146c012815d0132390418e801b026e073c0bd4b7983ee0c1c52e818b04b2) (ReplayFast.packedGroup 6 0xccc4bf4a158c5e28545e24d65844e20126afc7990f3623dc3d64a67828604e44428a671aa722640054d33898e0f642a44d1988f22faa0b9c88302e50e260fb83888387070c12d4ca983c61d724c5c49f1316128a647c03d130d30b60c482588a7714ec0838d1e972b342c15882e495c7084c0b5800500ad27ce4d2899783f218da4c6c3ef082d17de2fb89850332198236bc27d02861b5a38dc10705d11b260f88ca900350c260a181b0825b17bc2ab89f30e9a1d0c3bd8b9514f62b8c4b28309098204b2309c1f9131903c600986c90e3603c21c5c6130656167a078c87f07a603c2185ccf307de2b1c0298d8a81a314c429780d10dca1c641e9830b071615e21d6cb4f0ced02be27b84f908ae12dc37283ad0cc61c6405748b98036041445c45c58ef61d0c2fa89970b891d1e1f784710e8d26c62e18307136205ca607c19f18590aa622b8973096e241c1548cf70cc52b8e18585f50af125f633e878b0eaa1dec3c68745191e2fdc53d897111560e340cc80b507622b8c17648bf981e18d450443b58ed61dc43b487430ef61d444668bf714f625944b8897d036a22fc0cc838d016a0ed2607c7430ef6303a689c71308f21b72504c7550ef6259450488aa9a1b0ccc0054d0780961c4a5dfcbbf0ed5340e3fa8ceb0fed31866308a8c99ff221c3f64cd780421424180478f8eae1e3a658cc6710ad327e23c88729927208c675881298f3112443188730ec9319e2ee8c2e98c301341094c2f84561f02439c3ef10e5111e22383510881306e2ee8a98958f0fbc0298ac684d309a40f18242806f0fbc2628036980f161c0b94bf984ee2fce0d1825897c70dbc5dfc7550bcd095612a885e976733cc4b04bab81320a722bec57d1b952ea6129837d094d2dfe141889296f30acc1588024960307dc13081cd16012dd60fc8bf8963330ac0a48892926f24dc33f4ac799e6107a14dc1f101420a6c44c4a7f86f6002a53bca090bcd29b61fd8a678942127c04c837b00352826254836f093d263605088991682096c2538cf3110a03241cb84e692f70fbc679841f1776105a45cc88502952206440800a8a9b09dc515838886bf152416d854a8297153c1af854c80b71cbc02d814a914718d4130489f977e139a442c4c71c611d1e26284168e8307c41f7800501422264025829b099a05246f446e7968233ca2bec37d001511d61be802485eb006463c429b894e0e5c5ef81db9386097c0e1818e82eb339431b408583560a7202dc1ab04b900ae0b985d3005501661fd8025013e129a015c173010a076c267805b00560bcc26a83fb00b20bd42538c75000e028c0ba88a280b702140ed84cf112605cc02c84a900b60c1c2e186f7068e0d6455e8b1683b705cc02c808503b600ac1a383fb05ea129c05e8c75000e028c0ba84a9062622120edc1db02e602141d0805b19e610544c6897a849f34b412741db853602141d0834702e6016425483070b860c941ac83fb157a382442b8dad0cbe1dfc3a286d3104629dc675880e82eb190c470417380b2016c44f81730dce227c0b9828d00b205d404283a105360c941fd8a090bbe0a6425384c909aa224c004800717e612a418385c308ea028c00f81db032a2c3445c8b4f0c9606c40ef812b14ce2ae42be87410eba20f43a38b0294cf306c426447580b205d404283a105360c941fd81731412227c264828d0bbe0a6425384d511260d741ac8bf309520c1c2e18283013e19cc55c810d1aaa192c04581df03e235bc6be88130b4e11d4683417382ea02141ac834709520c1c2e18d0302ea0a6c14c808507420c941fd8059113e13541ac834709520c1c2e181731c1e2c5a0b9c17505360a6404283a1064a0fec02c889f094e224c1ab834700b60a0c04f85e109c60f3c01281cf02e5282631e8d8c913f021414d84a9060e170c6d68ab9113e211a4ddcd0b10d125d631e844692270a9c5a147bd8f7220840ac89128def18d42498b408537176414d46d783e2082a333c63d19250a6e18a829a84db1f64136880082eb1bdc4ba86d700b202141d089bb0dee016c31c86a30c0e2abc2678cf3082a0fbc25483070b86263418985df02ea02846d68cb10c9615cc0c5825904c62ae455686670efe1d144d48a7b0f7927560a1820e8def1b5c02c808513760d1c4ee84c5099e12a418385c30dee38043c58d7115c126ee2ec86d6931b37a40f8819f13751b5e04284c5099e104c25483070b861b5c19083471b2238fa36bc085098a133c679841307de0164254805b060e170c19083470bc20d5c189802b09c62ae411d8e170142125404f843d00160f3c315862f004a062c0ae8e448477129c0a78b4103f2376a02cc23b09d2170c02c85170bbe174c246c7c1109e056434741319a16097202cc23b010a12341d080590c7204c444986a50ce60a0c5bf800700120be47064475931a0f7c314413180b2016c11d8033010a12441d084a9060e170c23a84e7002a031c06180c90dae177c2e98a0913aa299c09849d5908e36b455c85790daa1e0412d81f112ca2ab223ac059010a33cc02d849108ea25d61898b7e88eb2d04189889080b308ec0428491091a13a41d084a900b60c1c2e18a7f1126135426484cf08ea29c4003800905f21b5c1ac835d0bbe174c02c8195051a27540ed8b0d11722d3c32581b1040e04ac0468ac712ea2cfc3a3cab91836))) (q (q (ReplayFast.packedGroup 6 0x1d1c42c85fd005636b455c83ef0126178405785c314ce181c30f8687003e06d44b0849f05aa0dbc20c8449177e19220dac5fd005636b455c83ef0b8612a426884cd0cbe0f6c3bf89a90da619242248a7b036a1dbc4c2859e94f7111c6b38d9094cf1b042fe802b1b5a0fbc2f080af0b86299c15c82730d4618bc4be876b0ef6373432f826309522584389841701b211e436e82df02ee082a533c6c10bfa00ac6d68093015e170c26c84a90cbe00943bf82b70da609cc4bec64918f222de110876290cb075416f47e989521362120cc9b0d81035e15c80248127178405785c3157217f40158865116e0f5c4be8093079626c4324876909f221942e185e10bfa00ac45b83d7015e25f404983cb136219243b587550ef6181c357852d1b5a2ae40b6848714f632b433083dd0e5a17a412087e903c2035a049c0af116e25f41eb86af10ca17f40158dad0bc2170c42c809314ce0f5c01083cf1b0a262c1a880b70a9529ee1eb8dad0126127c533c3c313621924529c9950ed526c62248c9d165526563bd87ed17fe2002049c4a901261dfc3698c92930b00344ca497d87ea190419b8a52916f21946d68ab90b8622dc43186490ed61da43bd8b7709f31fc440b84f9104d22de6d680af0b860fd43208447066e10f4224846d0c921dac59a877b094212a46ff48658bfa00ac2f080af0b860fbc4d285fd0042246c360897d097a213c3608dad0bfa12a467988650efe37fa432c1d507de00843a286d30c921124432876f083a22dc0068985009204ac0bd82db1102047c0d849a58c82329a4c2c449194a1dba4bec3ef0046008431589a512fa1a8c1e3849f094e1344051497d934a0fbc16982cf0e3237f467984a708ea15cc093811d0361246e1f784c511ba11c416a8418919f005c1d2898a90df0af4005861387fa184a3a4c397094d1c664b0871301c60b5237dc2750a2234fa1bac7430ef61d541ba44c3827a082a200c2230f8509ce3208a12833319242248ca31655035e3bd874312e217bc5fb8a7b071a066405a82730986100406b437592ca29ec4b885ef17ee0e3413180b50332096436d81870e2e17a41ba85ea8dcf124437346e593e633222fbc47506fd171622488631b220fd428b8641189e11022bbc7fd17fe1fa2265c51701ce132a27cc3df1a3513de0498dbd1aea17bc5ff87f5199e1fea265c641088d041628384cb020a153a26ccd6b097b0fbc25082d5083d118e00a8ac686170c2c00d445d8c5e083222dc51713ad115615c851d0d41114641389e10fee23dc3f24425884a192221bc7fb11ee1f9a057c0af10b5109e26783ef0cea19c41408b4f07460e6472b8712815f32c40578846884b10943ce89b30f45109622e845b101908de3ec82370f510f4e1fa84a1088e00c45dc40af815e215a1dac8930cd2075417040af815e39921d4c1ab034e05ea154c4f317cd05e60bc82331a0505e63e68ceb0f9d02be42b80af196217842e1887105160aa455c8adf076a0ab433b85ed140e05e43b783d30c921cd4105876b17c604ba0bcc1790e6a082c10981f5025e07cc02b8ddb165905e62f68ab90b8604ac0bc83a9089226121dacab905160aa4006838b0cee281c1da83d30e6a082c10981f5025e07cc028800b18b60a641cc82fb0c020d940ea8e03010205ac0e382de87a717b40958143130a006c1d18c78876b281c006842308da118c1d48735041604bc5e28c5b05320bec1b243a987ea050c09c801b073e0e8c1cc8365094a127c19984370072002a1c5c28b1126050c0ea8e03041607cc0b581c703820b8433481b0855b0a2c267889309aa050c71a42a98d6a260a09ac37906f60d0a08ac88319e503c61ec8d4e81af1dec33085770e5a09bc36f81150df604d2057c85b1962211c06b88570b8602bc07841b590761144410417387de34640288c9f02e633ca078c859109e20f46b888230aae1144324876b0ee21da43b986d30ef617143a888cd0e7a241c2fb838b036a2aa2057c857052e035c73280af01e103d667882ad06262f12078c5c310b2213c41e855701ea1ea422e8c230ed61dc43b487730da61dec2e28751119a1cf448385f7036a246c07840f5909e155c2e182a90f1a1d1436989b1136603d2154c2c90b860aa44d988130a22399a154c84f0aae07f43b587730da61d0c3bd85c50e7a26c415480f599e2204a057c5c3015e2164427883d0f52155c27b84f908ba308c3b587710ed21dcc3bd85c50ea2233439e85f7036a1b9438c86db07a612f407a40af89d20fd416485c308da28541568813015e1d243c640af8b86213c41e881313661dc4057875103690ab66788d191a9a2d42057c84f0aae216403a85c30ed61dcc3a1877b0b8a1cf44d88cf11026115c2fb80ae81af32c4423884f01ae21620ffc15d1a85035e2ab82971962215c2f085c3090e035c0ff8adf0cfa1e344d4897d0b3d07fe2ab85c309d20ed43248adf07520ab44118427084a11542cf87a90e9a00dc3bd872d0fb207fc6e643a9863a1d1a156ce6508e213141f78a151c521d1c533886e81af215c2e180d7119e324c28182210fb22b7c156867c81af204c14b8cb110ae17842e184e9076a19246758c930892116c3d48107001a255403482210fb22b7c06b82ad917e1e2a06bc52d090e19fc67f829f01ae0ab413a82df09b2074c1d48024876b170c1da4d6798ea) (ReplayFast.packedGroup 6 0x170c3de8b6c9537208c409866510791ef631c8dad15721ab434d8607153620f425b865f0efe26a40b987bc95371edc45f8b4694f70f7c5604a778f6e088c3fa4a538fda27ae423867b1046204c41e8d7113d5284e08c800a93d73264539468b95b21ee2304c6091b291a1e0108017098e0de44c5458987de133c50243d38c82275c1e9869e890b17e4269867088ab2d6c22a43d386c2315a1c5c49f197e129a049c09310ad0ab63208985142505ce0f3814b896e320206bc1e704ce2ffc1508b2e812702bc04981b50296301c06b863102e62d6c6ea838b11260ab424281410d7e187a1c5c5fb027e16520b9c0d707ea0fbc31a8631012602bc0da814b180e2df4156819307a61a1c47885890bf219ac1c5821109460c040268c5b078605ca343c6310b2a160e0a08dd487a718c45be81930c5a1a8c31a8125028e26142ca85f90cd60e2c1804193912619a40a4859481af024c05781b50296035c5ad83d30326281425086870b060ab20c9c3d3015e024c0da814b180e035c5ad81251126134c2fd8a9b02920a442ca86330ad608445cc82d5094d035e04980af036a052c0928c0701ae2814250849f07a62a644f5862b0c5e1a2c1c5866b01760a445a7859503ba331c1bc814102ce064c0e68b10871719dc4788589071523f6389846311e223f433b49eb89421a8c655858385aa160c69e89ed0cee1624630477584461f022c1c6370b0633f2265c01706fd0f4e0578093036a17740a5438b8172084206bc093015e06d40a58c07112617ec15682910292035c2ca42ad815e024c0da8c1b029506d635384c90fd22d6c0da862d07fa260c34f8bb90716315a0dac4c90d4e28120a5c5e1012602bc2e1814b0c5a0fbc1fa8863036a1aa457b869b0d3e2d6c1568c57078e262a1c5c3c7094506d61ee83ef07ea218c324876b15722adc4e2414b8bc2024c05785c307a6052c3548aed036a218c50282ad8d522bb426582ad001a0e2a265c7ed0c921da455c877482970f4c5ad85e1015e052c250849f05aa0f1c2658d551a5228b44bec0b70219132e32084ca82970f4c5ad85e1012602bc2e184a9099e224c26984d512fa2c5c18388690522050c694820b001a18cc317814b0c3e1c440df817a92fb0d844be47759b3a32a43ec44cb888e31d4018801719920ccc1bf43d39572024c05785c31cca1dd42658e1f07a631e4324876b136210644e2c2270fc126c668c8d288eeb1aa4692869a899739942f0809311260a440a184cf09522ae405785c30996218c324876b11ae084c01e841909b31f8c6c784088997224c32089d71426132c33484d887a712843208447099631d41e98774930b00846f1497d8c82111c53d846d13d601b2265c6410996284a48dc021000e0df405184a690f706ac05d801a8fd313243538b7d14091716689898c89f31f542ab87d689b31a5415f448587fa18d41e38dd50946050427e445b84920dfa212c19902e90ea63578bc886c30f2c6614241866633220ccc03113d6129c1cb84a082e7121468f414b94d218dc0fa888081af18cc2c1820a8127319c05785c3012605cc12080d710a6212c2ab8199036a052a0ccc84b0aae116c0a5cdc3020713e43b440d7815e024c0b982410bc2170c0cc81b50296035c3248449165634cc0068c77020505e64e28c1282071924224871117da041c0818179004a006c0e281bf0752050c69540d7836a181c120876b0ef61d541b080d70d3e18b455c8dad14ee197a06bc1cb01ad0d865df8cc4829709042e1802107820f2c1e385fd1b5a00ac4d886490ed61dec32f84a9029636141a6c0b713150666057809302e609042f085c308b61a8434d862f03320d341b0864908922cac699800d16ee022c08181071212006c0bc81430752082a1a6c34d19890d8622d8bbf069b11546284199815e024c34d86a116fa116c0b982410b86008401183d7057e36b40cc8ab904821dac3b4877b1b9a197c13184a909420b5422e8c850fb21d7461c8d8e8483131446e8e470296036448d417382e621620dac641036a1a7a0b9c0af0b860904316817318b226120b9c0af048219041b081730c3e0d3400f87e882e702bc120864106c2024c3508c9b1a5205cc434436180421364254834d8b8617f46d6865f00561dfc369897c8483024c2f080af0b861a6c30382410b8a19243b5877b109e170c55c85fd1b5a00ac32f84251b7a0f746224241815e024c34f869b18ae0fbc1e384a7093e00e46fe41b583960fd426588b119860092049c093015e09043578d64812702bc12086af036a024c2e185fd1b5a00ac5298649069a19045fb434d815e17843578a5308920d34351861f037e007c0e4887b1b2226c459583611553151c5f6487b8b860d540bd812b10f50d362e18449015e1abc64980af07ea132c6c8844117ce24241aa834d037a2aa40bd8869028622125fbc2271a052f9e1fa8441004a2f8e0348d28977f34bc3b58557158d2dde5f6808b81ba039c0454ac788321fb2554c4a10a9631d40818b3494cf1fb41338800848321642fe802b157206d404985e1015e170c4c282410c3e213c30384250c620f741fa8dd50d7e25f409c876b190a2a82212cdad18be10943bf8b76884b26a4369859f0c9210941938449193926166d6864112fa1dac3bd8b768edf04e410944199b3a2ada120c0af04821a8a0dac5fd0056)) (q (ReplayFast.packedGroup 6 0x18e4352865284a3289440440b38166298c128488d8b3a051c0c2818103a605aa059c09301662e0c44649438732163a446c88d1045234e3158b28911b024c05985ab102622343f688d3109d1d6e4048d6f0eb516760a08bdc8433167410c48d387be35c40f388c2911b024c05985ab10b51e162c983151789187656587a7138e245c5a24609890629422d5c63911a5136627988c284cf099c32b42a185422012059c7ed100202cc5c084d884cf18ac13344d99b3a213c42d8adf13b21e340f38bb688a331a463840b381662014228822504461eb43e286bd1465114605982510c7220141128b290f590a8610d87dc816702cc3ff861d0c7209441128b290f4d099e3178bda84931e144b140b384a2024c1248267054211443f38dbd0fe61f94279844b0fc2363c53c878d0f161e44390872b0ef61cf426c8a010856198c4468387065609bc05944518126094412482670542114424186570c5618bc5ed8b310b561fdc22586088b5712dc2d588f68c1312dc3fb880707be30044a1445181260944124826705422f2422885e3844a1fea228c4b7179235bc2d5845111ee0f7c403855f09e61c7a2d5c1e70c110a863fa8c1b0906195c315862f17b616aa133c24904ce1f9c6de87e50fe61f242798af90ef1099e124809316c2120c32b862d04ce321471086090cc21f2422884b707be1fec42182a10abe1b8c2f146098efe1de4466860916062eda133c80d10122f9c254826696c32e745e48b610ff608c43e94b61896e157c5b04bc98f461e6c3cf87af096e2f225cec7f518261f32124c2510c7209245948c2293ff35bc4118b9d11f1092631c8251049224ca48cc4b716611c164c286a28493094431c8c6709061c14124863507fa0fec4ff800a8493149c049891918ee092431981f513da005c00a80bd0c0631cc24f4c778942129c17a839709ce334430180c7041a18cc0fa8c739bb6163a48cc02116b61a8c0718e130942129c17a83970c060dfc2b5858e8e0b1c141ee8c8512321e165db877e8e0b1c143c289190efe1c846398787168a08c43fb478585421e6a382c705190a3884122808f18ed1c1638287850f9212dc3fd82250f4531de64284a109521f243bf8c73088e0f7c5db4c679652306a5c0c0930cb318e435586588f271adc32d425184a21e4c31e84670126195a2a3c6b70a8b120432d42518f26094435b8b8084a3315c3c9847d0126319c5b6800d04a2151c32b42518a8a09441b645478c5a127c25082991aaa11f40068a290a8e0db2633cb810f2531865fb87f698bf0a641b182fb07860d0a62bc80105e708943d4425186d60bcc1284b8181262e02055c19701560912469c6ad0ca51e4e3c988d30c721ab4049865291a7234c40287930c72024c32b8c51890608943d648d38f2618e4049865711a6120c3fe82250f49234e41e87930c72024c32b848311a630e63ff82250f4d234e4698c238f3208943f048d38f26024c46981e7183612dc656877f0aae1b8c40083df17ed306e3ce82250fe9234e31c88d2982708c43ce4af395e61e323c9c793109d27ae53e87d88f271e4c42c87ed13d6216a561c46b166a1102559c21b0fa51876565861c90f72acc3c54249913a0834107824910f51e4e04988d48b432b0c58d42678942023c25b88190fea16840f3893104ce1e4a44ec02d0172015a313c1df0c4e22741064b6196c2301e40387af04621f7a5b0cc0703c62d82603c7cf0fba2f243e54b61980e209c6c0880516c21eb2603c7c90efe1b8c1ef844697ff1eb4112880497ef08943cf4be7902e206440487f5179313cc20648839072210c3dd8c890ff518763f5885310aa35fc20687fe88b7155c1ef828983ce2d5a07fc289018e1172049c0930bb203fa223c61d0fed03fe07f8447036a03fc04984470d4a220c22d4bbf80722d1a441c44701fe024c3528aaf13ee18e41468af70572315c1e38883112619bc0d48b778caa0ba45aec48302152d1e00383fd1732129a441c6a5155e19c45038882965f134c4498b4f035a19ca595c0bb01820c0425183bb0a9d2c465848485169d2b664c184c915ee1c94453839f1ae6262a560c2e91b4a03744844a538c52101a223c093088e213a467c6b10992260c3388b4f07320e7c6b988ce888f177c22348839b52262a017c28d0d662bdc145891d1a4a224c49381ad1106082c017805693ab1aac47d497f8bbe2bf207fc84f0126177c07f48b9866e0ccc1bf838a8f7b071c0b540ff81fe2c32293c56d0a4d03fe04985df01fd116e31c845a8a87341c0fa804b13aa33ca07fc0ff012611dc22389f516d9116e5578b5d0d35111e2e1885b02e72b7c0b9440f87de1314239841681ff024c2ec80fe82e71f046d98cfe825b07cc4ff40ff90b203fc0b980930fda04b42ef81730a8621320b9c0930bbe0fd4049863d08d6111c4ef8a1507160cdc1998c4f0d5a05cc22d8dc482e7396c3af412d8126177c2e1885b102604b43e040ff82e617f4015840f01fd150e2e18c8a881f024c31c80330d561a6c5ad8c5711621a1c1e083c7081e19544c288b5020a006c4c581d50a860ba2207c92708fa347a07fc0930bbe05cc0498b6d08fa1adc3768d330c5a18bc45c88b5002a103c10581a505c20ba46d2810701fe015c16a800712fd05ce42c87ed0126177c6d68ab90f7a203c41c8173103d1ef60498a5310b6) (ReplayFast.packedGroup 6 0x200208bc0b30c7213a408b41ef91ae1dec396899f0c4d07b622584b707be23dc3bf87830e421cac371873d1882261c59181ef03da03dc29886c301f21bbc02241e381e61b1a08bc117100a088c3e28c5111c5045e0f18919022e1fdc11187b8822f2cc408b8b291c32116c65641178896045a0f1c1e30fee238c2418bf683c7238c2248483022f0f7c0f3871f0eba1e8c3cd8779181502ae42b8029897200a405581170abe1faa08bc11703c509162ef865a848711f42ec865a83c7078c358855f0ffe2bf4118820394661e9a0f1c50709d2157c42a87ff10a62e5c64686810f161c042f28268815702ac3f641978f1a03060f086e2815712e401480ab09921ac43388675035e03044ac872511a60e8c1cf850508fa154c6db865b0caa177c316853b094a0d0c003894e81831ac426486710cea06bc0fe8295018203145b6860914f902ae25c80290a0e13a4055811792fe2e0a089c00f17d102ae0f1852d090e02ac08b88290fee209c20682a304ca12fc2608b1b0f1a1e2c37e86e30ef61c041f283e30806065c12182030dbe044c365411787be1ecc42d40ab83c61fd440c881704ca10341518c8d16360e443c5877b0e0202aa014c4b909d2121c12486230c4a157c41d881110421fac225840b09b21ffc132855b10aa2e5c58d89210f1a1e2c3958701160e10ac122824305e20fac0148117154d156e26c87ff0c721a9411887a70ab223d4422440b8abe208440887eb09d207f4429840b0ab62c3443d861c8ab718e435689a71571102e42988e91076112c3f586230ffe258c3bf89b908161c84395855b085513664ac8ab88817188c0fe844b096e1f244dc877f0e421cac2f8842a8493213c25c82491046102c26c8813081627840fe887b161927860f183df0e5a1ca456c440b88161fb225dcb45122e197a205c81318261ab428e851b09d2102c57b8a8b004a1ab431c82b716a61a72205cd6f0d5a18e4205881d104e278401282b709761a740778b5288170f7c205871f0f59102e1ef81e30e5a1ca45e6840a9827120c4fa4be78bb216aa5eecb450f5d2f361ef83b4849312e40fe8249161a31a443dc483001a177c54a852b01d2037c51447b390f61eca124c24918d218e45e686a517a328cc5b64bcd924a38724fdc6a50c72269a26cc7f303fa321426c42498cba09244098d9d076a20f21f4c39f07b509266c787e11b7a0784124432987d20ca44fd4bc98356165a5e3c36b190e0db225cc0b310ad010e02184b908112ede0fb8bb6970300345c048fd8cf636c20c9c19311f919be3378a3489af1ad426b4bb7915a35725cec67b0c9d2e0623c808891f335bc47c492d865624b229dc53f0a75171626785c48b170ac42c541db83e2076a2a6c1f70a9927062b88d888cdf19bc4e04b618032338a490c4b912412cf60f88b3c8327064c5884a178562285a440cdd511010aae20a82aa96af18f46f241578abe055a59fc00919752cae2558c82942b145c66045138c6a2852082c6af020903d61f680f48753144c1d44af983aa380a1e2c3c511312bce0f98d2295870fcc61444658c86119253dc569186929261d28cda944b15b465949c78c7e32ba460c6431181244e11f891288a30b2422847e98a0e1fa24c6c4cf13191afe0fe8dd6870718c435f42ed87060bb245cc63f178d036606c8bcc8f2b06bc5e843b583c612dc5ab89c681e713d407985308167024c0598939109e289442d8adf0769111e24186570c5a127c62d8c5e876b1fb467f855f14f102ce45c8ac30fda02cc1da86b318c2289405983b50d621acc48989d91b621e3460d8a7b1172024c223872b0d621acc3ca822500be2c1c3fd47958d661e6c1118795028e2bcc3358a49169d2bce10582130c6a2274250444793b22b7c636855f088d2b666b78d9d10461ea46b8898894f722e453d8ac387ea12841fa863d158529ee3f68a2501660ed43598ab913b22b7c443878d183629ec63049d98f5e089440344d98fd61f9c3f28d8f09b1111e6038c8518462e74223888691a70e6430048b981660ed435886b3144a024c25488930cda22e4469893915b22b7c41e87ed109e204c6ce8823100235c422589d911861e34390862695b3120c32b862f0416050c59f49d187860daa469c3b50166289404988d509521ac4359885b18462b7c6b7883d10021ea46b889d113b1233e52983df0fed111e5798446917302cc44983b50cd21acc51280931172233c4698b0c95971fd4560c21b0f99234e0a288d30b21233e46789398c7a24e2467c8cf0fda2b7c4438ab914f310643c5493f8f9e236e10d87f6919f1f7c10d8806917328941da80b30cd2224c25486b10d66024c45c8a63161a05142c88555159522e605984d309520ed435886b3144a2ae4565863d07ea233c22088b90879233e51280b3076a1ac455c86b308d62b2a1dac0b3076a132446789830ce206bc56c8a0316560a521dac0b3012629e451280b3012612a426984d5076a256458888f1127e1554315865108d6120c56543b5812624ac05984d301260ed45978b4f11b505ce42d8173109d236e105862f0ca50ed62548a250166024c46d8b0d11260a340d481ad09a61c941da8ac102f9236e55c8a250126236c565cc851ade308c5ce8913088e0f7c396875d0f161c746d884090f5e01043ef4a79940a18b43294447888e1f3a512c0b30126))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a423586ef0c7a1f1e24685c30cad1bf6017846b0dfa18f41fa835d087a110403483370666066401284e300160ac40c681f704b218f41fa86550c6e0b640918b008f6b0e943014151801a31340c18a2f0232054412c47b382d6060a3afc021003e027c0058059031e0e5c098466f8d6619ba399c099038515b62b68c3e8387070c12f4723888210f4033833319ca30fc00546c98cc619842f78d7486bb0fd421e844106ba0cdc364470186d60da41cd83da8dfb2db4377c8e7005d1b561fa843d08820cdc19989b50d932cd4362c4a718c61282348c36905f2314a327c7b50f9518a62ef89388a6b14d448589008c4b189448088ba8beb135444988f1028a16421aec3f5087a110417d8b35094d0aa64df864e805f00bc41142798c521b120a6ca5f181d00be0a68647015609e439a8275005e1ab415a85ab142e0b840bb8d38805f0aa40a68279102620f42258647015607c413a820d007a07f4164823f005e12dc4c387210efe211c32f85f51ae21dfc25b86630cbe112c4838cf6805f053413c802f10b109e60a6864701560d7431c86ad056a1a7c22a869d0a36187c0df86ad056a27d417082e704f22d72337c66f188d0d76154835d1b5a20f44098859096e168e32f83e587ca1de21aec14d0c8e02ac3598c47051a224c0d4827b03462dd40d68af705c20ba415982b100e62ec45bb8025090628cc315862d0cb602fc5db835d11010aa60a68be7102605344ac864701560aa40f88275041a216401e883d089612dc4c3871d07cb233442d84f315c10bce25b84f30d0222544c342a9829a256415486390d5a191c05582b50d3e13a459481d88553213c409814d12b220f442d844b0aea2b7c279867d0f1a1e2c390877b055212dc59287d9130e080455d42a989e60f7c3ee81e1118505360a6882283c71c84371840703d607a44c741578bde325a0a6c81305e60aa432380ab1bc205341f28dad1572211c4278801107a21643c387c1089625942e381590efe1e0c0a589a90e7a07ac0f4815703c6168a341ca9b10b1199641c866510950bce0a686391002238c24182f28cd307ac36543e583e20a043528675165e082a0a6c2a907ca053432380ab1bc207c414086830cd2216a341c4c3112519a6154814d1bc2191c055828115e61a0c4238009157207c461585ed041604ac09e811b0d92234c5f283a3073e0a7c6d482c50d22008c3c683430e8a15ec2e18cca829b0aa40a683e59b5a20f44098859096e197c3bc88cd10b613cc327414d8552191c0558de103e20a041f2820b181e05345f281ad053e30ac25488130cd21a0c3af803d130e1c74466885b0d2313cc3124669889620f21f2c2a907ca15cc32380ab1bc20a040f8820b041a050c44981db14da21ec44e43e58c8e02ac6f0828103e20f940508b7503b612660cf820a87cb191c0558de105020aa40f883e510261264105812b181e05345f281ad053e30ac00584a9092a1a0c249844b03e21d7c01e8d710cd11a0e441883a8cd3261c313871d0e460c9c46686d5060a0c1c3128855109a1ccc3e3462595be1a0a24cc1f103b6097c00c8c0f17c10f9632380ab050207c4105820d0286224c26c81db18560e8c1cc809f113a0e7c1f2849f0c4a002a1f2c49907c9189e1ef89288c4b2a1429546238a3a21ba154c2a90c4618942ec856d0c62191c0558de119ca189c2b6856b0c62191c05581f107f2082c5f0804704fa0a6c18f8a810b2e0e7c5eb4627814218e40f8820b141609f414d851b0a3a1a440128261037207040be46258c4615b43188de1055233940a486390c8e02ac0f880a10536076c28e820900762ca403846238c8e02ac6f082a90c7207c431b8dd50282176430e45e5802e179230ec5910b260e8c5f045e5802a180a26ccbdf003602640ed440b83de1e2a154c64701563784205885b102607c435e85e509b20aa453287fa89b313642d042a98d7a0aa426cc62b134d0aa62798b9d0f1a1cac56f85e509e60f7c6b784d913120aa43cd45e58d7a13022d0c5db17b50aa622583df09e60aa44ce878b0f5a1764134455b83e22f7c5f0820d0292013400d44d9896e2162260c5d91255102e0f88b110502102c26086691632082a260c281185623c42fc85fb01321b2447f8b3d031a0b140758021060112fe2ca802b0b2112e658a8860890b2d040c7400383ca000a22dc51d057a1a7a223cb290f39102e3528b090807121468243eb84361ff21f2c5df001a120c5e3844687c7086c3ea43918ce22dfc33942f18436200214aca090f15099e059850709d2213c42d882310260f7c5648557108d09963f687d904ca213c2af80b309d20bc413382951045099e60d8a770902176c13342f18166141c42d42a388fa24ca132c0b30a0e13a41328811104221541ef8ab9159109962af80b30a0e099214ac3df159109a625b88d70ef6252462041ed828e167408b4181801a045e0c28181037605aa055c857109e045c055855f0fb21fb441181ed107a216c40983df122107b6059851b0a3a07b2017c959005d07b635689f50c72009415b869d037e0b9c17084831a75045e427855f016613a40558117102220843f587ff07be07b42d0885483db204441d87ff0fd602cc2748639104208940f687a710a61a9449341178fda02cc409811704cb13a442d8a790c9d045e31c81170d4a237c493824994ca) (ReplayFast.packedGroup 6 0x91c2fe88a480db1acc6234059811a05d41fa81df0c2601640108341157a25d4237806c83bf02340ba822f07ea077c1a0846b1579077e26981df139233a20efc89309a60fd431d8a0f139207dc44881df1a8208ec2128480845f0fd444c84a119d2077a0f7c5710015077e31d863703ee35045ab4175811a05d4319856f0ae2002c050861311322d04449417580b2008c0108175011a18ec2e9833912a20f0411781df0c2607bc004870912ba33320f7cdd518b222020efc22f0952023402c863b004600842e988b304860ce40ba84d5112607bc08686f70e1218dc2538d5503be07e40f88a2911020c1c6038d6f049e156422888cf0fe9093e407881f107234b43ea8abb049d08be02c808d0c76008c01085d312a20f0419c8175113212ec0058709199a0c941d1822f1856099a281c1e10fb112ee011802107f611d424f405980b21af4551808c890316f42db81c90c41119e31d85d502c216f202cc08d00b20a8e2b7857105460a5604685710ade354a02cc059011a18ec14a88930dee18dc44885d3066a2cfa212c8930dee0c1424a86e1080718846ee429580b205d4046863b1132174c14a863507f6002c1ca862110f60e0c12c828317ca054a1cac5b902c6047c454802480b3023402c856f0ae2354c151c4d31392002a02cc08d0baa18ec1ca88930dee18dc4488335054616f40b08058872b02342ea863b11320a541fd800b0e12057c2dc8621037e0d4e32b835303050a5631b849f09420a5444842a391260bec24a85b70dc2188214ac2fb013e09b62de87110b6d05d604685cd0c7605d4133c6bd0ca509962e685690c3a05040054175811a17342b4863b02ea008401188b304860ce468483c104ca07bc6668899063e23d46828a2a84cb15a42fa815f1b5d090e1e383c30b6d07be2698d0517dd05d604685cd0ad218ec0ba889307221bdc18a88910c6d05d60b3809911e22a742c7416789460c041ca8942811b023401781238c722752089c4a70142094c0ba40b38bbe2a4a046c02f005218f42818467011a1adc36a408d805e00a428180b30c7a0fd423384410cce023408981f1066e109442c885b108e2b7c14a8354822700bc01485030166023431e83f508ce11043338113066e0ccc27189f3001607dc31b8127024635640b3829f00da18a4136416783ee2c0412c8261034e2eaa089c3f50a06119c31e872306b900a60178647022600a413286b70486099c3f64113805e059c35b847d048a044c0f8873504ea285c69c824305d208346078107113a097a089c02f02ce1adc52b847d048a044c15982b103de009428283d70a92154425481071b5a0a8c3ec41ef8d6e090a089c02f02ce1adc23e82450cde07bc2fe84810a0a142401284030c5e12ec089802b0b16342c26383a70aa604d429d41138d6e11f41228547022512ee1ec853f1a161f24399801a8903059c01786b708fa19bc0f785fd09c6184c6998d0b080618ac317888304b2027c04c8a2f00361534452800b12220092201c16716c600ba151c813155a208c25d87a883df00bc0b386b708fa09142ec85470ca2003c31781ef0a0a14245f483d90a7e342c1728259037200920f7c47d0d6e1764328862f0c5609146998d0b1106096404c872f00362fe4593416783de059c42d884715be200442782178e9e1f020b3cde1005e100c15181670902180a0b3c02f1bc207bc0b382a310b6176414f847d098e0f6418f839906c62fc419385450c5a127c2748216854717642ad862b0545085e6b6878d0f161cac4d487bf15aa1ee43458431120a085c550416783de37840b388a304c60a0442c8dcd0ef2233442d835586aa20020b3c1ef1bc200bc23e85d90806138c2d0862b0ab617a41ec831f06da003c0b3885a8bd307c45ef8bf30c05156e2c8858f0282052418f84d882cf1684316862b0bb200bc2ad80170032131c18f859d03ba1bf42c78167093e17b42748af1039a061c56f867d0f161d543df855f0bd11686151802e8a8b07c467286371baa050430e41ef9bc207c4017847d0bbe238c315865b0b421ac44098921053e151442c89d9157218b441187a91ada0f7c227878d0f161cac3bd81ef1726373425484e904c6128444e845c92433784017892110b6177c23e865b0d6207c4471862b0b4217f46d68cd91ada1e2c3bd8dcd0cbe098c254820b13862bcc0a180a10016136418883d906f60e9a490c47d0bbe196c358885884db09b46be45a9803e008c6ea813b0b51151623e800d01160b14011854484db36b456f88590cfe1e2c3bd826d0cc1247e10f87d88a8b11f42ef800d0a8a2aa45f449198f520894327491187ae0cc423a8e4a91ef1fdc4c9879a91eb379c44048d383f2247a201c4c90805228e0f88259181e082a44dca230d01225643d88a30941220e3168bd9094121ee44c818d031221be536800a8f9307445ca44038d62100c33a46fd8722163c1cc801a890305245f043918b2606b42c7435595be24ea046c6b10992260c1c88c47050a34141cf88a70a9e15245aa8481021100be01783f50c7a1bbc28b80b316b211ac6c88441064e0cdc1998c4f0d4a1bf401282bb04e6184c30381c5001607dc2b682610132043403686290cae170c1aa808d1462211c4278c650e9a22fc42c47c7856a1a7a37ecb5b11351bbe01786ef016613a431e846b11ce1f1a377c02f0dfa)) (q (ReplayFast.packedGroup 6 0x1aa42c4418d83ee00940c688a104b11c1650389568def1aa457646d58c921dac3a18d928d930274362458f8ad2090c4fe858f0bca1bf22c3c58700551aee31f8619138e1a2e34d82b70d8115de6d6877b0eaa216445585768ccb0e6433b45ad809616b2123c56f048e00920fcc2bb03f2002a328ccf3099a133c248818902621b0230ec63f0c39191e1f785690ada163c1c88637149229b4447461d848615c42be460394121daa2f5c8490bde21722f4c38b06fe1b1400b8c748b6705842dd41f983f21b9a2d6c1f11bd209f40cf825e8b430bec535455b8c2e1c122a9c56f0c6d15465a487008a7f11ec32b446787de119a265c21b0f61045623d83ef17d6014408a847b10e600ac32b44679cae106a13fc63904fe30245b6405587de107c72b80550606132a219c51b121d100e15b86ba852b16b402a427f88ee27d211dc6ad0a3a0ae455741df8c762c720c3c24305f609b20a9c8f70fe901c62f6858f1b5900ce046863b00b201c4010851d057a027c22d8b5900661a94309815303ee22b412d83f5052a09fc4f2811082a7027c15e851d003e0084311848507f607c4250829505ea2732038c07100b2023431d86ad056a2d6435d8dea80e302342e980590476146c28b84e902a6023431d8395080607e405080250386186415d86bb04c6234c35281870372070424985bb0aaa15a41a989e5149e36b405081f907fa35bc038803b007a077c219880504731f1411c87ac886725c43bf87810e421cac3ab88f70bd60dbc5f884a9130e34721cac57103ee009445086190729100e02c823b0a36023431d8025049f1864005833514d508ee0a98059011a0f1412785d30475093e0468059078a00141fe80a111320094253861706f227dc12743c58576271a11dc08d047615c402c863b004a185c4a8423b80b2023431d8ce704750cf61ce83da8477002c11d82a3138e009211dc617067a16da0a9c08d0ba6016404686ab15ad0166046805902a615bc2b8823b013e03ac29d423b811a174c04681530ae215bc02c863b078a145411d84330cad0f1629f8403011a054c2b8856f0c66016431d852b14e2002c1e483cd01420f142dd848502ca23b45cd82cf05ea119a29fc08d0ba6100c35b8ad70119100e04685d3080513564498a5a8807023402c84030a7e0f2426a453f811a054c2b8856f0c66016411d8023001602841628484847714fc484823b0b7514fe29f80250b76002c2a6c1c111a514fe18c81c511a6002a201c403011914ee00f853a89ab0cec295446f937e19f20a9c05902a603ac046846f003e0084310863b03ee14fa0a9c08d0ba60164046863b0a8a0094151849302a618d468a4153811a054c046863b00b213542a2c3c9079a16da29fc5d3072914164118d9d085511be04685d30a0a11bc02c808d0c76120429f801f14e2124c15188d31a8114fe046846f00b2009404f80eb066a14ee4488485890a0982282c08d0c7611bc02c850909ab0a8c13680250926234c5e144bb837e06ec2dc4493838207142dc446f811a18ec02c83cd1895119e0c78b74884b174c04644038c76300a1c1c81917ba20a2180c6b71561016604685d3011a18ec601805884cf02841338898845f08bc40b429594b60c0400b8a58845f21042258826823f2acc3fd4059811a047c011822f0c6215bc2b8800b01422264253839700b2093e17a84e7031e03245ba4059823e08bc318808d0ae215bc00580a1094e22641cb8023004201646828b75148a28d4162422f823e016414f808d045e0a5412783830ba602341fa83dd0046008431d88b302be046439a833912a2181c1e08ccd060e279442d8d6f104619fc3c687210e56398447c89ff09e61d6a1c1c22f03ee22b40464295845e07dc046863b0c6e093c036849303ee134c4498d050316097a117c059023e023431d822e849f01646c1811e845f375412786371752002a08fc11f0c6208bc14a80a104cf1d244e4411f811a174c02c811f011a18ec15182b304cd0a8e1368909116216e208fc08d054602342e98059011a08ec31d85b91212027c08f423b8396188208fc08d00b208ec0fb811f04be0a044f289ea84a7179c3c7867e847718ec1278dd90c76093c11d863704a6129c00582fb0806072c0e38b0a849f0ff44cb423b8c76002c1fd863704a6129c17d848083bf199440f411180de0444076415383ee22b202cc08d00b219bc309822f0c76054c0ef823b049e0e0c2e988b2870700244ae8a2b02be342c1ce826586723332127c22f011a37540058c59048f0cf43bb423b80460bd431d85cd11661ed42c8858f02320e840c7889e845f33a404641df82a602340ef85d303ee023431d83950c42071413084931159077e04680590cde184c00585d30c760cd424041758d6623b20a9c059011a18ec44c806d052a054c25d800b02ea077c24f83dd0ba622cc5098a2b0e6a098c42c88470d9215643bf85030dc5077e011863b078e090c1bc83c30baa342c5f78b0a82eb12ec44c808d0c7617344598a131456164c18f8d0a82a701640368899011a18ec0ba863507f6002c0ef85fd0ba612041ca85b30c4206fc1c181c5112a096424e82751a1609dc1a7818302a5077e046817507f618ec44c8265165227aa0bac0591132023424f84a1013e00940ba8891115a002a0bac87b00da18ec53682fb04ee120423382590b9a) (ReplayFast.packedGroup 6 0x1b0430381f3040a29fc00582df0b7e0cd40ea8b3f027e170c3b58859117e211a11acc9f1a5105160a2817c83f7173c2b4839083a30f0c17d86c4839f00241bf8b990786270209fc44908f219240078980826b2d6c07186a2821701240dd81350e82073c0e881f119e609f4085818d027e00920e8c049026a06ec19081cf0e8207c41f7849f09421c4c04f81d1003209f40c6813f0bed07462df839903a205045ea41d194da354a09ac27f10ae06ec024813506260c740e88cf3082a39220e8c31d07de37dc6b18a5c826b06ec09a8cf3099a358c0e880a10b5907460dd81f1026a33cc13e818d021609fc0fc804903a2327c0128881001618ac17f89f907821b5c2f0418d857630b209ac1f9009206ec0e881f107de127c2508d07013e04d400c827d02ba11d46b1800a82bb21ec5c5413587de128404f849f18b61c4c5968d07193e07c413f85bf06f204d42f0886f114200940c6815d027221ec13a81290d8218ac34f41f9809206ec64f85891a5107460f8827f07de18fc1e28c370ae215bc0e889f90c4607de30b802483a3133c683800a827f008c1908ce511020e4409f818b03ee2ad20e7c3210c7e173c32341bb84fe399442b410b857a027c5a04055833a0b7a024c27f10ae0154190851704fe042c2548cf3099a133c0248c79193e05240dd81d119ca37d43a587950b2e170c324876b0ef632b40e78d5e83a305241c885950b8617742f686490ed61dec32f8d968377124467981f104fa070c66f4049821633cc26784a900aa0c8428e851b0a2e09fc0dd886900921d945d88025056e07440fc86490b860b7c3ca8bc883f31dac3bd8e2710b101260dd827f0216133c25480550642145c1f78479083a01246728cb90b8617740fc86490ec608d454841f98ed61dec7138d96839f08f440241bb821612442668cf300aa0c8443482b502621b9c0cf81a30c661652085c05506420fbc436871308f239942318d070216395c0dd8ce50df906ee2ee8a8c821701541f78e650a3a21b423c832108c6042c683851b03e206ec15a827504b2009467281b90c6e1a2417241bb87de015443684791a51053e31f85cf0b1d015613f805510ad04761d68a070c0227b40e740558a3a146c012827f03761a340fd86990d26147428d851707de18644338055029e0c4c18e8aef023a129425481f91c021dac3248765178a2cca08ec039001607cc31b811d09fa2f7c0c6414f80aa09fc0dd861910ce1a340fd851718f219243b5814f095238020fcc1f10dcd053e02a851704fe31e40dd868d03f6186443386490ed614742318c9f021606fc34c860707de1c4c0a78e5706de0b9c2bb414f8df634a202ac27f037618640e2868d03f617f428d86990c0e145c1ff848700aa13341ed830b0626104c0158551029e1a5c176414f892233cc0a781f8861712a40fd83ff090e0c3418582ec861b1244266813110d101560dd81c50c321a340fd86990c0e145c13f83ef07fe121c02a88d305da1d940248733162600c45c08a9880ab09fc0dd86190d1a07ec303851d0a360ffc243805506260c74577800b061a0bb42248466861b26ec0c642ed90ce2ae432886491b761dac3b8838d0ea2213c2cf82eb061a1c3438b842707620bb2213c7551b5a179a0fdc4cf084e19c433a85c5035e18020ddc51d0a36009473281bb099e1244266851707de07ec24781f5009600ec5998a82891f06ec0fd8e6519e6123c18982ab001607cc09e820e891f06ec2678e6504fe36b424784a90a2e0fbc63c874910ce0a0a3a4c63f070f33a41c386f79a6a18da185c44906161d9234bc765001a2b32328c8670ca10a5631f82948ca336b4141438799d2272a185c8b71b5a2a64006836d0b860a0e324876d10b107ee24884cd04fe0aec3288bd90d3906ee28e851b004a145c13f83ef1cca34640dd81f51a0e012c0fd8307063a2c4c20d8097068a0d6400d81cf1b5a1d9414188670c921dac3a185791b4e34ba141c5bb02c22a320e7c3ad169e33820ddc2831cca14740dd831305562c4c0058bb903e608320ddc6970bfa09fc28b83ef1cca3464141851d082e1c4c2318e570216316c0dd8c57056e0e1c2f081d3039e1a2417341cf856e0fbc0e781d3001628840f981270c6d073e13f83ef06060dec31b801b040a081c0e7869505be1d3a0ddc3ef0c7e33a431b876703e6081410381bb0382002c12781b106f60c2a34bc3ef1cca0a0c37b89b0870f0bec5404375871a0e1c29742958bae058412785710b710a162ac884a83f7155461b8ab880ab146c1ba83db050609fc1f784170e260a1422484791cae0314503805506fe0bec33b80091b5a1d2443386490ed617840fd86370d121a5c3ab81d305291d5e4ca8d7a8e9f1b0434e45e18bc22f5a3a4c63f13d10dd600b831d05090a0e28e851b004a147428d82bb1cca07c41418bdf031a09640c484d8850709fc28b83ef1a321d940f882830576121c18e8d070e922ae443386490ed621641ba88468e9333a461b47338092309a2b0c2db17d90a161f7841717761c4a141c561118e30ac33b8d0505060a1418e897b158634a22b0c3ef0bfa281c2b08d19183e34a22b0c2bb0a3a146c2b085c506fe34145f8818d001517161f7831d073217142524561800e0c4c4bd85c50dc10ca62b083288e5f1d2c005472392ca21120d5c8f1003619dc0d585908b13))) (q (q (ReplayFast.packedGroup 6 0x25e0088103012e21a203cc07910ad033e42e855f07be12dc42485eb199e052c3bf81eb03d21cac0f1814f0dd21b1c27840798072004403c80cf031a024c0b2842310c6204c42783df003e008c0cc8711037e216441e87ed021a157c32483b50b9206e63ec88d10f810666427842310c601bc315862f10b206643b586490b9208843e08bdb0fb106661ef8269188a1f9a0b2c171019e108c01c807902c9065616a84a0831b05c403c80cf007206340ca884f0b921f040cc8801143239920ccc039002201e406782bb0c2605c40c6819519ca213c2e487c10b52170c16482330d821f6435081f11676051c0e28a2504b21e546fb8592832b00e403c80cf02e2108c43181950c921dac3bd884f11ae0f7c11f885913562a8433189870cbe2dcc10085f319ed065603c803902e2108c431801105760b24360869f0d4218bc0e2825904c619243b5877b10b226ac331418d884605964318867107a19243b5877b10b2333c423415d846a214a0a7c4f50e0d033e03c80110d7501e60678079024a200203cc079084600e40a780ab10c6219c324810d0fd9053e00880cf1002025e15d86a904f61a7c3178096821b213c2af803908321daa067c079019e108c01c82270155033e0678856820707c41408096819f0aec06781c517ca0b2443440cf85760b2400886a30c5e025c1408868813b316c6a3409782ba0634449407991722004011863f0c3200444e381c7003e0f1403b88b9044e01e41fe81990d8a0b5404b810d044a088c3d58a2d0f8501e630c8295080101de003856f0b820fec17d8c7c8023337c01c814f0022023435684028023215c28b88230a2e027401c8863029e0b240d984e902e2040c41e878710b2213c2af807710ce17243e081650e521ce43818b210a6214bc19580cf00f200420b2c3df11ae1dec55089870cc600f41318201176a1f6203bc3df19d61dac3b887690ee61b4c46b87510f121cf4483898707721c0c03b85308207053c01c851710c602740928867157219243b58ac70d520adc13d80b70ce9027628b882310ae05c40dc8039029e186431f851710c60adc0818ceb032a027453d8161153102762e18acd03a6058404e410387be053c45c86190c7e147428d851709d200e43b587690ef61e2459083270216081413685550ad2040c3968dad0cbe32146de8d75032a0592102c3df1172170c2e78dad040a197c6de81651ae9081614281028373215c0b8814f056e186431f851d0a36081467585c3072a093c46980a1038206e44448a7b013a2a62102c1710072053c45c86190c7e145c43182b709d21da43c48b21064e2a1c102824f0a9a16ea102c4e90ed21e24590832702161dac3bd85cf0bfa36b40158205159e08f64b9883c840b2a1c0f888890142081203bc0cf00ee007211ac8e90e45040e67d81031b9108166ea8ce90016170418281c1093609820a7c51709d200e414b808d0066053c409883d1b3a208c42387ed089615644f2871f0f51053e01c808d0c3218e42e6856915a2053c2dc816102c62b941a28c3283f31f9c22587e4829f00e404686190c72053a0e7c9e5183506ee4918824829f147428d814e832b05c430c863f0a3a146c28b84e900721fb40ca814f108d065630c85590b961f0408583271642106439441718072204a0b2c6490ed6156455b414f8ad229ec2e7816304da375419a8d208217175c2d941098cea1c1433840b79126124437040a383a2129a04ec17d145e0732037c68b0d4501262ee89e6807309fc1f78039098a141c23888dd093e01244fe802107ae15242a586af016e042401b8d6080931d1c01cc27f10ae06ec085804900de00e413f806f0642012408581bb013a219c18e80a3060e18bc320814f095238043b5864916661d920a7c867157236b41f78d190eca1b5201cc09d06420c7405183ef007213440ca8e6316b62efc63e403986420fbc24f84a1026a00e46ed8bb914d1027613f8321063a028c35d85fd00560aac18983ef029e1344209809d18b612544fe81cf03a233d46ed836b1c4a05c40b2409d8c7e0fbc25381f9013a33a437b41f987de129c31f802513da369c2ad414f8c7e127c72189fd1c260afc30e813f916a04760fa820c81470aac1f784cf0942127c135811c80df06ec085804903f201bc23183ef0146024c09f862b0dfa0e44679849e827f024c1f78527027e33cc0a483910b2e15ac3ca872e827f0fbc25081350979028e31f814f0ad2149c4e5877d001501be0fc81bb04fe36b40378867027e12a4051864118f20a0a051c06f027e1334254827f10ce07e408581bb08c601241f7819516b62efc63e80a303a23804664876b18f219220cac27f07de1a6c35186c1059e0adc15c8a69004a246c00585730ef904fe13f886703f2042c0dd8c9f00920fbc24f84a11a0e12f438c8b2d0e26316c010813516b61a8463c862f0d8219243b5877b10b23734131813f18f6178209fc13f041604e453f413f8afe16fa037c27f03f217f408581bb193e01241f7863f0d76278c09f8cf3099a081430b8025046a0a1c15c869f047a12540e78b47032a01bc0768a8d05ba0c2211ec4a7013a0e1a11ac2350375081613f86bb0c7e0fbc34d86a30d820ae4167824714d2002c2a18760827f18fc0fc810b0376327c024827f07de127c2508d070e321c4c20b8c5b141a33a434f86a30c6e) (ReplayFast.packedGroup 6 0x24c3438039142208ac45a87b707ae041400d81d502861c6c571817c82070f041e380210022141c6c2834d0a9d01ae06d810d0022141c0358a4302e20092035c0db021a089c0358103004a11543fb410381ae01ac08680db044e00e400885070126040c012862f0c5611543f087f50ffe079c1ef844d154221a46cf876b17b625dc3fe41038c3e1a6a035c10d044e004431f806b004a0ea43fb406b80720044086863f0206141c06d869f00de035c03583a9004901ae32e802500d621a46cf85d113b616746ea8e12820700941d487f481af036c08680110a0e049406b83f51486044c4eb40d7844e0434037803901b6053c008850702ca204c4118801089a0ad45b7869f0d4218b430383c70206127c26388851a162fe412c819f01ad059608680db024a00920a7c125029d044e01288b1078e385446584a708d22cd2037c06f02262162092c0110a0e0af404f845b110618b426384a0822700442838113036a004428381250d3e22840088507024a1a7c26487e9078e361412589828227044c086814f88660092089c0110a0e049434f84c901c636a44538cd6821b00442838113029e043442b414f9486072c4eb410d807200442838113029e05940cc80931026213c43882b70d3e1a843f688230c5a181c0df81c9021a11340818ceb0b9208840dc416590ae044c008850705761a840e2869f0c5e096431688711a1609d4263849f07260d7c23f8236829f053c0b28858833318fc30c869a82cb004428387e90c3206d20a7c1130022141c15d869f10b2049631680110a0e1324502411390ae036e00886af10e1035e31584be80df004435786a71ac901ae1ef885900d6079c4e2406b94ce37343bf82270dc615643fe401180d600e404680110476279462b401181ae01ac01c808d00de0044487802481af035c0358039006601bc35682be81af01ac31c8039011a01bc00881f70d4501ae03588568157027c362406b80d602ac06b801106c2275c0b280db07ea190421e88cb04e60b3c010846d197a257c1068e6481af035c0358021015619041fa801101b6074405580110c82066406b806b029e19041fa8011022615b41be812483a30ad43098cc8833302ac00883f50c82036c0cc806b00421b920ccc03901560fd406b801118b201ac010806f16720d0430b8247056a2704092c06f002200e4005889905ea063c14d84d516e9036e055833700d5035e06d812500d602ac00880d702cb0d8415640d781b6049403580ab0c8200441fa816501ae10f20b2c64107ea0f2c1e1811304e5036e06d806b01560044010806f02ca0d841e98c1d04e5059606d806b004202ac32083f500220cdc37240db8156004403584330d5234a41fa8641068211b421e406b81560044037802502e209cc035861e81af11b4694406b81ae0044055806f07ea1904012817102ca00e4102833b00d628544708ce901b601a407085e909420dec27380c9018e3994546821305be05bc460417187ea039c07180a31195059603780ab04e6004430f80d707ea059403780ab04e60044320861f0d3e1aa4012833f17c6238206bc0ab00de19e413980d70c3e02ac008806f07ea099c33c8039040a009404f86c50942002417a875e81af004403780ab0c82009404f83f5094e0744470806903c634a2055c8571046035c0088171012602ac01c8198846b313408c816a82bb2ae43f5828902b908ce2ce816a8333218c40987ed07be216442781f91356157c0f38e6518fe294c2f68199185d05c601c886301560a5c06b881300de216441e84b7056a399413a81f104b205c4111cdad10ce274a0b8c735028205240c740d7844605c4008863f007202ac06b8e65104620f43f681e7046a15a411582330f8108d66d688470ab2052a119c5d113b62f6c59d858f0c6a17941d18b6a81af004414b863f015601bc4fc86171cca09d40f880d6844702ac42c40d781ae0092102c63f029d066618381470b2d035e04f82bd04b502ae01c88630022035c0cc812503c602ac0fccab910ce2b1c4a641e38d520ad413d869f0ce618bc5fc8893188d066606b803910e202ac401806f0022066435f822504461f6c3d587c303e20a0410680470416050c09c88930af9066630f81990049073e04c88f08333027c15e86a30c5a220c26984a081af004431f82970d521a7c4878c9a80f3339c44040778ae2057c459406f80de004403b83f50072077c0464077802200e4037808d138e071c03b8039011a186431c863116bd01de011803900de023430c8011138e071c31c801f006601dc53d89f71b5a06f415b86c5011e174c15185bb0aaa0c9c03c8199039e035c40281e702961fda06bc5d313ca035c1a9823883331f8c6c787e50fe207e427b877f13ca1cac4b5879880f301e43f3406f80de215a0a7c6c10d3d025e003824080f321043fd88390bde035a037c097029e004435d80791046190403781bf0046007c3888607012606641fa8859109e040c2af82210fb223443e085c90db219220c6c29918b602746508362829f004404b814f031a0f4c3548870833319041fa84491b22110419985e8831b053c32083f5012e007c0118011138e18640e3807702cb17a419d88ca829f01e44114097857600e403c8097104609cc303864107ea004430983c5107a204c42c8457020633944bc8e648207219c42386030c91)) (q (ReplayFast.packedGroup 6 0x218c0c0408380ca00c402e800d01a6294401c8113029e041c08088e30106009419b8a9507960ef4039836d000a045c0b581430306006c16e82d1063a1a844318148810700c40898065001a074c62681830272020c0338d0c81a70194018800d00a2011c026807b01a6396c03f8369066601ca069c009027216744a5802500e60cdc629407f9cb60c4445a801b03aa04ca032c031001a175c64a816100ca009419c811306d60da402880471cb60f0418a8691121a01ca032c5d7001a3254018806501ce03f40058a51066a01341b58369073601f645a8865003500c6006844908fe11e423680d30bae32540188021032a098c1458199116900c600680d30bae05840b2807d007201fc236847f0906009419c8031116a06cc109816f0b7a18cc6d341b3916a01cc0fa89530d720ba2018c0d30bae0034018819282c305840e9818283330174032800b19d20cd46a883fb02f9065603e80d30bae00e40068c9500fe084c092802500ca039c0058ce905be0cd40b785bc83270ce401ac3d506cd00c603e80d3031a175c0068c9508da11e423f83110742002c0fa80350062254c10682990892098c02e84a502f906360c68dee82cb11b423c807d08fe112402e801102ca084c131828b02f9063618f89da82cb11b423c847f08920594131828b002201740bec859029a1dfc3958171906220f45d0882282cb034c2eb807d0072003464a807f08da04940b2816f02e20b7a0b2ccf5004a01940058ce91795034e0698449090611fc03e847908da01fc006814f02ca05f43548213002205c416f81770303034451f822310ad0346429884b10ba205c4138841106a25dc25584eb01a105f6171817185720474039416581a60044006814f08da11e423f848308920174131828b10ce0594324885682cb1dac3b4877b0f1205344138841174220d20a6ca3f0cc5034e006807d029e11b423c847f090601740a6821304c60a2c069414f8bba2232069c8671046204c41e885719d61dac3b4877b0f12034c624414d828e11b423c847f0906112402e814990ce208c409885707be33ac3b487891ae210b20a2ca3f095620d2099c7b3024b008c00f81d30306242416f4113801a29441b5836902020e6c067c8b51a92006a041c16b0046007c0924039801a117401c818305b20b5c5198a5108da033c322800d08ba00e40c182d70106074c317862b17b6369c107813905960b645198c2514a2033c099802508da01cc003811315022e7a099c46d00ba18b4315806500163544193886701b7215c409842f1045033e22e800d0072060c16b8a5108da11fc0418c2503a618bc107813904ea098c6d389530c562f6c316863f10b6033c012806501b6002a067c339013a16ec30383cd071620dc42c8a3f08dd00e6317820f0272117413a8da712a618ac5ed862d001a05bc01c860914a211fc067863f02c216d46a8800b020a0b1c35c82e6819f18bc1078139019d00e6317820f027211746d3800d020e03f416682db146604cc044846d007205ac01181c90c8a004429286a0807300343178da7041e04e408380fd08ba0b6c099808908da2e044a9862b17b628cc13a82630c7e05842d885b510b600940c683d51b5a0f3c27485230072394c44d4133801a01fc09981610b6a00941ea836a826705ac0118701087604961a1800700e5033e3178953001a1824612808314a210d4224847f0c8a05ac00881b3019e216451f8222819f20544288825019e20fa089c10508ba18bc4a9862b17b600340e982d905ae00945198c25010629441ea8867086a11fc1b383070b5d043651f8858820b0194081c0fd1459036e19a8d5081a311343b587690ee6235c3c4873d1402352c2978307174d02de2ec847719a9028614586b30ce502660f8820d17c2014c65b40798c7629ea035c85700720a5c42c84d7107a01ac409845701321da432485c3044208b411587d90f521f042ce814700f2060204cc4d7107a004442d84e9119a1e24733890115c219f43408a4104f6183c308829f0d9e1c5404c8505163e028204cc5690022146428a8643004a283c05b889118860cfc58281cf04b901ae14b803910b201ac73240798ad20a2c4ed8a19176a17d45ed8aef0c6a395a035c4cf07de0a2c03586770c5615ac2c285270e5d01ae26783ef0516064c33b832306362bbc589858d11e237d400580fb013207cc27e403990ae2164274801100f200e4433806b10b6213c41e88131bf2240203cc29709921ad448e8e6480730a5c0358847107a00e42e185cb0f8201e428c8515004a074c0b0822d030600343d44079908e1564008885b09d229c46ce8ac90fda09ec11087d903e2291c39a852b029a050c09c8b751126136403c83a3185500e640984570ab2004442d84e913661dac3b48773119a1cf47338681053e028432180d100721f62068c67d0c1e2904308887f0e86156409984b501a102863c48d9d104610b410a875c807307c447f8039141d01ae1f784cf045a08843d48d190fb100e60508ce880230044035865900d600e421240d782921642037c5d1167501ae42b80110a0e036c06b806b00de0d844eb406f9046043403780db01ae01ac4388433020a1134008850701261a1c11087d9116a040c0898c2e82070084008850702061a6c5be819508b9044e32e84a9110a088c0ea82330289041600885070866) (ReplayFast.packedGroup 6 0x1c042ee85df015d0366018800d0112011c033894701fa034c059813300ca03bc028803d01e22554005833505fa0bec09f80d90bbe036a06cc031128e0034044804712aa03c4028806500ce034c07e80b30266002c19a82fd05f604fc06c802503a60c9c077803d17d2045c0c1888d07a2082410389090382095c0578ab90b5620dc411883d10260f7c427844b0a6a248c3f9413f80221bbc089849f18ba2fa2099cd0d087d034e03380311a6e04cc033800d00620224028803d01e2255406980110dde044c431813f03aa006c1ea837906da0c1c1d0831f093e215c433881307ba250209fc133006200344aa808900a200443778113008e03c40c18c4d0232002c0a381431baa0cc43488d51003504ce078800d0bae0ce41b583d50036041e0a181d51899034e0118031128e03f400680d30bbe28cc2b082dd15e61eca069c0650062251c077800d0112014401e895501b62234057c863107a219c05780d30265036e43185c3026620f405780d38c921dac3b480d311ae1e240a28809101610a46a540af90c62054419882519f2051427586d080cf00c4006808900a200f44aa8067152a0f241df85c30bae177c0898365060e02ba069c76b0ee6235c39e81450a6228fc40b40af90ae036c40940678062251c07e800d0112011c4aa8069016634340068031128e03f405989550112011c0788067015d02ce09c81ff004902be00680310112024e023800a80cf01a400483f70c36356c22186410c7a14a405781171aa22952032c031128e03f40068089008e014407889550516020c005806700fe019400d814303aa313410585d70bbe04fc31a811300d2041c294407f86660cc4034c525002214aa033c00d00620224023805101e2020c005895500ce0cd4034807b80221bbc66380af0286045a034c031001a022402380510106002c4a380fd066200940e98333066a25540348909056227bc059886300e707e442b40698062251c0068089008e03640288083001603f4198802503a60ccc19a83270516255447f82e10d521acc41b886300d2051c55c881303f203840dd87ee80d300340188089008e020c005833312aa251c07e8331004a074c14582e10d5220dc19a8c4d02f6170c0aa868e80cf00340188089008e0144078808300160a2c4aa843f00ca006c0a18af90e6a075462685d702d6070404981b1001a05ac01183e9134200f462685c30bbe218c4098b1701c2250467c406586220d941ea83e9073a19da018c00d0062019403f85df022601cc033806901e201ec145808300160ccc1fb81490a263324105862b0286006c18880d306c90526018806500fe177c089807301ea03c403d80670106002c19983f7020e0a2c034800d027e009429481d30d6a1c6a09fc023077e05ac1b28af912d9041e14586a9183e277c339850d012f0e94270407b80f600c403f85df00ca01cc2ee80f500d2019c08985c303fa003403a816d157217f404b8bc50016041c09c8357068e0a6419281ff003200940a682b50a3e04fc0c88ca3079e082c1ee860704c60b340a4874d02ba18c44b4415d82ba34020a6c81310ae138c1e7850b107a26cc3b5810d1c0104fe28f89de812f00c4078807300ca01fc2ef8113001a002419983f7012e034c1b28311116a006c0a18af90d2a05aa078c04d02022942069c357060a0e4c1dd8380812f01cc1fb833300d2019403f85df022600c4006862b0c660be404b8365077e009448482b715f203c4294407b80fe177c03280730bba03d403480670226170c018800d01a6041c19983f706ca0f4409f83d907aa0e4c012830503a618ac04b8dad09d201ec16f826310b205343bf86d3166e204a03dc6330aaa170c077807b07f20834095826302ca1d0c3bd857b029a212a0b2c7390f0e14cc41e41498ef6053442c413f806204fc5288101019d04fe026807b00f9041e5e2800b027207fc012833706ca0f5471440d380e601a40338065001a034c03d8101020e00940678311001604e40ff41078046041c004831102d62be400d4107978a33b2069c07301ea01fc2ee8347060e177c03280690226170c018800d14a200f4026807d0622396c09c81ff004a204c42b80d301b720f422b894107c220c2069c50b01a501ce01880db184a014467780fd083a346403983a1027d036e032807f0bbe044c2e1803100ba003406d8bed01de041c099c863107a04cc40488151016222c5d0413390c620f40998833104a33e42758727174104ce32487690f1205c2089c011015d036e03f85df0b8600c402e800d01fa29440268113064e036a089c0e700fa00f42ef85c300ba044c72d831106ca0f441ec839d073e0e4c5b88133051619da099c8630265044e073807d01d2177c2ee85c300ba002404180d310c6044c1b283d118b60e745b88133907a04cc324876b0ed2235c3c4814510122e84405414581c205142044133902a20cc4128ba10e6e2caa089c08310c6002402e829912ba2dc4579826302f903861f083df1035034e1ec836512ba152a041c13903e60a2c105407f80ca00c40068083004201a407e888d184a01fc0048c5480ff00c404180fd14a2013401e8c2500d20194006888d00422fa407080e71cb601fc08b8369040e050c104832705f6006c1ec839d073e2dc412d86771572034c2d58837102620f4411844b07be189c4918dbc81a7)))) (q (q (q (ReplayFast.packedGroup 6 0x19f40db86808107176c2d540538f5228cc3e0404d96a2166400a804d0c721a944fa8c090ce619d400783a509ba2d8420884150c6e014c1ed8bfd06c9014e4c2869d079a1a7a026c04d0c5a302431688d916d901360268599041a014c04c801900962d441ed84c30016082c6ef81ad001e19cc5f4808314dd013610680530132012c02684c30015026626e801b0cee0e8c20b404d802a16645a883130662105c26e8ddf001e0da42e18172802b04b404c8005009a1ac409c8015050207c404c802d041900560f8828104be076c00a8019034613846154139813207c414089f0825b026402686a500b2050c44c8bf115de341a07bc453133903ce07b84ab165603cc245848907560244177832f0de5026602381f1050204fc6158099025a08345038056825b07c4140820d027e30ac2fd82810132011c44e812d03b5026609f8c2b050204e42fc80988273052409f8c2b08ee18041d1898d0271053e23b898c829b105c20d83a30b7d052609f8c2b0502006404c413f809a1a9402381f10502050c5d7813f0932137209fcbad180901361408675027e01340088143899e016209fc2810ce619d41d281f1000a2eb400d8b3d005a2d82026c2810ce619d41d281f1175e068c5d6801a808f07c41408bcf04160834019804d008e04fc0cf801b028619cc1d28674828707c4140820d008e082c5e78033009a04fc08d819f0d661a9451b81f1014a070c16289c2827f07c4140813e827304e40f88281041608343b08c0f00a604fe6888be4827307c41408af31bbe08340258053167a029400f80e3031e2f92099c72b00f904ae54a8700824b1a94050828b13ea307c095847d024904ae3528639124d049609282e3155e030c545412585720adc5d882e90352075a08ecaff003b0074298411780be2e34583410789d62672082c0b70e7d040e20e83a112dd03a6321833b18a61a4417b8a6b0b7a11940e4850e8163190c21c80e904d901ee60f80a1140e025a022c63b0ad22b44013c6150b79004e35b847d048900063bd88d707c22e4432f8407033602c41c786db0d9a004c378870f00020114100856500f500060008027061d01ee46b803f00f61b0a080c587081d03c61d084e481db11cc28040e1802a139206cc90b1819034e5818011019f033c070880881a32d0c4898e5c819f03844db40b38f3e20744cc87f68153197c3318385015233da057c4611439029e4438e5d0cfd02762548bd281070bfc32540819bbe006a03ec05f08a62e8203dc1e50ace1cb2039cb5117d61e54693406796a201443368b4f063a108201cc24306fd00d600d88f10bfd00c6032847900f602bc039801b0062019c00685d702c211fc01a8047020a00940c68a2d00720f5419c809d00fa098c13a82cd05b602041e784e90d3a216442d8dcd126a399a040c07d04ea098c00680670bae058401a8047020a00940c6807b0c0e185c42d88591b9a1de44668cfe80fb00d4023811c806b02bc039801b00ce00342eb8c9500fa2f0c01a407d8622002a01ac0af00e6006c033800d0bae32540b08031001600d40818065010200f405780730036003403385d708f211fc4ed809d00f60584241856f006a272c06c862d0b7a01f4104816f05be0ba415c86b880fb019423c807b08fe11b410582631b5a1a0a03dc0af00e6006c033800d0bae32540b080b300f6011c005833506220d9a039c0670bae041a033c0af00ca11b423c847f090600c4006808900ce17741ac835100e6033c00d808115f2020c3de807c80e70a2c03989530ede07d400580d9072e1992039c28b0892020405381d305be0ac403940a7808e020c005808102260a2c224816b01a2034c29180f10e6a082c0bd80a70c6618d407682d3154903c60bb82df056601ca068c0470106002c040801905160094052837701b2082c0bb80d105bd0366319863506090346145817705d21aa40ed82c680cf022414580af00ca11b4241800d00ce07540e9801b00f6011c0408083001602cc18889a3006a0d9c17e80d11aee034e35482b905c50346103811680f70a2c018800d12a628b43b781f501fa00d4005406781120a2c057806508da11e423f8483006200340c18c4d02aa051c09c80d112a628b422e806703ea03f4069800b14e201ec41b88670d1d03466268139001a060c044828b00ca0204092816a81670a2c1ce839f0ced0226044803d00620194224848308fe11e4236800d029e28b407780f1016604ac43380d910a6212c42e8817108203446e1855700221dcc5fd8d810e7a101429840d9801a022401e814f00ca120c433847f006228b4077847908da112406c80111026215c41e89b3096e1dcc39e8d710a6103660068089007a053c032848310ce11fc018844908f211b451680ef107a215c324876b0ee61dec39e80d881e3170c089883d10ae19243b587730ef61cf406c80db902e209c41a84ab1289036651f853112ca20b201ac311004a0cc401a40d380ca11b423f8067004607240e380690d4502ce0188a2d04260b5c62640af806201340808a2c811300340a7806508da11e423f84830892219c4098857104620f44d983df0ed6235c3c3840880cf003411a818280cb00c4006808912aa251c01e8051008e03bc07e806500ce034c059813301b2036c05780110dde044c38040db81a600c44a380fd001a175c0b08024815f) (ReplayFast.packedGroup 6 0x103c07682ab010a0c745ef4085807201e423980250bfa103c01580ed098a2c4c3c980c50dba021414e81a71899029e2398a1a80f3098c0088059004a00e441e8077015e01e204ac461143501e66d6882307ca198203bc02510b1016601c8477170d001e1f78007094e376c6a24039811a279401c400787fa001c01086c8807302345c3847d004a36b400880590072206442187f3109a21842ac81e711ce052c4144039804a36b4008805911ce06943bf878d1cce360411e8812804b009401c8c56804b00e401284d30992224c14686b30e4a015e0d482e905c203745d8402580720092024cd711b3a15645644039825a2794046402598ae00941fe812d011a004414686b311da19d4502800f0e4a229c1d1839f01f626bc4768265156214aa012c12d011a009435988ed123a2c32012c12d011a33a401c863b0022016402b85cd004a23c409781ab0cee164431b858314050096096808d00ae173467480390c76012403b8009004a151445984a30242284c05c80bb04222462012c12d011a00e402b8ce90092003c00b80a707b626bc096803900ae023403b85cd0c7633a40248079093e059c31a8095004a05840a08b0c80f300e4096808d19d2015c03b8009014e173405881091ade004402c84e900d229c407d80df012a0c641ee80cb00f203444ec8c1b007a284c340895b15d21e32084c12d011a173400880bb0cd6128c2c88a7102320c6403c40b1825a023402b85cd15ad029e04686b1156101de2e68ce90c76002c6ea84a501f6127c05d81550a8a2c2419f8076809304b404685cd0c76004405880491baa129407d849f0176151458480778d6201a2024c5cd0c7604ec03b815f0e12012465a83490c4212ec0bf4057825a023467480390022016402b81090d62029c50386770176128c25283f507f629c4005831903322c32053c011025a016402b81090d6202346748039161a04b404685d500220164097863b141e18dc0888dd500ee057c3108cb480af00e4096808d0c76004402c814f00ae04bc0538875022d053e00b8a070759029e01c812d011a18ec0088059025e029c08bc00b07f6154a053c039002204b402c812f00ae08340968057011a00e40088059025e22b468b801b0ba604b4046801100b218ec2b880a7022e00842a2898a822f18ec24083450cad0446008801f14e2262a053c12d011a18ec053866b0ca5029e096808d002218ec2b8800f074e195c1a58193090100e6096808d0c76004402c814f0cee0a340c38039002e0dec501805700162f1443a8011025a023431d818700720de41bd800b0ae2053c08b867700b20a345018bc5141e22b424e8497002e0b0408880250926058c0cd89d90c0e029c0d8c78d034b1cac56c4187825a10920a7c12d011a18ec00883990ba600e60a785a103de00e20a7c3c70c422e6400f8ce9030d04b6096814f05562baa096c4cf00da20040968db882d3071c0b44165947e05944b1419b839a04a40d281dc8333057c65a4197906213b424641958f4e20bc41d8b4b0fad02c62b4833b15a21c2443c80b0807700ec00541918d3a03ac34d40b188d6174c19d81df079a02c20c6c6390d5a30820b5c3a50f2a05aa013c0270b6d025e33a80970ce501be2b4814700de06140d4814716cd04ae0958701087a10fc0108cd283071764594862b0c5e035c01a8293088905ee3388adb0ce5035e2fd80d682ef2abc0bd869c82e70f34034416f8d66282a0a4c2e305d206f40eb40358bb200d208bc6b10ce1043e3d4882300be113c0a140f384361fe2064c1f104bd02fe0cb892e809f0e8420e4043809e032420d4023890600342ef80bf1452001c087802106861c02001c8e70066137c0b786a5029200542548837019e008c6b78e33022e000c3fa880d101226743ce4003906e05cc41e8003031a1fda001c23f02ee1e343c587910e421cac385873d168a00fc0218a0108562bd4244879b16460dd4079855d0006230a0bbcba3054a060208bc7cd0f2e1f4c3e581170f9d008e4f2803309be05bc33686a502922494317802282e3097c12c80e30589008e2ef800d090605c40108023058a2fb44be825a82e30cf45f4416f8066137c00a84a902de23ac0678171030628cc0bb418382e205240b788eb146612a401984df002a060c0c0418d927a1e7a0c1c03309be005422841818fee1f2c4cd879a82fb1bac5d0417b879a2d6c03441778fa620744c887a282e71f443fc882b127a1e820b8c16f029200cc3fa880d095228cc475879d1ade2024067899c82df2dec01988eb106d052601984df002a12a4409827b146a1acc1d28d31056a05243e8882b02de239c519881b13361e820a4c83d0066137c3598a35074a09ec69882b5029205be47388368293204c0b7845900ea00cc25484df002a1acc51a83a504f634c414f82b502e21e3434087df11ce05220b8c721169a1f620b7c81307c200cc26f80150d6623b451a83a504f634c414f82b502de05c43cb87af03c213b446141718066137c3598a3282df20ec41787d710aa13b4340878d0e422d34101416d89da26f20b5c25b17f202f400d4165922e2e3a0b0c57102c62a242dc40b19ab602c455e415d854e24da0aac54504d9020654788b50101052606988290706225c562410b8a3e148419d810b0049050e5d188c5174904fe6798d188273201c00887f88133)) (q (ReplayFast.packedGroup 6 0x11dc026415d8c7218bc31581711822287a0aac4c5005103960728172823b0264483811c82a32d445e2863500a2273a0a7ca750cbd052e320827503e21f1c2c58a96828b07a4334407b901212ac40e403f807e018403d413f8bba051c10586330f0903c613d862f188e05ac3394081895a0202021c41d008603c209cc557103d04de1898c190839034e6ea86f91bf5012e025845f19e22cb420e88af001e002c00d833301a504d6262809f0a122582065c7f70196054a096c00d01ad011642d85d901c60034531812d008a2e0c41b81b115c101160718b0d14c604b406785d90b3a018c006885b014215a41808c33021a35bc41b80450cfa0c9c1a2878d0f1601c4395877b0856197c413412d8bb22c34071859d14c6018c006885b014202340198569060230cc3f68045064e0d140388859025a04d460a87b704521e7209ac7bb04521e8a096c1a102b9021604a88131062021441140e3801a092206bc7c104521ea2031cb0d0bb2018c3158b9b16d9018e2ec80d7006a0a4c0318593062a21aa031c5d901ae00d4149806303060922031cb9b0d66018c22e40ad811a02b402883af16a1034e1ce8364800b038c00240cb89f61fe205dc30707a20db202bc0950142216c02b85ab044a2002050c05715be18ec04a804910b208945cd880080930124090407b8e3a1e245d2404995be015c0248569012a02845e28bdb04521f02024c0950176208c02f807b1026113c423865d1b5a2b7c31d8057009200cc4188ba5147a2fd2024c00d0cf61fb462b8b65009102ee00680cb15bd028656f8607066a2b4203dc75915bd01a6112809480af015c2e98ade80af034c42d80691002048431c86a5024600940928a0b00f6307c0508abf00ad01a642d81230c0e18e406986a5032227dc096806901760b244c28015024104be10f8094825b216c06986a50c722b9a090c91f0129015e26e879500ad046623986ec822f1fe4256880481a7170c30385d30bb2177c56f8ab910b236b4423800d012a216c3e0884f001e18343058011024620c441e8159022e06343f689f5089211dc235882301a613ac38f4117907a12b404a88010cbe03e43bf87830e8a1cac4d4873d0af201f448a830710460c9c175832d08d60d9438a83d10d9e13bc2994111900208c404a410f89d613cc09c409d86aa02743c5410983460972060c3e7018102763a1877b0af2197c183809c805700ac2074107813e2222074c5d102250106020816481030f9c04040dd89062362065c46b0c7a238c0078afb135e174c19d8369025603a429e83ed0ccd02ee3528a4a8173012c31b40b18cf60aa2057c0e50269026e04d853a815b0fbc09f4029802200a2053c3ed134902961f88b0e80970fc4052400b8096002a052c3f3001500b6016800a800b00140524095801a1ea2042c4af12cd0206229810680cb18f40068813021e20c2018c22b045a1f0401887a880c70a2c48e8673018e2cbc47881ad074a181452484e080a70e9417182e1018606a400d4047884614b42758d71002220c201bc4ad02d900360068037106227940468053008e1f62029c3ef027e0454028828708b9011e4f2803710620234082821d00b21f0201bc075008e00dc10e8052806f0034241807513ca213c02389f510b6078424382c90d661adc42c883d09da12b40328847165217640828a630c56204c01b88231b3a09a4225806315761ce44968531003a02040a24065808e2bf44f2884f0aae15d400686b310b21adc41e84ad0906011c4fa885b09da07840fe85df124a239c317882307ce2aac39686e315920a7c3c587310fda054416c83b2808f003424189f510b6011c31e882309f60f9c31587d9090e0b244f2884f00ea01942ec8183020a151c42c8813147e00dc41e82690896007403187390f1624b40a28531010302640564065801a120c4fa885b008e18f441184fb13ca213c3ec80650f82056442385c70d1d011e006848313ea216c3ec8065090e279432b86ed0b86065c41e4037907a208c409844b160e0204394400d96da177c0068a331002120c4f280371062011c2ba893303da041453186390fb2204c411885b19b207840424047806e20c45b68047100202544738925104618e442d84fb14ea325a01bcb6d1466011c32e880113ca004404680370d7902565b68a33008e197440089e5012a1af40538831011a00de01b8db8814f011c5b684a91002120c2578813124a18b45f58db8812b00443558831095a20f2023c801008e208c3148774808f21646f084231002120c4f2884f0306011c5e888470fda1a94358855710b635c458d878b012a019c20c40958c5e24945b6408589f62e245d188590d6220f42558aba803b13cc38e88d70e4223341db8739120e13fc04c801c8103204c4188859107a12b446b8001028901e61f78cf3082e106c589831d0b7d01662ef803900b20214012807900ee004404a8823107a36b423b865b0d7a020425485a281030fbc20b841b063a2c4c18985bf005a1b7400581d5001a04dc0c2407980722b4c03c8011004a00e404286bd18122bcc1f7862f0c9a1174040804b099a23cc005408580f200e423980ed081e131432d86570c5e0aac589802d010a377c57984d9062e002a042c039014e103c2628b131aaa03b423983ef0dba021424f8541145102164fe83bb001a274203cc03900f2) (ReplayFast.packedGroup 6 0x342c14e4003813e007c1f7800b0ada000c6798bb301f603ac589841f005a0dec00d818f018a2da2016c56d0135000e04f83ef00060c6c4488e131681000e1f7800b0ada027c0018b410c6607c41c885db0053016c2ca81af0211000e1f780eb0bb2000a00ec09f01d62ecc1f7801d0006044c075809f176607ec00ec3ef1c25000e01083910ad602aa000c63d0c72216c00580c10006013403e8001003a210440289310f1a1e44390872b0e7a120c014810d045e205c62480db130e0174077803d010d00a6001801d0c760304420807d001618e442d804d100a24c43c68043016e00a200ec04d018200743fd802d00862aca016c6390c7a002c06088370006013442d801d0ff624bc3c5870b0ef601f441583e7000218bc316862b021a137c64b821b086e198c2458489090617b43e98263011e0dbc222825b0386097c22e820b058a067c08d80930116006c188834f06090076000807500fa030431c8003009a002c31e883710b618ec01687f90ffe045c1f380350fea112c00e803f171e1f2c01e845d04c602c201ac04d005a010c3e581e1006900b603e863910b624c43c5877b009e010c01684ad12c61f62016c043001600b2021c00108f6000c060800b0c5e18b4021404f8c72216c03e89310f161dec3c687210182000c005863d106e04342068c970cc6258c131826f04e2013c3e8880b0896323c22e404f818218e4001804d00161e2c3bd810d0cc6098c3f6863d019e1c2c41b862f09161224047838504b6070c16280cd009e024436686f4809f03040058003021a18f4067878d0e561e2c03e863910b618ec0f580610e5a2c1c0338810800301f4060863900060134005863d106e216c31d8bff009e033c0868d6f010a1e843cd879d0f460a9449882f300021e2a042c05f011226240a1872b054a22ec04280a8809f030431c804d0c7a000c5ff807d001620dc42d863b0132022402782250ffe02143e54099818218e4026800317fe01f4005885b0f421e6c3d18931095a1e2c3bd80b712ca1e92027c07d0c72002c060804d011207f431e883710b602dc02784ad0bc5022611287f8809f013c3fd81571071013e1f3805f044a114c0278ba080872d44028804304990136026807d8c7a208a026c003009a2162033c3e70c7218f400580c1106e216c03387290f16166c218406787ce18e4005863d018220dc42d862f0ef61c2c331848b04c6023c1d9825b0f1a0a7c37f872b01850136026806700f902160f08adc80fb013405683e70c72002c31e80c1106e216c31d862f107612b406a87ed00fa114c5c2898880fb18ec052403f807e0f9c49681e1065201f42b1855715761b2c27f80990dd101f61f38aab0e5a1b8c15787290e721e2c03e811c80e7021442d40678c72216c005863d018202b41f381e1106e230a026c0ad0006030431c863b07ce1f6402684b900ce20f403e809480cf030431c800b0c7a20dc42d862f0e521cac385878d1cce20f413a8d0e809f1cac054404d8c72002c001885b018218f441b867d0f1a1cac31d804d0892019c027807d1079019e6b780890259013e00187a90c5e18b45f5851100a2013c599404d8c72002c42d80c10c7a20dc33e878d0e560f9c4c480948077041402240038006079c3f680150a05000e31c863d0016030441b885b0c76000c312878d0e5600ec067804d127e0194011805f0196086c3cb402390b620dc312878d0e56033c49f806500ba008c0714065885a047c2258aca809b005431c885b00160344032403b800618ec01d8067009a30e2033c62f0c5a019a026c0c10c7a18bc316804c80cf11dc03380728077000c01ac6390c7a002c060883710b618ec312878d006a1e2c37180bd0c7600ea061c219086102f631d80b709f100ee10d8aa10ffd00d601d88db07ce03ca001c63d0016000c0678035024100ee3e783e70fa100d635980351a49000e01d8057000500ee359863910b60a7c15380f10fd9000e31c863d0016030441b885b0c763244342878d0e421cac01d80031326207440d80ed169a03fc3e7403b8c7600ec55c40539476204201dc6b30c76366c01ac03509b6137439285fb0ce5000e359863d020200d4254800309821e7a01ac28f0ce1000e1ff878d0d66002c060862b000605ec00b80190069000e35988f10bf217ec06380c3017a1e541ff872b0e4218e431e800b018220dc317862d0c56014c174814903a6000c2ed82c71b4a196c0738381089210ac2038327060e0c142c9813b007503fe35988bd123a03fc47841018c762ae2076c13910410306009806881531cc43bf878d0916122453980a88027004c09640ad801620c2034c0691001029600687a6805b086c3e8402b84361f3a014c853109620d43ee85570181002e31e863b005218e4317862d0c56002c0aa80ed081e11cc58982ab013e00ac0a681af035a068c12c80ad020202943c9802d1aae04a2056c40f00b205a41c48dce805718f431d8029001611cc01587930c7a18ec005815502221f6431e863b005211dc03c80190c5a105c20d8b1306260aac0168bdf031604f40ae40778ff6043c3fb400b80ee18ec31e8029016e20f402c8057161a18e442d863b0c7a009401480b7104613cc6d6847700f20064317862d015a1ea41128801116a26f422e820b095204f420b831300150136026847705222d3c26e8902809b))) (q (q (ReplayFast.packedGroup 6 0x3442c821b002a0012006c00d001e041453a400f800e204a006c2a5001e1e2c3bd878d1352001c01f8003001a028400b8033101620444048d9b0cbe1984555815b04a612cc13781eb06e1005e16482a5001e003401f8001020a30242d3400f807e35b2006c78b0ef6001c152867b007e000c32f8661016a09bc00680331472202c4048d9b04a612c41b98aab028a1b7a006c4770b8600b2002c1050fa9000e00188e7000a216400a864f11ce000c0028859002a132a002c02114c620f4423803f14c62ae400288e7001229d4006801110621974010846107da000c0008a270efe1d142bc830717a6107400b82f1003222843ec801103e230f40258127001d00365318a75000a000c473803f1572216c00688468043001400188e7007e298c55c8123007a216c4238a75001b002404e40058006239c531803f000a048c01e885b108e001c66e40058002204c0038859107a2b9c352803310620f8401f88e714c600540018ab910b61ec427680bf0c9d000e2358a63007e000c32e8025002a384413d86b300da19bc51a803d005213741618a0707da068c01a8137000a009a001c859000e204c000811914c6008401b8831001a000c000803506ba01e428a858104ee06245bc8258806b0fb4000889112be23ba010c3ed00022d646188521004222444af807f088500860c6800116b22a5c0e28c31056a00841f6826104b21b7401a8d0a801f003c130403780ae216453a803710b500fe3ac803f1026001c42c86a5154500fe409800710b200f4019803f009a1acc13d80630051013640080419026001c42c80151b7100fe42d8813000e216400a803d006605d44738837008200fa024c0151581010608f883100f6033c42d8041125e1e343958065000212ac492825080831fd425587fa807f00cc4188001007e086c3e687d3124a013201fc0010fea1fec4928180807316640118c6a806f00dc41e403588c2040a002c00504b1009e00085730171003e0578bc0800f0304000883d096e00d40138007109e11ac47187c102b2003c423800900ae05e40a7400f801a1ea423589f5100203e4427800111c61f040ac800f08b2004441883e10bb204ac02b83270abe16943a6875311ae1cf420380bb0a6d0016002825e805711ac4fa4007806a20f4013800b000e1fb4008883107c2213c411800d0f52315c225871f0b56155c2ec8846800f00fc01a80210016004441e84b7000200ac59480070e561cec01c400787fe001c0a9403f8082298c01f4041806a009c3ec80410d5a31bc01a87d900821ab41f5855703c200d4008883107c220f425b82790129010609688eb007f003400583ff007d009e01a80270ba616aa013c02700a200ae005883d096e0152013c0350b9a01042d5802b13ca0ffc0288d6f0016004441883e1107a12dc0008027060e101c46b87390071009e32e856907fe35bc25b859300e2050432f80270f060c9c39e804f016501064f283ff00a2002c01fc65d03b100ae4f283ff00a235bc0058035002220c41f0883d096e175402d85750ad2020c0158181007e01044b1879f0efe1e0c0f087210e561cf402486e280b700d42ea8051001620f425b85ab00ab053c3c1873d0071014601a80510baa2bec235833b10ee277c346810a80a3279400780010ba611ac19d812a809f09a43948b208093112c59085f1165500e604a89ad100100d6096803507fe00e400089250bbe20f442d883109da235402780490cf9013e1ff81b0809b13b43cb87cb01b226b201ac0010cba00d435e88de806b000459485df107a216c1ff84b7006a1124235800b009a0234067804f00a2300401f8a191ccd014625b855515c2102c3ec404f87fe0234039404d87fe19740ec8043827e276c18f88b4807f1e5c3e782690e52264a01ec85900771ac400088fa806b0004530803a805b000432b400b801620f2015c1470baa000432b806f06b6256a014c673140e025a010c6ad0246000447287c7029603940c6401f8002302200ec6b3157d006e00081768033147c053401780320382005c047104500263e085c7109d001e3d48823010220c2001c3ef003e027c0058009000607c424280eb1766129c13e8303019218dc0cf85388007027c001865d099e009403589608007001c00580090006027c1f7801b09d2005c00e878b0ef600840698416804312a40a782a0802f11dc00b401b803e027c00b801b000e04d4001896109520a84008814f0ef2233442d801d00ee00ac4988ab2803b0044526401b87de160405189dc802f3584003c00b001204d404f80110566041c00b89611766133c26682770262067400d80fd000e0b8423b86b880370acc04f801712c213340988bb3033a09dc16f40178566041c0058009013e0fbc06f801d01f6034c1bd80170035007606f82b3013e33cc266801784ee0154098400b9122027c01083ef015603ac130809b024e005c0058636802f0fbc4488021015603ac37380fb06fe005c04f809b1626291c274841f082e007400882630006027c08388ff00a22ffc53a86610ef22334694885f04aa1a0200ec4791875000e04f802107de000c00e8029112200b45a082610c5633cc07d837f01360e6408d84be80530c6c2b580090006007404f801f090a07c4014801b176500a61c880e90051006e004801f07de33cc0c780fb083e2da41bd8d05018a) (ReplayFast.packedGroup 4 0xe002885b0012011400187ed054e01a42ec8b8300022ca40b78a6114c62164224800710121e741288143043e20c43e68043005d00260028009001a2164002800e801b305c0344009801a002401d8ab9011a20dc067885b00062b243f64011811a033c00187ed10121e74029871e801b01a4235800111b200260078858800b00244118069001a03d4002400d803e2c32004c00908ee01a400086550d6e20f2004c04700d2000c3f680051862216c15386810f161dec03480010a7e007442c847b0bbe2c340a8811504c623244184005803e035a001c12f000a200400980051002015c00180010012216c0068025002a20c43e787d3177a03743c681330f2d003600487d90e6a00340a3803700b220c2006c001001a195c01f8003001600242e1848c801b2164003847710250026001803f0d5a0ad400d40058082007c02b800d000a0024091821710b5002601f80050012015c0068559000620f4411800b0f820254246887d08a6017c008883102fa1d4a006c03f109d00160028105108d0016002885b001a001c42c801507c6001c4fd8858801b001442d880f0092000c0088123153e203440480cf0002043407b8446800b0b2401f80030cf60a940068859007a009400a88fd106e1e34390872b000a033c49f8065004600e40ca8250800b)) (q (ReplayFast.packedGroup 1 0x642b800d00d2000c3568123000a000400485df0ba6003c090812513ea249c42c8449000e002c008400f80d200ac001400d80061764004c5ab00d1) (ReplayFast.packedGroup 0 0x200140188002800b3994000400390e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2155707 : (runProg 6 (evenMask 217) (s2155707,get4 s2155707 0) p2155707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h27 h28 h53 h56 h58 h59 h61 h64 h91 h100 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2155707 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4098 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1275,Z2122,(R (R Z2802 u117 117) u120 120)⟩,⟨Z566,Z1514,Z2268,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z777,(R u65 Z1684 65),Z2404,Z3591⟩,⟨(R Z1001 u92 92),(R (R Z1902 u69 69) u117 117),Z2570,Z3877⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4126,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u28 (R u27 Z1379 27) 28),(R Z2169 u122 122),(R (R Z2856 u117 117) u120 120)⟩,⟨Z625,(R u27 Z1535 27),(R Z2325 u125 125),(R Z3261 u125 125)⟩,⟨(R u65 Z832 65),(R u100 Z1733 100),Z2427,Z3710⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),(R Z2616 u59 59),Z4023⟩⟩,⟨⟨⟨Z437,Z4145,Z437,Z437⟩,Z1433,Z2219,(R u121 Z3037 121)⟩,⟨(R u70 Z673 70),(R Z1582 u91 91),Z2348,(R Z3316 u120 120)⟩,⟨Z880,Z1789,Z2471,Z3775⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),Z2646,(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4167,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1480 u125 125),Z2252,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z723 71),(R Z1635 u92 92),Z2377,Z3376⟩,⟨Z931,(R u100 Z1844 100),(R u57 Z2502 57),Z3837⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u57 Z2070 57),(R Z2695 u120 120),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4113,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1312,(R Z2140 u58 58),(R u53 Z2817 53)⟩,⟨(R Z577 u92 92),Z1519,(R Z2297 u61 61),Z3243⟩,⟨(R Z786 u72 72),Z1701,Z2412,Z3613⟩,⟨Z1032,(R u6 Z1920 6),Z2580,Z3881⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4131,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u28 (R u27 Z1383 27) 28),Z2188,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z641 6),Z1549,Z2329,Z3294⟩,⟨Z840,Z1760,Z2432,Z3718⟩,⟨(R u70 Z1099 70),Z1958,Z2625,(R (R Z4028 u56 56) u120 120)⟩⟩,⟨⟨⟨Z451,Z4150,Z451,Z451⟩,Z1456,Z2223,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z679 70),Z1587,Z2358,Z3320⟩,⟨Z889,(R u100 Z1829 100),Z2482,Z3782⟩,⟨(R u71 Z1155 71),(R u71 Z2002 71),Z2656,Z4049⟩⟩,⟨⟨Z507,Z1488,Z2256,Z3198⟩,⟨(R u71 Z730 71),(R Z1639 u92 92),Z2382,Z3385⟩,⟨(R (R Z949 u67 67) u91 91),(R u100 Z1849 100),(R u121 Z2516 121),Z3858⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u57 Z2078 57),(R (R u53 Z2722 53) u61 61),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4117,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1320 u122 122),Z2150,(R u53 Z2821 53)⟩,⟨(R Z601 u5 5),Z1525,Z2306,Z3247⟩,⟨(R Z791 u72 72),(R u100 Z1720 100),Z2416,Z3642⟩,⟨(R (R Z1054 u69 69) u117 117),(R u6 Z1925 6),(R Z2589 u122 122),Z3885⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4136 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 Z1387 28),(R Z2196 u59 59),(R u121 Z2942 121)⟩,⟨(R u6 Z650 6),Z1562,Z2337,Z3302⟩,⟨Z860,(R u100 Z1773 100),(R Z2458 u64 64),Z3737⟩,⟨Z1105,(R u7 Z1971 7),Z2638,Z4032⟩⟩,⟨⟨⟨Z463,Z4155,Z463,Z463⟩,Z1465,Z2229,(R Z3099 u122 122)⟩,⟨(R u7 Z694 7),Z1621,Z2362,Z3331⟩,⟨(R Z896 u66 66),(R u100 Z1833 100),Z2486,Z3789⟩,⟨Z1191,Z2011,Z2677,Z4054⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1497,(R u100 Z2260 100),(R (R Z3205 u122 122) u125 125)⟩,⟨Z746,(R u1 Z1656 1),Z2387,Z3417⟩,⟨Z980,(R u53 Z1860 53),(R u121 Z2529 121),Z3862⟩,⟨(R u121 Z1249 121),(R u121 Z2098 121),(R u53 Z2760 53),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4122,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u27 Z1348 27) u59 59),Z2165,Z2850⟩,⟨Z616,Z1530,Z2315,Z3257⟩,⟨(R u65 Z821 65),Z1725,Z2421,Z3689⟩,⟨(R u6 Z1074 6),(R u70 Z1941 70),Z2594,Z4018⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4140,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 Z1392 28),Z2214,(R u121 Z3026 121)⟩,⟨(R u70 Z664 70),Z1570,Z2342,(R Z3311 u120 120)⟩,⟨Z873,(R u100 Z1778 100),Z2467,Z3759⟩,⟨(R u71 Z1139 71),(R u7 Z1978 7),Z2642,Z4038⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4163 u56 56) u120 120),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1476 u125 125),Z2236,(R Z3103 u92 92)⟩,⟨(R u71 Z714 71),Z1628,Z2371,Z3341⟩,⟨(R u27 Z907 27),(R u100 Z1839 100),(R u57 (R u53 Z2493 53) 57),Z3823⟩,⟨(R (R Z1213 u72 72) u120 120),(R u100 Z2048 100),(R u100 Z2687 100),(R (R Z4059 u56 56) u120 120)⟩⟩,⟨⟨(R u28 Z533 28),Z1510,(R u100 Z2264 100),(R Z3210 u122 122)⟩,⟨Z758,(R u65 Z1676 65),Z2392,Z3472⟩,⟨Z993,Z1880,(R Z2562 u58 58),Z3873⟩,⟨(R u121 Z1261 121),(R u121 Z2106 121),Z2796,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4099,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1294 u58 58),Z2124,(R (R Z2803 u117 117) u120 120)⟩,⟨(R Z574 u92 92),Z1516,(R u100 Z2269 100),(R (R Z3236 u59 59) u64 64)⟩,⟨Z778,(R u65 Z1685 65),Z2409,Z3593⟩,⟨(R Z1002 u92 92),(R u6 Z1912 6),Z2571,Z3878⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4128 u56 56) u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 (R u27 Z1380 27) 28),Z2170,(R u57 Z2926 57)⟩,⟨(R Z627 u69 69),Z1538,(R Z2326 u125 125),(R Z3263 u125 125)⟩,⟨(R u65 Z834 65),Z1736,Z2429,Z3712⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),(R Z2618 u59 59),Z4024⟩⟩,⟨⟨⟨Z440,Z4146,Z440,Z440⟩,(R Z1450 u61 61),Z2220,(R u121 Z3039 121)⟩,⟨(R u70 Z674 70),(R Z1583 u91 91),Z2351,Z3317⟩,⟨Z882,(R Z1798 u67 67),Z2474,Z3776⟩,⟨(R u71 Z1150 71),(R u71 Z1997 71),Z2647,Z4045⟩⟩,⟨⟨(R u27 Z493 27),Z1481,Z2253,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z726 71),(R Z1636 u92 92),Z2378,Z3380⟩,⟨Z937,(R u100 Z1846 100),(R u57 Z2503 57),Z3839⟩,⟨(R u57 Z1223 57),(R u57 Z2072 57),(R u53 Z2704 53),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4114,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1317 u92 92) u122 122),(R Z2141 u58 58),(R u53 Z2818 53)⟩,⟨(R Z578 u92 92),Z1520,(R Z2299 u61 61),Z3244⟩,⟨(R Z787 u72 72),Z1710,Z2413,Z3620⟩,⟨Z1035,(R u6 Z1921 6),Z2583,Z3882⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4132,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 (R u27 Z1384 27) 28),(R Z2191 u59 59),(R u121 Z2936 121)⟩,⟨(R u6 Z642 6),Z1550,Z2330,Z3296⟩,⟨Z845,Z1763,Z2433,Z3719⟩,⟨(R u70 Z1100 70),(R u7 Z1965 7),Z2626,Z4029⟩⟩,⟨⟨⟨Z457,Z4151,Z457,Z457⟩,Z1457,Z2224,Z3083⟩,⟨Z682,Z1615,Z2359,Z3321⟩,⟨(R Z892 u66 66),(R u100 Z1830 100),Z2483,Z3784⟩,⟨(R u71 Z1156 71),(R u71 Z2003 71),Z2662,Z4050⟩⟩,⟨⟨Z513,Z1490,(R u100 Z2257 100),Z3199⟩,⟨(R u71 Z732 71),(R u1 Z1644 1),Z2383,Z3386⟩,⟨(R (R Z950 u67 67) u91 91),(R u100 Z1850 100),(R u121 Z2522 121),Z3859⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u57 Z2080 57),(R (R u53 Z2725 53) u61 61),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4119 u56 56) u120 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1321 u92 92) u122 122),Z2154,Z2823⟩,⟨(R Z602 u5 5),Z1526,Z2309,Z3254⟩,⟨(R u1 Z798 1),(R u100 Z1721 100),Z2418,Z3645⟩,⟨(R (R Z1055 u69 69) u117 117),(R u70 Z1935 70),(R Z2591 u122 122),Z3886⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4137,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u28 Z1388 28),Z2201,(R u121 Z2943 121)⟩,⟨(R u6 Z651 6),Z1563,Z2339,Z3303⟩,⟨Z863,(R u100 Z1774 100),(R Z2459 u64 64),Z3746⟩,⟨Z1110,(R u7 Z1974 7),Z2639,Z4034⟩⟩,⟨⟨⟨Z466,Z4156,Z466,Z466⟩,Z1466,Z2230,(R (R Z3100 u92 92) u122 122)⟩,⟨(R u7 Z695 7),Z1622,Z2363,Z3333⟩,⟨(R Z897 u66 66),(R u100 Z1834 100),Z2487,Z3791⟩,⟨Z1194,(R (R (R Z2034 u8 8) u36 36) u56 56),(R u100 Z2681 100),Z4055⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1502,Z2261,(R (R Z3206 u122 122) u125 125)⟩,⟨Z749,(R u65 Z1670 65),Z2388,Z3445⟩,⟨Z981,(R u53 Z1869 53),(R Z2537 u117 117),Z3863⟩,⟨(R u121 Z1251 121),(R u121 Z2100 121),(R u53 Z2761 53),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4123,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u28 (R u27 Z1376 27) 28),(R Z2166 u122 122),(R (R Z2853 u117 117) u120 120)⟩,⟨Z618,Z1531,Z2317,(R Z3258 u125 125)⟩,⟨(R u65 Z824 65),Z1727,Z2422,Z3696⟩,⟨(R u6 Z1077 6),(R u70 Z1944 70),Z2606,Z4019⟩⟩,⟨⟨⟨Z417,Z4141,Z417,Z417⟩,(R u28 Z1393 28),Z2216,(R u121 Z3027 121)⟩,⟨(R u70 Z667 70),Z1575,Z2343,(R Z3312 u120 120)⟩,⟨Z875,(R u100 Z1780 100),Z2468,Z3760⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),Z2643,Z4040⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4164 u56 56) u120 120),(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1477 u125 125),Z2239,(R (R Z3104 u92 92) u122 122)⟩,⟨(R u71 Z717 71),Z1629,Z2372,Z3372⟩,⟨(R u27 Z913 27),(R u100 Z1840 100),(R u57 Z2496 57),Z3830⟩,⟨(R (R Z1214 u72 72) u120 120),(R (R Z2061 u72 72) u120 120),Z2688,Z4060⟩⟩,⟨⟨Z554,Z1511,Z2265,Z3211⟩,⟨(R Z760 u8 8),(R u65 Z1679 65),Z2394,Z3491⟩,⟨(R Z998 u92 92),Z1883,(R Z2563 u58 58),Z3874⟩,⟨(R Z1263 u91 91),(R u121 Z2107 121),Z2797,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1301,Z2135,(R Z2804 u117 117)⟩,⟨Z575,Z1517,Z2272,(R (R Z3237 u59 59) u61 61)⟩,⟨Z781,Z1687,Z2410,Z3596⟩,⟨(R Z1003 u92 92),(R u6 Z1915 6),Z2574,Z3879⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4129,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u28 (R u27 Z1381 27) 28),Z2171,(R u57 Z2927 57)⟩,⟨(R Z628 u69 69),(R u27 Z1541 27),(R Z2327 u125 125),Z3291⟩,⟨(R u65 Z835 65),(R Z1744 u66 66),Z2430,Z3713⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),(R Z2620 u59 59),Z4025⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4147,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1451 u61 61),Z2221,(R Z3050 u91 91)⟩,⟨(R u70 Z676 70),(R Z1585 u91 91),Z2356,Z3318⟩,⟨Z884,(R u100 Z1827 100),Z2475,Z3778⟩,⟨(R u71 Z1152 71),(R u71 Z1999 71),Z2649,Z4046⟩⟩,⟨⟨Z501,Z1482,(R u100 Z2254 100),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z727 71),Z1637,Z2379,Z3382⟩,⟨(R (R Z945 u67 67) u91 91),(R u100 Z1847 100),(R u57 (R u53 Z2505 53) 57),Z3840⟩,⟨(R u57 Z1225 57),(R u57 Z2074 57),(R u53 Z2707 53),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4115,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1318 u92 92) u122 122),(R Z2142 u58 58),(R u53 Z2819 53)⟩,⟨(R Z579 u92 92),Z1522,Z2303,Z3245⟩,⟨(R Z789 u72 72),(R (R Z1715 u2 2) u36 36),Z2414,Z3632⟩,⟨Z1041,(R u6 Z1923 6),Z2586,Z3883⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4133,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 (R u27 Z1385 27) 28),(R Z2193 u59 59),(R u121 Z2937 121)⟩,⟨(R u6 Z644 6),(R u27 Z1552 27),Z2332,Z3297⟩,⟨Z849,(R (R Z1768 u3 3) u36 36),Z2435,Z3722⟩,⟨(R u70 Z1102 70),(R u7 Z1967 7),Z2627,Z4030⟩⟩,⟨⟨⟨Z459,Z4152,Z459,Z459⟩,Z1460,Z2226,Z3084⟩,⟨Z686,Z1616,Z2360,Z3327⟩,⟨(R Z894 u66 66),(R u100 Z1831 100),Z2484,Z3786⟩,⟨Z1158,(R u71 Z2004 71),Z2675,Z4052⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1494,(R u100 Z2258 100),Z3200⟩,⟨Z735,(R u1 Z1647 1),Z2385,Z3390⟩,⟨Z951,(R u100 Z1851 100),(R u121 Z2523 121),Z3860⟩,⟨(R u57 Z1234 57),(R u121 Z2093 121),Z2753,(R (R Z4086 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4120,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 Z1334 27),Z2161,Z2824⟩,⟨Z610,Z1528,Z2311,Z3255⟩,⟨(R u1 Z800 1),(R u100 Z1722 100),Z2419,Z3651⟩,⟨(R (R Z1056 u69 69) u117 117),(R u70 Z1938 70),(R Z2592 u122 122),Z4015⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4138,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u28 Z1390 28),Z2206,(R u121 Z2944 121)⟩,⟨(R u6 Z653 6),Z1564,Z2340,Z3306⟩,⟨(R Z866 u2 2),(R u100 Z1775 100),(R Z2460 u64 64),Z3757⟩,⟨(R u7 Z1127 7),(R u7 Z1976 7),Z2640,Z4035⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4157,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1468,Z2233,(R (R Z3101 u92 92) u122 122)⟩,⟨(R u7 Z697 7),Z1623,Z2365,Z3335⟩,⟨Z898,(R u100 Z1835 100),Z2488,Z3803⟩,⟨Z1200,(R u100 Z2038 100),Z2682,Z4056⟩⟩,⟨⟨Z527,Z1508,Z2262,(R (R Z3207 u122 122) u125 125)⟩,⟨Z752,(R u65 Z1673 65),Z2389,Z3446⟩,⟨Z984,(R Z1874 u5 5),Z2541,Z3866⟩,⟨(R u121 Z1252 121),(R u121 Z2102 121),Z2770,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4124,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u28 (R u27 Z1377 27) 28),(R Z2167 u122 122),(R (R Z2854 u117 117) u120 120)⟩,⟨Z619,Z1533,Z2320,(R Z3259 u125 125)⟩,⟨(R u65 Z828 65),(R u100 Z1730 100),Z2424,Z3707⟩,⟨(R u70 Z1086 70),(R u70 Z1946 70),Z2610,Z4021⟩⟩,⟨⟨⟨Z421,(R (R Z4143 u56 56) u120 120),Z421,Z421⟩,(R u28 Z1394 28),Z2217,(R u121 Z3028 121)⟩,⟨(R u70 Z668 70),Z1576,Z2345,(R Z3314 u120 120)⟩,⟨Z876,Z1784,Z2469,Z3762⟩,⟨(R u71 Z1144 71),(R u71 Z1991 71),Z2644,Z4041⟩⟩,⟨⟨⟨Z474,Z4165,Z474,Z474⟩,(R Z1478 u125 125),Z2242,Z3158⟩,⟨(R u71 Z720 71),Z1633,Z2374,Z3373⟩,⟨Z925,(R u100 Z1841 100),(R u57 Z2497 57),Z3833⟩,⟨(R (R Z1215 u72 72) u120 120),Z2064,(R u100 Z2689 100),Z4061⟩⟩,⟨⟨Z557,Z1512,(R u100 Z2266 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z771,(R u65 Z1681 65),Z2399,Z3566⟩,⟨(R Z999 u92 92),Z1889,(R Z2565 u58 58),Z3875⟩,⟨Z1269,(R u121 Z2109 121),(R (R Z2800 u117 117) u120 120),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4101,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1303,(R Z2138 u58 58),Z2806⟩,⟨(R Z576 u92 92),Z1518,Z2276,Z3242⟩,⟨Z784,Z1693,Z2411,Z3602⟩,⟨Z1004,(R u6 Z1918 6),Z2579,Z3880⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4130,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u28 (R u27 Z1382 27) 28),Z2175,(R u57 Z2928 57)⟩,⟨(R Z631 u69 69),(R u27 Z1547 27),(R Z2328 u125 125),Z3293⟩,⟨(R u65 Z837 65),Z1746,Z2431,Z3716⟩,⟨(R u70 Z1097 70),Z1952,Z2624,Z4026⟩⟩,⟨⟨⟨Z450,(R (R Z4149 u56 56) u120 120),Z450,Z450⟩,Z1455,Z2222,Z3052⟩,⟨(R u70 Z677 70),(R Z1586 u91 91),Z2357,Z3319⟩,⟨Z886,(R u100 Z1828 100),Z2481,Z3780⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),Z2651,Z4047⟩⟩,⟨⟨Z504,Z1485,Z2255,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z729 71),(R Z1638 u92 92),Z2381,Z3384⟩,⟨(R (R Z948 u67 67) u91 91),(R u100 Z1848 100),(R u57 (R u53 Z2506 53) 57),Z3854⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u57 Z2076 57),(R (R u53 Z2721 53) u61 61),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4116,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R Z1319 u92 92) u122 122),(R Z2143 u58 58),(R u53 Z2820 53)⟩,⟨Z580,Z1523,Z2304,Z3246⟩,⟨(R Z790 u72 72),(R (R Z1716 u2 2) u36 36),Z2415,Z3641⟩,⟨(R (R Z1053 u69 69) u117 117),(R u6 Z1924 6),(R Z2588 u122 122),Z3884⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4134,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u28 Z1386 28),(R Z2194 u59 59),(R u121 Z2938 121)⟩,⟨(R u6 Z647 6),(R u27 Z1553 27),Z2335,Z3300⟩,⟨Z858,(R (R Z1769 u3 3) u36 36),(R Z2456 u64 64),Z3735⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),Z2629,Z4031⟩⟩,⟨⟨⟨Z460,(R (R Z4154 u56 56) u120 120),Z460,Z460⟩,Z1462,Z2227,Z3095⟩,⟨(R u7 Z691 7),Z1617,Z2361,Z3328⟩,⟨(R Z895 u66 66),(R u100 Z1832 100),Z2485,Z3787⟩,⟨Z1190,Z2005,(R u100 Z2676 100),Z4053⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1496,Z2259,Z3204⟩,⟨Z739,(R u1 Z1653 1),Z2386,Z3412⟩,⟨Z978,Z1852,(R u121 Z2528 121),Z3861⟩,⟨(R u57 Z1235 57),(R u121 Z2096 121),(R u53 Z2758 53),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4121,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 Z1336 27),(R Z2164 u122 122),Z2849⟩,⟨Z613,Z1529,Z2313,Z3256⟩,⟨(R u1 Z811 1),Z1724,Z2420,Z3661⟩,⟨(R u6 Z1067 6),(R u70 Z1940 70),(R Z2593 u122 122),Z4016⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4139,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 Z1391 28),Z2213,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u70 Z661 70),Z1569,Z2341,Z3309⟩,⟨Z872,(R u100 Z1777 100),(R Z2461 u64 64),Z3758⟩,⟨(R u7 Z1130 7),(R u7 Z1977 7),Z2641,Z4037⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4162 u56 56) u120 120),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1475,Z2235,(R (R Z3102 u92 92) u122 122)⟩,⟨(R u7 Z706 7),Z1627,Z2369,Z3337⟩,⟨Z905,(R u100 Z1837 100),(R u57 Z2490 57),Z3806⟩,⟨(R (R Z1212 u72 72) u120 120),(R u100 Z2042 100),(R u100 Z2683 100),Z4057⟩⟩,⟨⟨Z528,Z1509,(R u100 Z2263 100),(R (R Z3209 u122 122) u125 125)⟩,⟨Z755,(R u65 Z1675 65),Z2390,Z3469⟩,⟨Z990,Z1879,Z2547,Z3868⟩,⟨(R u121 Z1260 121),(R u121 Z2104 121),Z2771,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4125,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 (R u27 Z1378 27) 28),(R Z2168 u122 122),(R (R Z2855 u117 117) u120 120)⟩,⟨Z622,Z1534,(R Z2323 u125 125),(R Z3260 u125 125)⟩,⟨(R u65 Z830 65),(R u100 Z1731 100),Z2425,Z3708⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),(R Z2615 u59 59),Z4022⟩⟩,⟨⟨⟨Z431,Z4144,Z431,Z431⟩,Z1428,Z2218,(R u121 Z3036 121)⟩,⟨(R u70 Z670 70),(R Z1581 u91 91),Z2346,(R Z3315 u120 120)⟩,⟨Z878,Z1786,Z2470,Z3763⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),Z2645,Z4042⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4166,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1479 u125 125),(R u100 Z2251 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z721 71),(R Z1634 u92 92),Z2376,Z3375⟩,⟨Z928,(R u100 Z1842 100),(R u57 (R u53 Z2499 53) 57),Z3835⟩,⟨Z1216,(R u57 Z2067 57),(R u100 Z2693 100),Z4062⟩⟩,⟨⟨Z560,Z1513,(R u100 Z2267 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z775,(R u65 Z1682 65),Z2401,Z3575⟩,⟨Z1000,(R (R Z1901 u69 69) u117 117),(R Z2567 u58 58),Z3876⟩,⟨(R u28 Z1270 28),Z2117,(R (R Z2801 u117 117) u120 120),Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2155707 ok2155707)
