import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 15235342531) (lf 15772442787)) (node (node (lf 47832447049751) (lf 3457387) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 14027432133) (lf 1941613)) (node (node (lf 12684894365) (lf 128654940913716) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 122610110881943) (lf 1085498367919390896)) (node (node (lf 29140078370853) (lf 138553095848026) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 68725987057741) (lf 3187075))) (node (node (node (lf 148439304618014) (lf 3375425) (lf 148439304618014) (lf 148439304618014)) (lf 15906250925) (lf 125358554316997) (lf 1892455)) (node (node (lf 963870386419859607) (lf 3449251) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363446580124630417428) (lf 14966972619) (lf 130307900350669)) (node (node (lf 12819112095) (lf 1490998) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 8120901719) (lf 16712130743)) (node (node (lf 1026919682631049378) (lf 131956831289446) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356211759) (lf 123710025162959) (lf 3293453))) (node (node (node (lf 12013723795) (lf 3375445) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 581641) (lf 925799)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437233557518980268054) (lf 131955422773452) (lf 9298240007367613317292)) (node (node (lf 106113677910173) (lf 125357211287616) (lf 106113677910173) (lf 106113677910173)) (lf 103916399648923) (lf 136904298930391) (lf 8389615707)) (node (lf 819750800968704162) (lf 864796144030826654) (lf 123710025179345) (lf 3424537))) (node (node (node (lf 117108525670547) (lf 3211615) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 119311307415701) (lf 1080995317913600174)) (node (node (lf 3422871587) (lf 1736788) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 122610245001371) (lf 16980476092)) (node (lf 828755251310133384) (lf 9445602264933595545776) (lf 7181475939) (lf 3309863)))) (node (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 5704818755) (lf 59930162520101)) (node (node (lf 100615582834835) (lf 3457393) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 5436465227) (lf 68726792478797)) (node (node (lf 2214846491) (lf 1474612) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 999917878962077846) (lf 1007699)) (node (node (lf 10773348923201055662114) (lf 128657893703776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 3260675))) (node (node (node (lf 13825851550) (lf 3522881) (lf 13825851550) (lf 13825851550)) (lf 8707709976289488486564) (lf 6912925767) (lf 131407143297191)) (node (node (lf 48929945346069) (lf 3187075) (lf 48929945346069) (lf 48929945346069)) (lf 103915996995733) (lf 16040845519) (lf 139104396091621)) (node (node (lf 14966579355) (lf 119859250413626) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 66526963769429) (lf 2039929)) (node (node (lf 56628540153895) (lf 136355146301546) (lf 56628540153895) (lf 56628540153895)) (lf 11732417495893667069982) (lf 1008928926708973774) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 50032947060803) (lf 843817)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 5704933395) (lf 62129856929839)) (node (node (lf 123708011454623) (lf 136352327729216) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221082) (lf 123709622493337) (lf 8255135803)) (node (lf 2751782949) (lf 35738356162593) (lf 123710025113761) (lf 3195163))) (node (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 981897982156300482) (lf 109412288176133265261412394)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 14295793812) (lf 13577312605488510795824)) (node (node (lf 12013838499) (lf 126458199326806) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 14698496154) (lf 141304224751809)) (node (lf 58827831877675) (lf 9445602263833815416992) (lf 6913024067) (lf 3506473)))) (node (node (node (node (lf 1376393) (lf 3227961) (lf 1376393) (lf 1376393)) (lf 7315234853) (lf 6778691653) (lf 130307497681061)) (node (node (lf 118209782161559) (lf 3424627) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 7449731143) (lf 68727060930605)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 1777753) (lf 679987)) (node (node (lf 125905692565667) (lf 1835104) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 53332690034719) (lf 3482023))) (node (node (node (lf 3422724115) (lf 3424585) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 127008023044291) (lf 1108012517094375590)) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846777897163571364) (lf 6510223439) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 66526426865689) (lf 136905775325369)) (node (node (lf 100616656707747) (lf 1966192) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 1004422578034032798) (lf 3178773))) (node (node (node (lf 46732801155093) (lf 3473751) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 12175256455500821782594) (lf 991333)) (node (node (lf 10404224882845128286226) (lf 126454038577176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651925158) (lf 6107586627) (lf 61030076833839)) (node (node (lf 123708011454617) (lf 119860995244116) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 1117012018962530456) (lf 1711436586065559612)) (node (lf 101716168335525) (lf 11806208974138999439392) (lf 141302345441441) (lf 3244321))) (node (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080961229026328744) (lf 6241755211) (lf 130307900137643)) (node (node (lf 1946378261) (lf 102266661453876) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 47834326425623) (lf 141303419363537)) (node (node (lf 15235080355) (lf 138552827412566) (lf 15235080355) (lf 15235080355)) (lf 106115557187757) (lf 68725987057755) (lf 141303956250849)) (node (lf 129204361732267) (lf 6644342851) (lf 15504023779) (lf 3309867)))) (node (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 125908377182403) (lf 129757741858980)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 14027448519) (lf 139104396091627)) (node (node (lf 6375596055) (lf 128655075131446) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 48934106603545) (lf 1859763)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 12913148743045081579550) (lf 3178765))) (node (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 91277957943850287122169894) (lf 126458200121538) (lf 8121016421)) (node (node (lf 119307817394325) (lf 3539325) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 7584096337) (lf 9298240007368016167084)) (node (node (lf 53330676293661) (lf 116561118134336) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 8120901657) (lf 1153058410315055288)) (node (lf 127005875314855) (lf 105015911309471) (lf 12986944728738600517712) (lf 3277079))) (node (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 129206509478091) (lf 8121098281)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 9076653868811560468630) (lf 12544200349672429731908) (lf 132507192058063)) (node (node (lf 2617548835) (lf 128657088397396) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 51133398278171) (lf 141304224653501)) (node (lf 101716705222821) (lf 106115557171361) (lf 1153045214564843680) (lf 3195173))) (node (node (node (lf 47830433718291) (lf 3457381) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 100344827939109294114947140) (lf 1071986469458690218)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 12617969311018801217558) (lf 132507057660081)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 68725718605853) (lf 1157563659344150720)) (node (lf 129204361715875) (lf 13356277955) (lf 15772475619) (lf 3309873))))) (node (node (node (node (node (lf 141841429446674) (lf 3506485) (lf 141841429446674) (lf 141841429446674)) (lf 1417261) (lf 15235375299) (lf 8634112179769926238370)) (node (node (lf 10256632915856673923090) (lf 3309933) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12282405043) (lf 15906513101) (lf 62129722712165)) (node (node (lf 12684861589) (lf 131953475846196) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 122609976533143) (lf 1153054011731607728)) (node (node (lf 55528894308389) (lf 1785946) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 68725987057693) (lf 3195139))) (node (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 1630279) (lf 6913024071)) (node (node (lf 963870386419851410) (lf 3473785) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464594523139899412) (lf 16040714443) (lf 130307900350637)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 5973401625) (lf 16577781975)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 123710025162911) (lf 3326221))) (node (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 663561) (lf 7584145449)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579666835849238) (lf 5839167571) (lf 1957999)) (node (node (lf 123705863954589) (lf 126456722931776) (lf 123705863954589) (lf 123705863954589)) (lf 103916399583387) (lf 123709622509721) (lf 8389615675)) (node (lf 1035923583082487970) (lf 860289795624386718) (lf 141302345490649) (lf 3490073))) (node (node (node (lf 117110136283283) (lf 3277151) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 14497259716) (lf 1080995317645164718)) (node (node (lf 6644129827) (lf 119861129461846) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 14899962058) (lf 140754468831420)) (node (lf 828759099802173576) (lf 9445602264933595545760) (lf 6778806339) (lf 3375401)))) (node (node (node (node (lf 13020446866) (lf 3424567) (lf 13020446866) (lf 13020446866)) (lf 3288703013) (lf 46734412128323) (lf 7315693637)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 5436465223) (lf 68726792478765)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 101717107974297) (lf 1108007568621101206) (lf 1007667)) (node (node (lf 95119098552483) (lf 131956428636256) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 1826911) (lf 3350935))) (node (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 56630687883331) (lf 1108016365720846534)) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 99517816152213) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 53332287332377) (lf 206716306915384)) (node (node (lf 56628540137507) (lf 138554169589866) (lf 56628540137507) (lf 56628540137507)) (lf 11732412989545260630046) (lf 1008928926708973726) (lf 3260687))) (node (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 58829979623499) (lf 8121098341)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841239) (lf 6107619411) (lf 62129856897103)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 136903762026649) (lf 2072701)) (node (lf 3288670217) (lf 11806208975238779568176) (lf 141302345490593) (lf 3244315))) (node (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 1053955576194228418) (lf 109412288167125515646877738)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 15235063971) (lf 128657222615126) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 122060489179290) (lf 141304224686305)) (node (lf 58827831894059) (lf 1597507) (lf 6913024035) (lf 3162411)))) (node (node (node (node (lf 630829) (lf 3359035) (lf 630829) (lf 630829)) (lf 7315365933) (lf 55531042086981) (lf 125909316706469)) (node (node (lf 100615985488019) (lf 3473779) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 7449862223) (lf 68726792429613)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 53332287348821) (lf 1666398938913718322)) (node (node (lf 125906229436579) (lf 126459138850916) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 5570207763) (lf 3457353) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 127008023109831) (lf 1108016365720617126)) (node (node (lf 119307280507029) (lf 3441021) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571348) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (lf 9150418326558640242840) (lf 8120967257) (lf 141303956054201)) (node (node (lf 127004935774371) (lf 138555109113976) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 1843297) (lf 3227925))) (node (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 12175328513094859710530) (lf 8120999977)) (node (node (lf 10404368998033204142098) (lf 128653061865496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651925142) (lf 6107586579) (lf 132507192090855)) (node (node (lf 864779649745649816) (lf 123159530176596) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026805) (lf 1117015867454570648) (lf 14020088513050138345532)) (node (lf 92919941079177) (lf 141300197744829) (lf 1153045214564909264) (lf 3277089))) (node (node (node (lf 954862087519248530) (lf 3514795) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080969475564880044) (lf 5436448837) (lf 131407411765419)) (node (node (lf 6241361947) (lf 105565196386356) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 12617996333166656897094) (lf 141303419363505)) (node (node (lf 12013887651) (lf 1753174) (lf 12013887651) (lf 12013887651)) (lf 106115557187741) (lf 53332555816989) (lf 141303956250817)) (node (lf 129204227498147) (lf 6644359235) (lf 15772459235) (lf 3506479)))) (node (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 125908377247941) (lf 125909249589412)) (node (node (lf 819742003801809042) (lf 3375481) (lf 819742003801809042) (lf 819742003801809042)) (lf 33538661720085) (lf 14966989007) (lf 132507057873101)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 6510288983) (lf 16510632114)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244535) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 5436399685) (lf 843877)) (node (node (lf 119307280490633) (lf 3383707) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 132506252353743) (lf 8855504637150434525356)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 94905178124558541550665770) (lf 123709622509781) (lf 136905708208312)) (node (lf 127005338427555) (lf 864796144299327662) (lf 12986944728738600517664) (lf 3293463))) (node (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (lf 11216124826914795126824) (lf 120410282221763) (lf 925737)) (node (node (lf 102814874558611) (lf 1245208) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 12544200349672429731860) (lf 132507192058031)) (node (node (lf 2885984291) (lf 131955623329876) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 104576584825608357357961290) (lf 17181941996)) (node (lf 6789194545579406164104) (lf 141300197728441) (lf 1153045214162190496) (lf 3227941))) (node (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 123157382692916) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 12617996333166656798742) (lf 141303419117745)) (node (node (lf 29139809902627) (lf 128657491050586) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 53332555767885) (lf 1157563658807279808)) (node (lf 129205167055019) (lf 13624713411) (lf 15504007363) (lf 3375413))))) (node (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 1017924579749298371) (lf 1876069)) (node (node (lf 10256777031044749778962) (lf 3342701) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12550840499) (lf 15906480325) (lf 68727060930667)) (node (node (lf 846764701413228692) (lf 136351522422836) (lf 846764701413228692) (lf 846764701413228692)) (lf 94300641436780481776779288) (lf 135804653068439) (lf 1153054011597390000)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 68725718556749) (lf 3219847))) (node (node (node (lf 1695903) (lf 3440961) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 5839052867) (lf 13208364209366475784230)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 14966972615) (lf 139104127639757)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 66526426882073) (lf 16577781943)) (node (node (lf 30239321546787) (lf 1884262) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 122610245099727) (lf 3162383))) (node (node (node (lf 801725406134829203) (lf 3424597) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 12101460473105837752328) (lf 991335)) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957927) (lf 6107603027) (lf 62129856929895)) (node (node (lf 106113677910169) (lf 128655746220096) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 136903762043033) (lf 8255266907)) (node (lf 1035927981531652258) (lf 1581121) (lf 123710025179297) (lf 3522841))) (node (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 120409073901723) (lf 125355600674856) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 14497259668) (lf 1076488969238724782)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 14899962010) (lf 141304224751857)) (node (lf 828759099802157192) (lf 9445602264933595480224) (lf 6778806307) (lf 3408169)))) (node (node (node (node (lf 2751668233) (lf 3506487) (lf 2751668233) (lf 2751668233)) (lf 7315267629) (lf 55531042021443) (lf 13134568224772871192612)) (node (node (lf 100615985504407) (lf 3359091) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 6376005711) (lf 68727060930661)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 136901614297269) (lf 1108004270018969750) (lf 811091)) (node (node (lf 99517145063587) (lf 136354475212896) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 53332690034775) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3490115) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 56630687948871) (lf 1108016365720846502)) (node (node (lf 84628054252196339615170568) (lf 3375485) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916265447573) (lf 1712209) (lf 132507057823917)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 8120901717) (lf 141303956299993)) (node (node (lf 56628540203047) (lf 1917034) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 1008928926708908190) (lf 3293455))) (node (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 58829979639883) (lf 925797)) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 5839151171) (lf 62129856897071)) (node (node (lf 123705863938201) (lf 1572928) (lf 123705863938201) (lf 123705863938201)) (lf 846779546229620890) (lf 136904298930329) (lf 1711436586065690716)) (node (lf 89462576903014139050622984) (lf 11806208975238779568160) (lf 141302345441489) (lf 3277083))) (node (node (node (lf 810733705035423890) (lf 3440993) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607913) (lf 5436448843) (lf 131407546245323)) (node (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 1761367) (lf 132507192107217)) (node (node (lf 11476983971) (lf 131955757547606) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 53332555817045) (lf 141304224686273)) (node (lf 58827831861283) (lf 5033730115) (lf 7181459523) (lf 3244331)))) (node (node (node (node (lf 147339658756124) (lf 3391803) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 11953940565911115702338) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3506547) (lf 118208171532435) (lf 118208171532435)) (lf 6863008549520194945170) (lf 100949364644900102929465414) (lf 110016382146554406048989228)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 5973401685) (lf 2023651)) (node (node (lf 99517413531813) (lf 128658162139236) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 53332690001951) (lf 3547567))) (node (node (node (lf 1812127763) (lf 3539273) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 117661570228418) (lf 9076870067985174806694)) (node (node (lf 101715631349911) (lf 3473789) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 6510223437) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433495704) (lf 6510288921) (lf 140754200477912)) (node (node (lf 100617059377319) (lf 2031736) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 53332690051161) (lf 3277077))) (node (node (node (lf 10182836931263069331474) (lf 3539287) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416605737) (lf 113813212455107) (lf 827433)) (node (node (lf 87421711769747) (lf 131951596797976) (lf 87421711769747) (lf 87421711769747)) (lf 9076626847213796245654) (lf 1744981) (lf 132507192090831)) (node (node (lf 1008894837821505688) (lf 125358553464916) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311931) (lf 1117015867454554264) (lf 14020088513050138345532)) (node (lf 101716705222823) (lf 106115691323553) (lf 1013431976446263456) (lf 3293473))) (node (node (node (lf 954862087519273109) (lf 3539297) (lf 954862087519273109) (lf 954862087519273109)) (lf 1466419) (lf 7315497029) (lf 129207851638955)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 103366625961301253300994070) (lf 141303419347153)) (node (node (lf 15235113123) (lf 123159932829786) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 68725718605909) (lf 141303956119745)) (node (lf 129205167038635) (lf 6644392003) (lf 15369789635) (lf 3178801)))) (node (node (node (node (lf 13691617436) (lf 3309887) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 116561924366530) (lf 1062975421309026468)) (node (node (lf 963857191877664914) (lf 3408249) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464596172608782372) (lf 16040730831) (lf 132507057873069)) (node (node (lf 10805829787) (lf 136351656640566) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 66526963769431) (lf 16712130791)) (node (node (lf 810742502202319010) (lf 1867876) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244527) (lf 123710025195727) (lf 3244301))) (node (node (node (lf 12013707411) (lf 3490125) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 581701) (lf 6913040425)) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (lf 11437260579666835947558) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 10625612834976808796184) (lf 119859653066816) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 140754200232120)) (node (lf 127005875298467) (lf 864796144299327646) (lf 12986944728738332016672) (lf 3375385))) (node (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 129206375243971) (lf 991273)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 12544182333624451366932) (lf 131407411994831)) (node (node (lf 6644080675) (lf 136353669906516) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 104576584825608357357961242) (lf 140754468831420)) (node (lf 828759099802173604) (lf 141300197728433) (lf 1859683) (lf 3309861))) (node (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 122610110881991) (lf 1153054011731837136)) (node (node (lf 29140078338083) (lf 131956025983066) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 68725987057749) (lf 1157561459784024256)) (node (lf 129205167022243) (lf 15235326147) (lf 15504007331) (lf 3391797))))) (node (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 1613893) (lf 59930162520133)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 1695823) (lf 68726792478821)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 1108007568621101254) (lf 1007715)) (node (node (lf 10773132750418941878306) (lf 126458870415456) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472861) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 1695919) (lf 3473729) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 5839118407) (lf 127008828350631)) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (lf 101716973740197) (lf 16040714439) (lf 139104127639725)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 6510288981) (lf 16577650871)) (node (node (lf 30239724216359) (lf 131957099724906) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148511) (lf 122610245099679) (lf 3211535))) (node (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1663051) (lf 8121016361)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 5704933443) (lf 62129856929871)) (node (node (lf 123705863954585) (lf 131954281152576) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 136904298930389) (lf 8255266875)) (node (lf 1384489) (lf 35738356260897) (lf 141302345490641) (lf 3162395))) (node (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 129207314768067) (lf 109412288176133265261609034)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 118761551593620) (lf 1974385)) (node (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 122060489179290) (lf 141304224751841)) (node (lf 1400875) (lf 9445602264933327044768) (lf 7181492323) (lf 3457321)))) (node (node (node (node (lf 1245321) (lf 3522871) (lf 1245321) (lf 1245321)) (lf 4094009381) (lf 5704884293) (lf 130307497681093)) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 6375989319) (lf 68727060930637)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 1108007568553853078) (lf 811059)) (node (node (lf 125905424130211) (lf 138553498501216) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697964) (lf 53332690034767) (lf 3449251))) (node (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 127007486173379) (lf 1071983720075411622)) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103915996881045) (lf 53331750412365) (lf 139104396091597)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 7084382990303170461848) (lf 5973385241) (lf 141303956299961)) (node (node (lf 10847144907794660253730) (lf 138554572243056) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691405487) (lf 1008928926440472734) (lf 3326223))) (node (node (node (lf 46731190542357) (lf 3424599) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 58829979607107) (lf 7584129065)) (node (node (lf 50031738707987) (lf 125354526933016) (lf 50031738707987) (lf 50031738707987)) (lf 7010591510958326464662) (lf 5839151123) (lf 61030076833871)) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (lf 855786745484361882) (lf 1008925627905638552) (lf 1711436586065690684)) (node (lf 97318121824421) (lf 11806208975238511067168) (lf 123709622460577) (lf 3178785))) (node (node (node (lf 954848893111279762) (lf 3473761) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446912544936) (lf 5167996997) (lf 130307900334251)) (node (node (lf 2214830107) (lf 100067638165556) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 12013854883) (lf 136353804124246) (lf 12013854883) (lf 12013854883)) (lf 106115557187765) (lf 53332555817037) (lf 141304224555201)) (node (lf 10994736874783114616866) (lf 5570601027) (lf 7181459491) (lf 3260715)))) (node (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 125907840311491) (lf 129757741859012)) (node (node (lf 118209782145171) (lf 3539315) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 14027448523) (lf 132507057873125)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 66526426882133) (lf 2023603)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 12913153249393756454942) (lf 3383707))) (node (node (node (lf 5570256915) (lf 3162443) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 126457663250626) (lf 7584145509)) (node (node (lf 88520954912905) (lf 3506557) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 62128917192781) (lf 9298240007368016167116)) (node (node (lf 53330676293663) (lf 1523770) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 66526963769369) (lf 140754200477880)) (node (node (lf 127005338443943) (lf 2064508) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 53332690051153) (lf 3227927))) (node (node (node (lf 10182981046451145187346) (lf 3359067) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446957) (lf 120410416455883) (lf 991345)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 1008911880453079196) (lf 126458065109076) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064504365) (lf 1794139) (lf 1711436585126035516)) (node (lf 97318121824393) (lf 141300197744817) (lf 1153045214564909216) (lf 3178789))) (node (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 7315628109) (lf 1071986469458690250)) (node (node (lf 6241361941) (lf 117659824472116) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 12617996333166656897046) (lf 141303419347121)) (node (node (lf 8338730055520019054755) (lf 125358956118106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 68725718605901) (lf 141303419248833)) (node (lf 102816082649251) (lf 97322144410151951708749891) (lf 15369789603) (lf 3211569)))) (node (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (lf 12685025453) (lf 125358017388738) (lf 129757741613220)) (node (node (lf 963870386017198226) (lf 3424633) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363464596172608782356) (lf 13893198023) (lf 139104127639781)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 53332287348761) (lf 16712130775)) (node (node (lf 1026915284316102818) (lf 128658296356966) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244511) (lf 123710025195679) (lf 3260685))) (node (node (node (lf 10403111059) (lf 3457359) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 4765294601) (lf 8121098343)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947542) (lf 123159329751244) (lf 9298226494919463764140)) (node (node (lf 88521357631641) (lf 123158187999296) (lf 88521357631641) (lf 88521357631641)) (lf 94905178115550791936065562) (lf 119311441764505) (lf 8389615723)) (node (lf 127005875364007) (lf 864796144299262110) (lf 12986944727638820388896) (lf 3408153))) (node (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 129207314784459) (lf 1925227)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 12544200349672429617172) (lf 131407411994799)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 104576584816600607743361050) (lf 17181941948)) (node (lf 792726454291169416) (lf 7121298999747529801888) (lf 6913040483) (lf 3211559))) (node (node (node (lf 47832446984211) (lf 3391851) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 135804653084887) (lf 1153054011731837104)) (node (node (lf 55528894275619) (lf 136354072559706) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 53332555767837) (lf 3162371)) (node (lf 837765199746654370) (lf 13624729795) (lf 15772442819) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6a43bc8a110ed1f0645087c096bf1dcc5a44b5d84ee2b7c16e8b5c906322844184b5d9166202c15f480f9056203a5adc675069d2d6602180e896af17c45a94b558e46001c218809b0a1d2d4e141871a96a3104426f4b4f864e0f7a5a2c8b116892d3601f834896970a5438d4b498e3a1cd25a3c51b16392d16457874c9687108c279488991162222551caa309b12d06144871a945717c40cc861a908f211c515829e90fb0afc43e82bc8f531ea40104b3f885213e2438c87310e12cf639f86850e9926ee16d83df13752cee20c86169673132c4254b378276212c59acb310b752cce3a1835b0ea11f9e3a187e696632a6c4344b2f83520b02596c8b9100a0a72371c6e30ced2cae142834896530d942dd8751164f29144354b258632031a591c2770539227e03182b68a6f14dc44f46038c061c6a590c05105412c7e2938b1d897216e2405c8a1101521ee450887a96371e3426d4b198bf219da58bc53106021caa58ac85310e62032301c005000e180a536c84d1162223a44fc30102761cac2dd8a6d113d2c4e54d889a909701f427b479780fa1e5c42584f696172c2c14f4b1188221362587c4c309b12c3618b8ad696172a6c3fd4b09862e0b52583c3510ec12c1619187369053130c26d47958f2a20a2581c46b0ad12c0613f82be95ff01f457ec39b057d2bee26384c913bd2be63b2873695ef1cfc343874e95eb1d1c13f8712887f13e421f80ac95e7000c3ef878391561e0a3d3c7a70041083e21184f88417083c10583d095e309dc15f4aef809a0a7a52ac05114a92bb61a983cc95d70bd413c835305391e663cc801495d3162c2ec4ae786ca0bd43c7875095cb130c571c05109b51e0617d872a8eff1e043bf4ae1885213ca3c7c8b30f1e227c3954adf86ca1d4256ec051053d20de0f481ed0aba156c06580cf089e112c4ef4391915220da1c7c391002e0e3a561c76d158529de25e8a7695b7010404d4ad9861e2b5e0dc81e2870b0e1c1c24ad58906120430b4ad38db606ec3164ad18d661d6a553c433154d2b3e3918431159618ac28786db0db22b3604c802895970024218862b157318c436d81c091cb2ae432d864d11c92b2636d8702958f19544ce4ab99572265a560c75b0d661ad45604ac58be2186a561c75b0d621abc560c01d157f0e1c3af4abd85ee00340584abb92e614f44b04ab98caa23a2473c63b0caa239a55bc4a3092e1c0a55ac38305652ace13283c2941f1b6c5074ab185ea1caa557c2630e052ab612086fc9557089400e4aa984ce0792419c88b10652a9e36c862a954b1a0430b4aa394522272550c5dd034618b254fc3250e6d2a763cb884b09e5213e450884e953722ec425481b8f56221c40d4a998332186254bc5f30e352a5603180e700892a4e0cc8a918be62a3e34b8618951b0a141b782b08f5f0c6c13683de8f1700843c587ae95170d6c19e4a89897216f2421c843116221aa543c71109b92a161fc8436950709dc1504a81861a1cea53fc0e7069d29f6355801c94f70e0c3af4a79939a1d4253bc6ab0e09299e3578a66939b27343ff4a75939a211252cc3ad14b129ce0dc862c94e3129c3814a6f849200a2536c78f10d929ae41187fd91621ff2534c59b0a15299e358801c8f8721cc3e14a658e3e285a403c80711762082531c78f113d1f1e45487c694c3227c45088248f9322ac3e44a5f88ce15a252ec26d07cd296e1bc834894b30a2c1694a578836007252ac4c309b9294e3908283061a0b4a3f3c3550ea11e463c887e694a31c4c3fd88bb1119293e2d284650ad5293635a801c94970ca439b4a498862143a523c89d148b22c44574a438e3e1504520c7750e6928fe29e873a947b0c7c39b4a3b93ba1fea51cca33053920163ca8804946f0ca451ac26d03c51e363c6884294671ff43c6c78d113a1caa1c2c385003928c6141830905a91e4e3c98846945f0a84516c847145721cc4014a299162210a513c3230e7528962b8875094470c4c39b48138f2e204a3aec69f0eb9288618f8a1f8ee61cda50ec5e70e25280e50187fc94371dc439a47ef8f9a221c3f74a1984f20d6c14e437f87020dfc00e4a178a7a142a50ac61b0c321214356801c9427186c30c84850839282e2538a0a942307f433f4a0f8db200a2506c71d0e35282e1268028941311fc10d801c940f11fc3ad4a058bee1c6a501c8b1113921f6040807f035506b6445887c835706ac0d689d193a2000a500c04709b527fe1a4812f0ac927f6073856493f70ec41a448798f2221e24fcc07d057d27ce4f9884a93ef1e343fe829e93eb17e438d47858f0a012c3c1800293e71e5c42049f186fa276a4f7c37d06f600724f6c29113d70a4c00549e98cf219fc11389e788fe00724f2c24902ed1e9e3d3879b802a1e143cd477f8efe000a4f1c5ff08ce19f24f0c04b00a6277e00180150efe22a43cc49dd9176201a4edc6a70d4a00724ecc28506de0d224ebc7190e2e27024eac68d13a70d943a749d180421e0c45587a6939f1e9c01049cd8f1e22ca4e5c3fd07f619da4e4c1b30c61271e048850c938306e431849bd85d21caa4ddc9bb137a27040cc89c5921a270e17f88de938326f417682e9033223824dfc5210a6625924dec2db056226ee4dd890d05ea23ba4ddc2e305d223ca4dcc9b91376253c28e8952937714a428b8964937325744b785131319) (ReplayFast.packedGroup 6 0xe940d18494987b26942148b6d0bce26b461dc69f0eb530e6195873c892b1e1c31686310f521b0c211844d0962125261bc4a708690fce2f8871d0c5500b661389b71212305c3a48279136a2644476897313060be428e84cb0e5622743fe883f0bba00b457581790c321aa432c89b0805b132c13c88ed05f2264428e872b113a20fc44d8a9b09e60fcc27b85dd114a21c43fe84d5129a309460d85e70bde269456189b1186e1c94490807f005930de4d889a508461354315863104961b842518c37005a00ac03f800b037a2482016c77f0f622d1c2b9856f005a06043cc4c378832101261ac5f10c2d309e613899c98671c8439c40a9814e02a42dd4c318e4230aa617c7210e720c4c18c88c4985b1c842a58c2b86321ce2614c0cf13bd309e32a88ec983f152c60f4a238e42288a016c2790ae615bc3cc835705462da401682f700ad30964d68c1b1299308e1cd894c98430be4261856d0e56227444d88a514522a6c43884f3087616e2432c25910c910ee21d84d8983f0cac39c4c1d86321cda3a4c7491305306e3ad875f18330e1c4ed4839827a114c41c87d291bf09e451487fd107e0a845b485e30bca014c02583570efe1e642bd841309b1237646e82ed05f223ba46ec8dd05c6237a448c3531121305e4c889730b1a260a60ac27f0579304e4c6857112fd30461cd83550795303e0fe8a7c896712dc25987a6981b01ac1c082b289f701f427d4c0b932215c44c14653933a194c4764c098d72007420d861c980f091c1258176980b06ec31a4c0383fa2f3433c4c01979a19da5ffc67f111607fa5fec12d01412fee4d6868713392fe609480e8932f26b44ce894d06aa2bda458c8b1134e1a1c4cb4bf7804616ba5fac6010b570a1c38d45a98b5600942d44bf38e8624da5f5c5ff0e352e5e096809c96ff2dfc299853911992dfe4c6853511ad2b3e2fd862a95970a1c38d816b056122ee45d88df05ce22f245dc2fd05ca2302458c6850d1a2652455c09705a522a63a08743125122560028289112922861ad87430d1a225c4e6874e89e313c416048998cee222c360487382ce21ca44bc183143122560318893856a0acc111819e912309e41788183053922361cd82e50795222e33b821b0cfd221e09d82fd07a121ce10b819c90cb09fc1cd82e503520af440383ca90b317ec56748578bf62b2a429c725172d207e38e8bea842b08ec10a4015903e0052010c86500411f5643287d48f7721943dd479f910e1e7a3c4c8870f11000e44380029073221c41c478791321e1a408c89910211f6e44c87da8f6f22643db47b391321eca3ecc8ab0fb11fae45487ea8f5b22843d6483f91622dfa41ec8b110b1205645888148f5722ec3d5482b9176215a40cc82b10311f1641587c488f321cc23c43f790e60fda416c87310a5125644584948e27225c38947f3912a1c4a3d6c8910e251eae44687128f47224c3894495907e125223cc83d08f10fde41683f684731fcc11c40218f5a00823cfc7ab004100563d180148f3b1e7400a47898f3e0052001c78900051e1e3c380029423180450848378e8e20da5f8c5fb16752fbe2fd86168c07010c3014bd38be62f4a5cbc28d172d2f9e3928be697331c945cc4a5b850a296a5abc72516ad2b4e2fe8ad2956314745584bed8e3a292a5f5c5fd13912ea610b8ba887771c7c1dd4a8d863e2a325d0c31b17412dc623e8b70841f0b0c15f81a30e22083c3194be9831a06541004215842a09ca5f3c28b17312f9609d82f30799287600d8396911f22c44478a1c893712a424d870297c71bfc24e870497c311942fc86dd0ced2f7e17089f897bb0fe4318488191162202457c8af0e552f6e0cb801c954f1c8c5534bd98ce215a23ffc8a10ffd2f5e391871a90ff22c443f4bd581f20f8a5e9c6a10cee11f430b48af915e22725e8c12906912f3e265894e979b1a6c34e801c8f4b1e940104bcb88b219da5e4c21b04012f1e2c1836d0ea12f16026836d053d2f0e07b829e9783059c1a347a1802a21943d04bbf81c2002a5dec73f17771a143a74bb98ae225425dbc5cf0e09120e37f84830e052ed609183e6976709dc03e82e105822c5427d4bb1948a213240dc81b00411e0e3c18002905f22644174baf86a22eb6023829e975700ec07d80729753059c0d04ba78e8215c43a648af916222bc3a74ba583fa0d1a5d1c71f0e752e860cc8a8c973f05e40ee4b4d85262d320aac11d01f205525cec14901ca04c25cdc4cb12a129f61a7834701fa27a235cc6ad14f91ade35b801b0d712e660dc82d0972f06f416c4b958032005c35d4a178ebe0ef62b28563044e03f4503801c877704ac0978a1685af0ef401183ba859f0b5c38b82ce94e71c945394b9380fa148c27c4b91886a12642538700971f164c2de848b09e50f6e1ed83d305a12e3600c801b07192e2e09783be9713144c5874b87856a0ac4081806e925f24bc1aa8944970b120c25f4b8385ca2e0613f839b05792dfe447871296fb063c30c4b118a4e13145884b7b843e0e325bcc27904ee242a5bbc53d09c92dd6095850e96e7001c0048b4a933f177c2f0899e95eb03f42b44a6d95ea29b442547a591521e925b8c3fb08d52dbe0818a6696db1c4c53684f296d7008404187ab110e1ee25b4c27905392d9e39f86870e992d96346841116c71d3453a84d8908b22844224b618516)) (q (ReplayFast.packedGroup 6 0x9e41ad8bc7116622b43ff881318b5324e5e389cd1789324645b88710b75323e25885bc98670c4c6194c8d8cc607ba29fc7270a7d322e272895c99132da44dc817b13bd321e267803509ed2e3e20c84e2903b09e44dc829f0f1200bc3eac7cd01a51ede5d684e48753155c13c800306b60ce45f9899111da15f459988b3115a22dc422884f102621c464282df05f20bc417b89b5129a236c01689730a26130c5c4882909921eb41f8805307520cf419d81630f0e1f2c0698595021216ea1d4c5130752046c08685ba8753144c41480530992130c13c83a9046a0cfc06987cb0f8e1edc3e78083027a13e421d85be87530ea440e87d5004204f45c74c858afa2ccc4598a630ffe211413c835b06722fcc6368b6918be26e414f89b502f6012c02888db18aa25cc2618b890f5a0fc43bf840f0f31320613c88b3115a1ffc4098c810679312639085451891320613c8c5f053e012c06944c98992012c26d4491892213ca205c7a50816273a001c003121131ee38e863498d71784480440b8f32102c3c140039322000c4db4c67880e186a528c5f30c3122462f883f30862284a3aec16d03fd03be1d9802880071d7400180ef0e8e26b4476865518762672077c8ed01de0bc4635894c81df23b413c8a5101de236c63d894d034b0d4c63340ef94a223b432e89b509aa09e42ab8c6b129a0d4c62a89730a26130c60e892101de317c4dc8b69053e05e40bd804b034a3204448899c9903177419c86190d3e26b464085e719071c744d24c8196e6284a0d2c35304f21eb43d58817104a210419e8c61190103be289835304f21fec40187fd13ba204c3c98823057e0af419e8c61079a0f2c03f81a501de0954640cc7901a531f6261897294a323b432e89b514a2144c295897311b631ec6158abf929a0e6c4904a5191da19744da827918fa25cc2618c8111b60144528894d06a60e741cf813b053e1fec40187fd15361e4c438882310522e3c443857f0af61e9412a879894a32b0455f875b133a276c0c189ad054217845284c8191da19744da8c6b129a0e6c4908c1d8e42307263fc847105131ae5608c6a98fb09e463d894d06a60e6c4908c2b11b6014409d829f10061f0c55e4c2b8e3e15146154c7b95822b0c4ce864f136131e63e587cd0f0e1e242bd840a98ef0a34147800a98eb1c9c639850f0b4a00a2639c433005131c6294872b113a28a43d287a9139e1e64629840b0f0e13240258b1a8817131c20584d898df1c9c6244c6d8a521caa3f7c0d30fde07ba016c32b0e3e00b2635cac311c931a626385ed0f59319e0288be518cb29ac14f4c638c0207cc33c4c6186a604dc1e64c5f84f20d6462ec053053d316e14f80f10679316601780d2951f17c45474c578be2186250bc7ff14c60a7c395804710b71444272475d800626dc19c845312c10ef63af83bd0eb5114e3af875b044e285c229869f0d66007407e81030ad213a4236c4a116e1114e3af875b044e285c2298103003a281c2b4803b17f1114e11384e9090a107c00e83fb15e9000e484800313210e46369862a805b151439c400384f2216c016874911da26dc4b08983098a15b423689b505f214a4395889d114a28a43fe883d107e21c457184db09b231442ee805300960fc41c8859108a626746268aeb16d20d443ae89ad0bde000c3bf87d30f3204f423985be989b101c46fc1790c35114e0c188de87230fc42ad85b908de12243cc83910efe17bc229446d92c215b426288ed04f21c7c626899d18aa236c29582f700a228bc571846d02f22104424858b0f561f142ee800d015a01dc30d8a1307f2143a62ac71f18a911b62b684c504f214ac5178ae302f606044208a2910561eac435855d0ab616e406580cf07ea11b44ef4c4d8e3e09e40c18c4d11b631562a2873498a715fc2bd879a98a30be44dcc2791371313e147871a95f705ec0c08afa989b0bdc517c051145e2b8a625c4c709921dfa571c52b15c5134e2698786938f1c9c4e3453f8a7e3126048850a988f17b4268883e90b7216c622cc411369310e354875a988319744764c3f8a7e138a61ec1790c3130960bc861e9843186c30b822503392a7656a84be94db024416949b986ae269e0c0829c90b700b4428c53d0e3e1cd224ac4b9134d00b6613802d136e305c24a89b9136a2644476897312c2260c6108908906f210c26c47b9953a226a24acc170e9226444b989611306242428984c304f230ec4d6849512e6258426189910ada144c4d2871d0e6a1cdc2a782db04f20c641958921129a0e6c1a98837108a1ffc26c87b916d120de40b885b106e0cea3dcc40702f22b122b9c0030f7115be0e0807980120594509402d984e00b44db8c170e92264447689731306242428d8279099601e461e44958bce08e62148b6c80f3132c13c8495129a0bc41a985f10e3a1cd42a588db0276003461d89ad0ae61f043ff884f0f5a02bc55e8b6909e617b42f7807b00f201340bc81810846109c3c1877f0c3618643cc83f30c62273c20386810ade112c25a86c303460e7412881eb08f208e22b9c13b06a620944368be5110e16ec2de839d073e09542b9856f09621e9a24ac4cb078a288c6128921092a26942f38a6d11b6152c61c44959446248416f8279099617c438e8c1f11b600344258a6d00fa214442a85ed0bde1f1440780af015a0afc16081350092) (ReplayFast.packedGroup 6 0x2c00e83f18bee064430c43a9932215f42c0835b11da00341f88abb07ee029c443839d073e09541d443f7879223b21f8c9910afa2584272865b008e26c455e8773027625321e4ccb112990726476865d136a26440e489610a4e15f459988b710e222cc405827906b623b462d88db18be286419c8bf30792162c1f88c49129a12dc3b989b087e3211413c829f0096317c26c87ad07e2103c64443c991da28640bd857d166622cc4228c5f13720d6c13c829f009631e445c8795116e21c419c8bf3186232d41fb813707920f2c1ce84b108150f26456882b1166211412883c90816320424484c50ab50fde4a68773163e26c20e4c279143223b432e89b51322220c2c583f70b6a14d428d8b3311b625cc459853f14ca202c490807703920b021fbc88311da19744da835b04f2135419c8bf3132232cc4a68c990a962aec46d858d0b2a164c5e2813b07ee160425a8b33164e16fa1fbcc2f103a273c1ce83f699330d6c64d488391da0d6c13c829f008e1d2c659894d0ef61b9c42d88ed0cba26d41ad8279053e13544dc860506722fcc4c88c990a962aec46d8bc5009204ec65a85810f42322444184cd084a13cc5b6884d0bda291434a874e996b32445994cb38cba26d4658c77315f5311600189b719423112657ccab136132b620784d89893130c4b9871f0a8a3124285892100ee2bf2655c65b11d932a634f8a50994f2ddc28d8972994b152c39d4ca38f2a21d2650c8ed0eca2bee32d89b0896f05ec57d8c4b096e1f3c2df810f0279327e26284d8993b17b43c34c9b84f21eda64cc04709c9325e2fa85f70015324e02384e8991b058c6464b4389862d0a642ca45101127364e68b3298b70bdc56e4c59939a0a7a62ac5110e7530c65998b270b71033e17980ce964b02442a28b24985f0bdc08b89b90f3530b65bb8c2b8892159239cc7390ac5307e34b8616978721cc33e4bb98fd607ba59cc5f10d521862597c35317c92bbe1468a178c021c6a41cc1e7067520c60948044905f11242b447d38b5e1ce609485688c1704f43cf87d288e706fc31a444981f600ec03643f784f20d4c5f2833d102a208a1acc27906b10fd634f876086b30d645e1411784f20d6457740cf84f20692001c003121103361ae874f04120cea054c47b097d029e1aa813b0799000e00180a711da03344b0811711da0d6c6058b33115a204c19c8bf304f20fdc4c1833d0196033c0668961116e21c441588b314c6202c3ff899116d226e414f817b192e26d41fa844908e6248405482be8893236c02b8c550f621ed44b9877f0f12132c224855a87ef23b40668961022e23b4066896118162ccc45b88711166213c40587ff1306264413c835b053e011c32e89b507ea0fdc46d8473124214d44288b3912e511ce3908a23129a04ec2dd85110e690fd64288c16819b302c59988b710e222b441588b3108a260c4c8827906722fcc64284c505be0be417882f70f5a24844da88db0c16156c2ae80cb019e03341fa8511185d0fd61fa85bb0b7204f424487cf08e617bc3bf4665948a2cca239c4d90b7616e423988388c1730ac60b43ef8afa2ee21d4c79b0f3a20bc1f7413581221c9c16940a7875223b44b080a7022f0b7c17c82f7124226d461688da814f0ea44b088ed1322155c13c800306b60ce45f9811718b6182c4da80a70ff6200c40289dd10261f0c45c833d06762ccc3a782090b021e243e685b7057e248461688db193a144400680af015a04d462c45b7822200d406940a792c2182c4da833917e6316c13c835b16d226e414f817b0b6e22cc45688b71172202c40988710f2a0cf419d802f0cca029c5f287a1103a32244a687f1003e04440f782bf0bda24843d687210626133455d87388ccb00bc4b088db00ae152c61887b112421f1c15f811101a516de1ad8279053e011c19c8bf318b62ccc3a7858116ee139427489730a22152c20388db0092003464484cd084a16dc4dc87a10fe22da40bd8279067a0cec40e801f022a32345b6460b9932182c64d8b328c170d6c13c829f008e26e44b0833917e6316c2c08a1709ca1e7440b85110f660cf4395881d005e2294088810900ae1f0c00680ae822f0ea44b088ed1322155c13c800306b60ce45f9865d136a045c45988ad116e1ffc405881310e22da414f804707ee236c0538c930c15029e2c080a68c1709e43ff829f11b601244768b6902f626e433287a119120cfc3f8823503de17b43d684cd10a225ca053cc9d0a2212d42df813b014e25340e48a23058224821fbc8ed0a9630c449080110736253460f832b0e3a03144d28077165d045e4b088ed0cba26d42ab835b06722fcc5998bc70e9e160434083f710021fec401883315361f0c08b868b0d221a4c4d689b1133a17cc213c61910e619e436984158c92269208bc9610f361e74417883111b632742888abb001a045c1f7839d074a2534511892087df046c4e78427088a13cc30583ef0829045e08b810d015d111625884270889046e08d8593139d32763248c830e6920c62a58c3112420e6c61c894c87ef09e45b489b9053e05ec3d080470fe22ddc27284e912e614442a5840711b601240068c89099a10941fb8665067e16de40b8831109e11142db84f28ccb044c40e43f7846a07bc646866507ee1fca64dc8b314c6325a64cc805114e325e299872a992b16243c4885e98b7))) (q (q (ReplayFast.packedGroup 6 0x2986180813b14c134d607e80e89a671dac3ad4d31842e07fa697c0ff07c934b615982b70646067a695c7230c6934a61b287569a4f054c2ec4d258bf21b4c317448f89f2123c27b4ae989ee2ba40554d23861e0eb45f34d2180fa02aa4e6c9cd1431347e092809c8ddb1bb42ec4d1d8852132c2c684f29037169c28543ab90360eaa68dc23d07cd346625d86fc9a2f15f4572871115c53456265858d09ed344e2be8b0e9a231da439b4d0f8bd217ac3c34d0d8ac6342e25486769a1308fc1394d078492070a682ca451045340e3a1874e846f1cfc3a8422f846e08ba0b0c16102b20a72117c22f07952ba60998ae8841f202c427820e9a030de415b4cff8e7e223a67ec5750e821d4267dc4c50aea136a4d3c77116910d861b089a695e72bcc0d74cf983f60d3a67bc7db0311317612683c0810309dc16e83a301020afa1b1c36318b929863958a6107992bb616e839b15d92b961b280510afa14ac14f88030ffe1e4c45984db0e122b7a21fc4c30a320144667829f0ff6200c54d87c3087d211e0288519108e2b925a8c52f16a133d662c874e89130dac2444b138e562c4c27c44518a2e1caa1f6c3ed08a132de2628cb699e7020427b4cb780a232da678c7ab113531861cf8c608f030bec3c04cef8b1a2d1a676c35b115d33ae0fd86788c0f29143a68a29107e181c26c45e584da07922f1c5e30bca1dfa674c1e103ca08f4139488d84b22232585c4c30a320144585884a93bf130c5708b31163d210e42185ba88272d1c436886b109e291427987090e991036209840d13bd339e3d588ac99b71b745ff4cd9894215a2651cca307991a4e34983670ead335629d84e498571a8c350801c975f01a4159442b8032005c35f438b885610b44e8438987120e2c00e43c78e3a26941e38cdb11b518f666b89a4878f30ac31e871d134a1c84490871f12e61cbc39882db19b2253403e840704ee2ebc66a8961098614640288ccf09ba210442489dd0f8a0afc1e380aa99ab26742ef8ce31306132c6738cd5126d339e1cd8749057e3396407871299c7114c66ac75f0eb60dec1be848500392ebe03e840704ee33544b0841b0852148c5d784cb1306114c4f7875e975f13e442687fd0ebe2ebc2724cd584ee33546674ce1898a15b45714cdf803a002c03084e48c87190c476405980b2002a66ec0df0ad130ae4db863d080e1c84490871d134a1c7c4b9873105b633644a68c2b19b70cb466b4c2b86ca10a413b829711b601f42918ccf12c2336c42684f909f6132c2c589831856139266dc3650ffa1eda66cc71d134a0ca466bc64911d9333e261851900a2211c26e4ccb8e3a2cfa663c51f0b2613ea59fc63b134918f6390892104ee0a5c38e89a50e2e1c5416d863d136e332c196832b11da25340d48cc706ca0a743fd89dd057a0e641cd893719ae186c610819110e60d1c1a780fd072d18f639089210e3a2694397871505b62cfc4768cc7199e24dc66c863d0ebd308e03e88da8c7b06a413b8351053a18f43fd899d13ba14fc15e83871845336647689a50c2e335e31e899c999f1cbc3ad8b3f11da1c744d28ccf06fa18f429f899c999f1cbc3af4b3f8e3a269439089210e3e25cc397873105b60ca41968b3f1299331e0bc8183199d2cfe13b88db00fa331c66b87bf10120afc27189610a322cfc05583c7053d335e46d8cc70ffa0a7c66ac3510ebd334e28c8ae499a30afc4fbc9f71011333e30d899c99971cc446d8cc70e3e25cc390892100fa1c744d289b719962cfc666c4e312c1332e390892104ee1c5416d82a1053e05e41b2861b129a2674194818311d92cfe28c84c30ff62a6c59f4cc9869208641a74cc7808e01442738960998b0d544324cc38522002a660c70f053932fe0cc86a30d420ac415a810300390e462fc8390997b0dac349874e9977179413d883e99730c341684cb786b615d414f8a2d09b532d6092809a996717ec658c5fd0015329e15f823705811096266842509f1326e0dc831703c13266024827d053d323e3b98a2297ff1c645ff4c898da618b2640c5390e5531e628684a5150931a629c852312dd312620d8616988b13142ae4c338ed61d7a3c0c53100a21e04501829e985f056c10381ee978b05740c44add8a2e130c27b8abd96261caa526c051015926e63e28854932f1dd4619478598d217bc3c24819903222e2450c7930fe5220e1798adc9067089c1c6481d87fe127c21a48018b461684014465d808e13722dac54909c914fe3598a4c8007000c48444b78e3a1cea25ac58306be1d42258c35d09131a443a7440b85fa04ec1e740ef876a03ba1e4c3fb08fa107a0e4c44909d1000e0018c4511da19744da81c905e20f221fbc41918ed072e63b871a839323b432e89b506b60ce45f989910392267445088971362200c40287fd0ee61f0c43888b9104625345998bc70e9e265c34083f711b614d40e543f7932215f44b0854b09ca138c02e863d134a1c7436985f90e36272c33c81730015072e4c8857d0b021a4c3cd813b014e221c1ce839f139e072c55d83a98b26323a0e5c9910afa25842728047039602c20e4c8ed0cba26d41ad833917e626440e488010ff6200c40287fd10662a6c3e188b910462ccc5e3874f0afa1a044b083a90a22329c29a84e307ee236a1d4c9910afa258434083a911b6152c27284e307ef017403384190836) (ReplayFast.packedGroup 6 0x213440484f09d2f33645b885689d2b351c15b4a3389d2138c023851114660a7a749cb0f09b213144b14e55803a0dfc72a4df3831a37ca748cd470e353a3e38c82b49d1b17c43154e8b8be23a260c78a129d0f101c5154e85832a0ae2614c5f10c59032e0658c289d0704a4145834f17a208641004e81851e00a40df8e049cff0d6c6df8e7d90320cf273dc34f04860b625e4c179139905d60ba8bc8859f02341674e798862002a73bc365079939d618a8011018139ce1db83b9005127062f889c08c6b10c431a4e4583720c3c7224e71812e32ca722cddd1b3530ce3ad8e4518652ee62548bb89cdf025c2874e6d8e061bf4110826e9cd71f6c3ce4e6988ce3842733c28306122e62732c10102a5398e14183091ca139860f181e1043a09ca72fc01d0836138a138c21d04e1397624c84349cb709bc5c84e59934a23b44848a2b133938262cf8e089caf05bc0b481de96db130c5b64e5580ca0aca729c3791b6a0acc0328a669ca306e439282d48abf15d42af4e4f8aca158c06f845f0039393640587ad0bd221f2725c71f0a7a141a41bc837118a0ba4460483786020bbc486440b8ada104441b8de684b309642054e49831a0ac2723c75f0eb639163578388986f18b461b86309c8707e40144e41886a18d2075c34d024e03aa1b8c37306e2007271fc9ef0ec10df63af875b06fa14fa225c44b0f4d38f63b58d4a9c771b5436b8028944b155c4548a249c7326342b6897e99e3130c67884509c6f0d1c1a481f51c6b037c00e4e33831a002a718c223034138be18a8a6c9c5b17ec0054e2b844a0ada1b0c7830f3609ec1b04e29890a13a2713c1991532186c2428d5a9c4b140c5fe4e23844e089415c4e219a0a364270fc57d16cd1bb637586ec9bbb1c9416a86311bba18b204dc03901352f460978bd09c3b1c5c38c8631159e386e12581c09c33107c2744e178a362b8270ac9b70e82260a709c379126d384633e8677048e07fa707c24503fd383619487730e7920c638c812d1061382e24f83ff08d1382622f801d01b21592703c71d0c59381604b82d89c07063c603409d886a001c04e4e018bae1bd42ea4dff825e37f609385649bf7037c1a64bb9849a04bc014436786ce095c1e5422f914e1e5444d89dd113a2054522874306aa09fc3f38d910962305419e833b08ee03cc3428799045e057c5dc4df9812a002a24bc497015137de261851516c937d6043800a9be706cc0f04df18a82141a6f7c1bf0c5937b6111834693cb119c22f80df01ce00744f2800a9bd716740144de991e209fc4774de78a2616342dc4afd85ba2bf26f2c4c31bc7339c3a6497585ce0e6c05348ff9206190447f43ef87de254c2ba8974908714ac09d884315c537860da82d09bbf040c1cb4ae984ee130c03e80510a320b844fc880d0f8620b457449f793ee27e26eec12b141535c6125802888771c3421d44558bfe1152585c277161522ae14788aa8c6703ec00e462f8c6618ba5b1c73f16c533b63a18cec819b1d0c066445588aa35c265bc279196d2c2e1708b0a95cb0bcc57243a98a360ea21b0c2f106c112d63a184b498931aac62444b18e8612c2222c51b0889311e3a28c4690af1c8c42b4dbf8e8636fa6d3c6db1a9130162fe8c0491571c9c4554d638c02358a646c20919191d76121875c9af3127c6d3460f8c1e35e2698c1671a6132d601f8cb49a3f00fc68f4ddb8f8a21223c6c78d09b137661a880470565375e2be8b88970f00140c98b869bab0d94591c2dd1645374e148871a9ba31da43ad4dcf8d121e9a6e6c873068d372e141872701220c2c16a4dc9800a01b26e3c74306b633d26e2c05105c20a7a446c3551119370e20c84e89b830d9459649c9886a27226dfc35b0e9d36f618d82b09b772ddc01c8a6489e313c44254db98ee630e26dbc167033d36d61bc87609b6707f433c4db183620b426d7c39b160136b613b82c09b5709dc459880b05812f7e13b8bde9b53152c25b420d841a084c1e84d1785e6345a65cc2831971369e1ff84369b4b1a643ad4da386ca09dc14f4b618e4e2d825a2cb4510990da61b48da18b0e1d42656c5851959367e18c873a9a77094c69d4d9d80ee294a6cdc30f1731124624984909b33064c15b4d97880e185a6cac74d154b101c5524d9394ea33ea6c8c74306aa1d3a6c7c4670ac536360ff867e9b171c2c4fc4d89880210da6c3c39917c93616073834c817b02f403a4b638d0a2d8a6c1cd05079936062d6850a9aff15f459e4d7d81ce15a26bdc3fd083d35e61fe8d389aef20fc40489f88083010438d46338e2a18ca6bac7250e3535ce03484e49ae31a8420b8677094e10126b7c26d0dfd35b63908d6b862e1cda6b4c379050a0d1a278c71109e1359e16a8d0705a53596003806e9ac707f433e4d5b856a0ac40818d5a9ac30a141588d5f86ea0ddc00e4d5d850e17dc15a82b10c32186c08184851ab7089c00e4d598cae26824f2c6010cda08944f28a7c9aaf1d343a8868f06be1e626aac37301be04126a9c5a71aa3038c2b244d38a7a138a268c4d109a5353e1428bae9a9b002c01c84e49a971d7c3ad837d14cd35260db862c9a8f0a1c6a2c2890015350e14485f90e2e0a1c005828517fe0ffc3154d41802a221434a4d3f80c601ac0754cd999b2159269ec10300d934ee12b87a69a73121420f4c1b8ed2306a69bc47d08d1)) (q (ReplayFast.packedGroup 6 0x35e42b141c9839215927efcb4100153f7603584e89fb70d6c13c833a998736146614fd9875e00a27ebc9611fab15f44c84fd381be15927e8c46b1af92ec65d88ade9e0f3c1c4fe4d85852636127e1c5650ac6037c7e14fcf8aca158c06f845b00393f3607285649cab0c7472a4ceb8dae33aa6f6cded03393f2e23286d50ced3ebe1d78fae9f93138c27480690aa539be3938e6f192d3cee2968f3a9f8f2cac1a6824504013f16202800a9f87007422d800a9f83088c1cb4fbf805203942b54df18e3e37c27dec46700153c7e25d8f1e9f533c3c14282171f513eee4a68355126d3ee61b8834a9f6f091c1218d2a9e03152c6b94bbb9d8a3c044c48ec5125e2eec7ab4ea38b4a3a8a65cc72119713ed625486e09f670a1438d4fb1850a0dbc18f834704760f827d7c26507c93eb63b2875a9e7714cc4a94ae1953625cc4d28c7d1df22b82496cf3b125911ce39284729f570994014479792421e5c46d437b86f61d827d4cd5f068d3d6e2618ae0938b271417482ed11c12d6e39c8d0d1eb5158638c856116b52e961488ba49f370a447cd4e358ac6159423e8e349f4f03941a74fa580163e8e149871a9f43167c0144f9f852217f44d581bb00513d5e7ab895a9f3b0d945dd4f9b83fa0d3a7cccebd00153e5e20d8f0e9f2b26442be89589f2703942cf8566935726ac0144bf7804e2fda7c8cf4509c93e3e0df82d09f1b3d1474b8b711f17009407446e39eaa34343714f89936e331649b89a5136223b44a68cc512413e1e3908b5293470a0c1868eeb0e3605ac44949579346255a7aecf5d12e13d5e4d7857d1315268e7ab89a29f0b0adc158832500dd2d662b4873916b13e0e5f987509f032ccc4844f7f97e63df25c1c1a917053df63a88f1911e22b7c4914f7b9e3227444784931811a00a2497c7510e9a24bc34289310fce251a7a0cc691e813de62cd85629eef2afc49b4f75926a24ac2be89249ee724dc4db894d1dea364263ecc7d12c13dc603384e49edf019c2da4d0d88ca34327b6ccd90051342e2328d0a9ed7242417a894c9ed30a0c18482b09ecf03f45ac43358b6a0cd27b2c5a70ac93d8e232859d0ac507b6384833d03da0e6c266893a9ec30cec7a4c11301a53c96792896f12ba146446b41ef867e0cf411a81ee97ab1d0c7a449d186ca248a3eac7890fa90d861b089ce874f03f45ea41ed867a0cfc1d283a703da2742117c92512b6243c49c8f59045d385e4ab894f1c2e254a697c1031a5d3d7e06e800a9ebb25942be894e9eb73d540144f599eb2243a602c029180a002a7acc39b12713d5e2be89869eab19dc123867c9ea70b8c17d88c09ea3038c0054f4f832a0ac27a6c4a316e137ae2cf8dea9e97227440a8937136e24245f98f4986b60cfa721c6011c8619e27a1c0d901c63d0a7a3cde900393d0e7a1801c9e8b158c094856896331b4c58c4f4398c6002a6f4c06100152de65bc8de8825304a40744f418a42232279fc1bf05b13cf6393850c9e770e6c4a04f159e2a1d445b3892e9e3f16742554ec785161c8438d49cb848a08fc114434587fa0fec33e8ec713960d142b5812f1e3d3ce639185069e6f0a2c6ba4f358e463cce4f6871a9e1f0a147874f31825600a2797c1fd0015072e39081ca9e5b1f9c49c4ac18ed22b0262dc8ed1212316c46d484393222584484894d1086236a4b4c9690c8225b2795c751136d3ca61848eea9e4f0dfc74d4f2592c214c428b88c89e473bd43a64f2186163baa78fc4a900513c76095812700160a3c0224f1b96822fd40054f1986b60d544794f17808a002a78ac92d0fce2502789c37f05653c4613f8cf09e133c247854f0f9abe0ada786cd8f1e1727f40054f0980163c1e01484a11af93c164fe8eed0ac53c0e32289a4913f0a2444f4f018ea215f44ac8bbb12b539fe13c8e7e996b143c283854519693bfe49b89b712123bd46df4efd9df6158a77ccef912c13bee23e83fb08393be628a89729def017c0224ef5935a1a144d84ef392863bc632089469ddf09e41a9833c9ddb0fec0054eeb85060ad2774c92105c62422773c03900153b96031800a9dc7025c0054ee187f210d276fc32105653b762b48edb81ce002a76cc28315693b5e4ce8ed58c9a26c25b6c42916d93b4e49b874713593b464ce89b10c9626d2074c03b01d13b3e59f899c9d9b006400d8392916313f421a468391621a0c4cd49ab83ee05da341c9ab0d0626ba765c99d0c9626c2764ceb5136d3b1e12682450cf13b165f989b69d3f3a7c4b04a8b825e049c2b340e981f603a2063c003126d031613c8a8a80e7031406380ff00e53aee75d8972930b26144aa4ec386463922760c32305613afe4d8899d0c6e269275ec5fd14193aee4c88961134a15f44ef49a18852268275cc9b1133f19044d24995933e26542f389929d6f26444b0851312e53ace75989729d6b1cfc4d64eb39322375c4b049858afa2612758ceb11d66231c28f89529d67144c28c88cc9d6325944a7852b11913abe48d8ead8c82245a755c57d127d1206240841c9d530a142244ea78e461432238c47119293a9606f810306993a8e2d380289803007422f8c009d430a1433c869b179a37ee6af8dfa824b049401f80a29d3f14a428b89910b3625ca74ec3a5074e273a74dc19906360ae26c4c5f10a1a142c2528d889d3309841d9c3b307cd34061428d0089e3) (ReplayFast.packedGroup 6 0x1256422880b1712102443e4083934a24dc4c88ecf010612543bd908712c2246c4324495926e3b3c04188e3092a1c8418682830e76153c4b0899112e615f45f98eb7125e17d42fb856512d21d4447f800a92d315f45f988b3212221148378d1310523b3407e8407008e412400e492f9c4e335a24aceb712c212544c848e38be61a5c30b86191df6066c0c98e10892b2fcc2be891b129a12543f3891111664254405869717062a64471491b8be6425a47fc35100b60aca24ac57d17e625343f388b3212a211434b8d971a25020e49b800311fe1dec6b688ff126e3adc7678961092a41b42f980a51b1e284c0bc89911e3215f44a68f7f116621143ff884f12e617cc0418b23121123fe49b8ecf1d6e25844c8857d1efe22b447f85dd0be626b463e8e1f121123fe4b9857d1efe22b445988450986344c20386170d2e26b44ab890891d317cc34b88998c2e186477d8197031e38422b9c05105e6333c5528dc68107344c20386170d0219042618d130afa1d0c48189a104f213247ad840909f237942ca80830bd615ca432ceb7113223a44b6891112760d54432909f11c523a6778857d0fce22cc422880b1a26101c30d81990c82246a44cc57d0e8625a4497889911660664422861b080e344a44cc64111d113be2f38ce6892b3c643a18b791d6e25a447f8bbb098622cc3d68ef31132179c7578989092a0e6c27750a18326284a84fc1991b1e284a84ecefb16bb3d54698867c89df0b7413c87431efa30c45ae88b30b2613ba84dc32d0e6d4266141907ea12f15f45f990950fce253284ad091212709fc4905091916631f44d685e70f5941b683689908967179c4d64367896616fa084c3670211423e7ac890f1272231c1738953129e24e448788c7211b029c845c80715fd30e63ba854d1871422613f835b05c2333a843c721061a1cda57fc27f05ce2bfa842c68d1361420e2a08734a10309b40f181e502ca38c40d083e9044a2eda2e7c26d03c607940b281c50496092438185cf07cd41fe3f78564a0fb0b7417088c4a0cb24e47ac9065121d41ee18f8329018d41e6326899ca0ef151439d5069929a41a448447ef81d20acc15a8ecd0fdd41d631d899ca0e726dc838c57d12c102e63b98a21063e1c7c39e85650ac6153c05c837f08be11fc23d84570dfa1c1412086e481d300ec07d806e8173409405c80e9024e0f8a837c2750e22280650082b2a0db26dc4a688db121241ae13c8ae4a0d32b9446d506792c2033e4a68f7711b6033c484506585ce029a82cc5df08224162831c8e713394186493894f12ca24ec06788c8a0bf03f42b2505d812e359a82dc75f15a20e221c2c75f070a281c2b1505991421362801c7670ebe1d6c8018388a0af1da453d4e4d844a388c72682b0a0ab1d947234e4d807a01ba6cec3991b3913be2778e4ca0a701f421f505184920712827c5df1339211e4b08973108e236a826c279121123a632488e8a0970c7c7c445ab8bee16aa824c19b1d1e388c30e50478d8a26b2822c54709c5410e1bf80ff07c52e1e1438b86a0830c9481fc54d0e753f7e0c98fdea07b17cc7c3503b9dce224a81cc641136140de22f8562a06b201c5c15005972601f4175900510a940ce41687f2a06305940054d799af21c7c65a8564a05f1c7c816c5411af2141a815c49f0ac540a610e822307c9401e03e82eb0581334603f804b19a137962be8de49cfb09fc3a183551b220e6c73e4fdb894611aa48dc94712362e0c474496b92d627e44694f2983323ca27e2cb950ec11fbe11180fd003904261e583cd045a04243f74f57894e128c7e249578bce387a1c5c21713c5046e2f485eb0f060e2c08d84f291333d5c32089568727119444c421993d208641c94fcb8636063415c4f1386363c4a73fc7431cfd3e562f98fca9e2b1d0c7ed44cf899e16540d54e1f8e8e401a44bc2f9112d2616003846a8d0f3b1478a8f75130a3e543438d911272387c49f5027829e1762681cf191a052d6e2ff846716b5409638b82b29dbf1c5c0328ede9ebb25c47ae893b0fce249a811c08b001540863af875b06f20e24242847f203f3d14274501d8e220d8a4f8c9f10ebd406e27284e32033112474b4d8583ea361280bc12d0b5d40561c182b105720a1c1c187610d4a276c353901300be3ef47a2501381be2f646fd4a6d850631bc3938dcb14da16942d38a6e9fb30ec47ec501185c62bc207fc0ff02020aca807c8c3118a1f9c46c500d8eda1d8c1f4814b14cd3fce34d8ff284fb09f43c3500b85220d32804c2450691401e13c87aaa00b203c161500388fe158a800c371075e0f9217ac35305ea0f2a6d8c28d1b613ffe1b88e369ffb0dd40ca828505613fee3a68dbf1ee93fe665e87989fef18047e58ff7005139a600485ff1cd13fde36b8e4283e734f4274418b831607cc1144ff5864e05441f4488b8bfe119c4454f2d9e5a24927f9c45f1ac53fc66fd845f0cf937ee1428dfb0039293e073829313fa293c1a785a703f600a2607c6010522303a6dbc2851abe38da02ec05d001536861c4876086db0db46d04c33842e36da0a9c76b1865047608e80f902a53fbe2968539118d22f617f830111793fb603184e887eb0fd4111869f0be6064c1c4845f1c213fae7bc898c9fd3167c2b24d338d5234ca7f3c5870b0a1e627f2c5f50bee3b8a7f1c08900153f8603282b89af3)))) (q (q (q (ReplayFast.packedGroup 6 0x250444188ce8877098c37f42579e82095c4d2893708763ae414b800310cb1dcc194826d093616bc0978bb4887724dc4b985e70bbe10ec4ce8cff135910ee4b0858b132210ec4db48619582306c4ca443b8e1a1c1c14b85130afa3df461888b3108a213c21d84f2873b1c0c5c286fe84af26947a0839d12e624dc4b084c30b1609e412b8c1b1da6204e41f884d1d85095e2c58eb704ae26da311ccd311b517ae46d884b12410e761ce8eb88b2f0bcc460439d926e3d041ce858b17ee165c4db8765077a307455f8aa515c22194410875b0ebe0d4c53380fd0ad212843728b850e06093c1e582dd0c7624522cbc297136e000c3b28d6d154a310a27bc7fb15363b0a249c76521351236003800905290e7649b896112e6130c673899084af1d0c13c8b6c822b17ac2f485e70bbe1d0c26181150d22095c25888b3116a22b442788891026188c27c84f3073a124c24686e8873b04642cb886110ce1f243c585b7073a3bba08ac1150b0a321a08ac74306a609e42618adf116622b4422884f102613243c387cb0fda07bc2db80d3022a13da643c74306a609e426182f10f121e643fd87ff0f9a1fac3bf8813153622cc0f785b7190e123c7b342f18f321e743bf87db00960a7c15182f103113dfe3e685b69ecf0d4c3a1874f0fce11dc13c8f67022a0e7c7774f678b2e2184433879b0f160e740664f5b80a615fc26d4f41810626d208dc70d02353aee77c8eba9aaf12c46ab440b8a26102a4d1c721134523a613b88e89de700147794e83825e3a0a2afc4c50abd38161478e0483db1c440f64d578e86355a209c51b08253c663bb90809dfb404c00e440b8986102a4fbc30713ed277e29389de98ff144c63f4ef3851e4172778c73f1f3929861428fc68a3b14745304e8380463a0a729c2851ca5279633889e49db30ebc7d84ecd80363ea265ac71f196926ae14889aa9d031c947404e8b80123a2a73ace750185157e3a0855e9c3b002470e4de78ada379a6e3c2791b8d2bf613b8afc98eb06fc63a4a6d861629b2761c5151eb53abe3928f8e97ab09e45ea40c58e86031274cc2871d85362638a8d889c5f0c3c74c4e038bee380a70fc7271c5d347628d8d1c9c0b1c9c7024e11837e31ca601c601180522fe1e288be9bcb0c1c76c49c18e523d02458c4a5116111be39289c087db11bc1f64c498be231226d2c3411ecd34de1fd8d3699cf09e42be874319ce2cca09ec4c315c616e42df8595027931fe029857f18fd367e2ca8d97826e16ea6aec6971f29344e01781ee99ff17cc34f861719cb427430c4cd186a62c8a1fac5f30d3e0fd430c408381063ae2662c6431349313631b899c98873b4c5ddc973126e236c4a68c7d124209fc6728afe975711fc35d4ab78e3e41da1c2d0030ebe1d6c113838520be0e32552c7651b490ef63b28c4281070ef404149698e0a2f8c25f43bd8eca0ef2423c847121123de83088f6921f2cbc4038bde90cb250c31d8940834b243c4778913034a2302041c083205e219483d89b712d22194186893706460c9416d89a514ab25344c888db1eee24844769035014d25a643280b9065a031a432c0830e3e1cdc4b4886493ef06647b489e387ba07924d0c923033207940f08261038921964db8991126e020c5d1854510ca25842be894d11b61f9c45c879512ea4264490486581061c7c39b886512d31dcc75c486581062e8c2a280b992c2253448489b7126e264483588da81073b3c0418865063e02e43ba8c39147a1c5438b896906fe158c77d898988fe185a4b4c2b312af03a42b2492f83323da2491c1931ab902e675c8083017221960418865191e3ae2480cb3314ea334a432c08310ca26dc4b98937121225845bc835b187224844b488da91d3014417089f690cb269481c8ecf09de24dc76780830ee6219419587370e2a0e9c1368002874f158c2b28efb156e185c54e86b90e060e9c12686e490cb000c3b98a4b04da0ca438a85630aca2adc0aa8b7107d2185c07e86b88107020c4db44ef91d223fa084c54d10f9020e041810909de0c34141889920fd13be49b8ecf0106042448084ef10ca3e22277cc7d134a2fcc49089ad1ee609fc27749018ee212cc843800f0c7a15ce0cc83231aba07940f08263038912ce2a683250e7904260848936824b014428c88450ffe295462682a48213253478c8ecf010604244b98125096624242f9889904f225842b988da91331c842a68d9e821304947678901126e25344d2897312122de42ab8961098617cc78c865f17e626c466289211eee0b7466881090d022262084c2dd1e32340c6e38e7d116622b445c80530f5a204c3ca85eb02120cea480c937024a12ce4b98909134a25842618f73135a255c456412581063b3c3b88125183a35b447f8973134a253449b84b312c123fe2f986970c2e186477d8bc28967130c78c8bf311b6242413c88830ff612cc3d5412592e604944d2487d865a1cf2092cb7911fe1c54480856517560494497887d124624e4462890d11e63c644b4c07d05c210fa497c7710a9a1cf419680110182053448dc6b91dfa185a480c7150d2e23a481b86170c32107443989e2917f41f417388be91ff2de43b887370e6a0b6c2a6832f11d221f44918939118a24344798f1920a521f65bc89371e32258449084c311b62bfc40487fd19fe220c48048658be6427a041c083136d) (ReplayFast.packedGroup 6 0x1b5401480e5069a3fcc6af437588be35f2043c0e7050a021c1ba82af17a2393a1bac0e7008a2ff44fe408780b6021c02242c38dae07ec75041a986f206a46c2800a835336d43528efc8237006400b86bc82331ca412b8119050a06a475c811b0bbe1a3c16185f7192e039c3658cc90d5a066c1ba8dff13963c1a365c28513fa039c5fe8a61055a0112161c6c5058600240c98a1500320ddc06f8dfb165607dc1e0802508d62a2a161c6c505861a42362c01703362852348cd5f003a037c530468f8bbe04640d48eb90e52095c491868f05861c542a7873a85871aac16186168d1f0a146af8d610566066c0748a608bbf3ae4394825702321244355832512462694161861f0332335a161c47d0585046e3948257061a1c8439d854f061a248c76385f50e420a142ef81990236359a2efc30d124630c479041a98e52095c08c82850be640f40d483f50d2e33ac30c81930bbe36dc6af834507822f4478545df88be0b0e20b8edc835304643948257050a17cc333903d124219a46db83990922177c16d8991134a25344d888db11da01f40d48259100e0b0a2efcd5f050a3584159819b01d237ec00e805f0bbe15a2248c325092119a62f986a108be1b8a333c3231c4d12461428d5f1ac20acc0cd806500390fb62be89b686c31a846fd411992e604644d241638b2616543d4878b10760fb4334866702c6327208cc991129a258439482571d9e046436284c306c21a3c48489b106ca124413b8691116621143ff8dd71646101c0bc83f50c363b242ee87ac8d230d942be8d290ea21a045168eb4892315f428984c310f622cc45b8845109e21c46eb8d17099212446cf840707ea26b421486d116d613e2347cecf02321b144db43618dce1b3436590470ef626dc48485f306ca1a3c42287ff1bae101c1b088df16450d8668b88db0a2615f42648dd709863d6c490872113be32b4204909b0b2a0d84476468f8afa0d94289886d1166367c43d8d29139e09dc16e86910d1e31fc3cd46c5877a26c436186050d8a411c1b485f3115a19da08cc94d02322642643ccc9040128b62f98a2c879f26dc46d83650afa2b94385875084a70e8412983ce823324247678119116625843948c8704ad28b61b28619145a185a643c641198a21ec4db83650afa34a456f89b10d023ad42f983f50c3228b620381791bae28b4591487b936e24842be872105162b7c54b8eb48c4b0a2c7638a050bea002a24ac72105160b4208cc94d0c82046208dc089192d04664848cd712c23b3c394825719a626444228dd7080e339c4228dd70afa144c43d884f098626b421484090bce13e408c862500ee24840d18c868233213c26184f30b2613e408c8845099221ec13b82dd0356125408d862499cf0fd44d84cd3936e33161de89b08917122c3124c878e420a2c5844c5b88ce3efa08dc3a102352e163b28d4a932f0a4c5e88cc91bbe0112471cec912c2264463e89b712422fec2be82771bc5177e2338f2e8787020c2cf859d0bbe0c7c3ba873d11c617142e083c304ca0f9c126870287871b941e18c5a84732694041859f0b3a177c11c89608bbf0c7c3ba8721132e0a0c07782d10b8a346c014423992e6020c82b8c870b16130c4ce8ef91242177c11c44f7926e24245c28bbb09ee26925ddc76720b513de27b85dd0bce26b4662903d1f120c8c4308e27001e1c5c82044f78106258463e8973190e162c81c87710966421c46d851909ed2e164d28909177641545c24bbb990e413c5dd4c878e8626da5ddd0390ee2421c3b884b31775095e12b89b4983f15f45148a451b2a375a430c1991246204e0f281e1047a07121fac5f3183d095e4d283f504ae204c43089b7190e095c1fa88131212179c2ef899d198b238c4d647978f2e2102409c9a510262422643cc870105204e82b89b70106204c643c58b1d7626c2409c9370ee6288c4b99057102626da62dc773063e288437e87170d56410c35c481392c21d0c26180830b163adc11c892089ef248427b88da847309fc11c43f5934a24dc40985e70bbe095c4848c5b133a0fd44d64c5b8106162c4b08973129a26444db870706aa15f43a888b3109e3b0a409c9a5126e095c4b088132071313666289b08c6f18dc4d84c3180b6002a5c2cc4d13612c564258b1515fd204e041881320aa2422409cbf7171624244098a5319721c84186863b0e7626742a789230166070c0cc8f209027162c4db874312e6424c40944f784fe40cc42544ef8e863644755874c84af26d408acf4104ae13dc49b859d0b3e162c08a89a5052e21844b085e70bbe1dd43878973136e00a44ce89ad06b613bc761884d0ffa2e143508c2b0982053c2ed854d11b6316c5858e2f12412e162ee8f55115b3bec30b4115822a1d9c3ad89a50bbe179c1b4c99d0d3e26b208ac9a50aae162c2d982970bbe179c27789610e0e25cc4d8894d136e3be47618115109a29141b444ef933a13bc4d644f7934a24dc7a082570b3a162c13c88ad09ee306c5c244f78ece1d6c3af822706a209e414b8b8d071a040461889610982176c2a6897309ee2502570cae10e69310e39a873d0e420cba618c7670eb609e434c8b859da62e144b048ad9e82162c4564bb5a10a36fa5c2c9731027130c4094b6d86523c6470648ad92c222b44b94ae1878e1cf24a0c94d1106236a456c4c304f226dc3a1881290cf)) (q (ReplayFast.packedGroup 6 0x42221dc02d010e1c7c2cd902c887331745f483c087ab0de43af43c38b3e393a11cccc319a5045648483651615027e1498a7e810f00b43948eb9010e045427b8909078608e2043c02d1d721dc4043809f050a2a341b7831f05660f541d684391872003c074834d0b9e30ca21cc36f151a30e40c9819b01d229842b48efb07e90f561b789d907c60544074409f810e3ae404f83b1075e00b43b880290b3a10e425d859d0e060f542ec409f9d7200b4043809f08762ab4831443b84ca00b43b8891b14ee091c1b89001068e053c38b86b9176e1cd204fceb9010e027c767802d191e30e400785cf11fe1b942ce84398946158a04fceb9010e00b448d8e3d0ee230e45118deb13fa10ec04f8b9d005212ec38186fd04d61afc7e78457087110ee6f588df005212ec21d86fc955b1dc45b68109001d246e0168771191e30e400785cf123612f41b88c430dfe2ab41358873033a0a441a34c43897a0dc435c86f9029e037c6978104955b187c6ae861892371bf435586b906e2053c06f81050bb2176c1f18fe900e2026c2ce80bc8b9f1dc419485cf1c1910e621c8f1e896708940d04087810e3b3a21dc69d1c9d091639e81f7878e2422043c02d1d721dc4043891b0b3a167c21d84b3005207dc5568c5d047e091453b86ff0d5a37ea556cc4301be03a435c8ecd003a12f45568a7698870a14595834f1abe08ec53b41f78b3e1dc41978c430e6e17040fb8c5d17d308fc38144b3887600b448d859f0b3a021c75c87710a9a12cc39a88ff0e2a00a40fb8c5d047e29dc37f86b901be15a477d846b169b002461041f78e2e1c5471e81f701be28547e08dcc83ef1c5c38a834f03ee15a477d8c20887700b448d859f0b3a021c75c87710212003c516802904c629dc21d80df169a0d44669871705261cd403885c502092d3675c802d010e246c3b88109001e28b42c58b0b92c225cc49089091616236a48dceb9005a1dc448d84bb17d2176408e8564923700b475c8fcd010e2d345f4891b00521dc44fe8d271a36064c0cd8fc29a4f357c1bb84bd1a4d246e5f48771065e246c39b4be98ee2153439a891b8e2a159406f891a969b00b43b88109001e00a41318a771fa610ee13186b9003a10ec0cb8d7103bd021e75c802d1c7a1dc43908d6b210e1cd439b88ff17d216742cf8029076e18940438b4d0179021e14587211d8e18942fa80e7010e35f26aec3fd08392fa63908be8847308e449b467d8be607d4615867c9a531d9c368408788d633240434c978be63b1a62dc00f03c9295677d89e794aa279c30b4be993fa18925a5c2771b892a963518e4e94b30d944844a558c36089430b4a1f84ee0b741a248df91be03944fe8f9b0015237e011802518b519a6196873a810f00641cb402d810e020c75c871f092a00b451080c6838701441514155849619fa016cecf010e020c33481c31d721dcc01685a70b4a1c7c6738a210e6e1cd428080bd00163a8c2fa83af04ca308454e8703082e091c80081551f7102f614980e7005201146698103017921965618ac11dad19a604380830e3e3ae424ac329143d070e0438d7901060eb4334828b0626021c09a849511563b1c64b8171038608f4121834f02aa0f9c3b98ed68cd3021c041871f0626296404c83ad11562fa44328db10052002c230c4610ac515ce38f8091063219a409a440384c606d40f140838ae63ae4043840320aa020c46f8a6d134a24dc4db894d1176295246fc0830806021c4e58323001e22864308ece8107100c04385730106169c2d288a11d9e0a0c186871f12462e8c2808d6691431c7c51385011141100e04385730106169475c871f11be34a43b28aa50ebe1d6c5c68a6701fa15a423580070012100c5a54d298172272c0634aa5954a3ae246fc573010e357469488de9abb15cc75c8a8b018d237e2b98087002202e42a288de9a53272c05c4d1b850a3e1406f8cd299cf17dc6e94cd3a0120d32662c3511d291c1638286fd048209ba2b9c63d0ae63b3a63fc26303c5285e1488a1698b306844094be98e3e0c5c4328ea296d722cc56f4a8b8eca35b22b9ceb9010e0ef454589cb12c226444db892110f6003c2b9487b90f62422578c5270a6a231a545c71f062e2d8443285f50bee002c45583b91e0d29b61928ab6946324ac4a9893f119a23ec1a988828faf1f5c0c44a2d864621824f8c99120ce24da4e5c32d156d237e38f8a6d01220c647798072914328c45378a5290f709dc834486585160edc6f0483b85ba2bc23c5c3ff0ac51b8e12081e28dab121421046d193e21d6a1bac37513dd19a653782d48a271a7c71f43a7882e185a043c08712e50d1662c875084af2284571411997d230ca043c9a520ea04643948257074e2a341b781930336144c5108c8f0ee61c5476c808714c21a4407386ab0c2e105c00540878336064c6ae83f50d2e0d1400580870051144e4b0811915821ca412b83a7151a066c18f828506de0acc33489b71d92011c4c885130afa20a442288b31e4519a61b782850cd238dc31983b1075e00a4365c4650ad10e9e08c8eb90d960e9c31e46cd8656153a1d3c1190ee609b41948a4b10ca1c541d346cb8be6357434b88ff0ee609b454e87048d7b162c2b14119823225ca347c1991d810d1620b83451b6d177e5fd89b68233046476743ed92c20fb44c842c3850a18040fe82c31d42) (ReplayFast.packedGroup 6 0x38760dc8c289bf71e943bf807f091d378e2fe81b30d7d279e5b889e697b72f6c50a4cf38b2a33ca4e1c2e9138537862f88e409baf17c448d4dd38bf21b326e6cd911249264e322865113253716492908f12bd35766ae892a9b4b0d4459148338ebe20cc3ad4d598c8a35624c3c98712a63b0c4b24d9f84d61bfa467c8cf11f9365601e800a9a4314fc6da492d82760b9c69049159b420e2471548cf922a24b44674cc7847634c2353cd8f0ac6159422f80d9179a3d0a216c42d198d0dee353837a9b0b3d2419f419584d206540f24d79802202fa504c53f003a1d84111861886870d0c50487609a6b09a40f282250e012fe61908e2690672e5441946038c0634d47e28bf89ad717c446f8b710c2e046c4f34837906e1caa4e4ccb31392002a5efcbdf0c5d35764898b81127d2d3e2f8841919ce3e920a2c145169d35260db8c28920f241c4a54cc3836e18ba602c3ff159d2fa621a862a97bf17ec21a4b858bf61c6a581c28d1d792b260dc8e60951b0a345024a1f86ca287a0d5c07d0a3610940d549358a9619a20d5c07d198e06ac6d646e3805235c437144f19166291442784f109f5241e49a891f0736241a487d08b12e9241e49a894b131e247c46c8907121e25c2527c3c90cf6281e1e4860f0cfd27e61918ffc93b327e440380a6932f338c27141f3a0421d7c67181f290cf0a2450646cd8dbe35221c9c6dd0725165e21a891a8907284c610819d0036107221cc1b9062e37745cc43858ece1cd21a0c7670709055e46f83ff1235045636f867e817b219c47e409f81fe055a03ac43b08c204542fd85fd0bf201d4072812f0d9901d603a809f087604542fe85fb08c202f42d28cb300520edc74040bd97ee3c2203ac09f087601d408a85fb08c2166c2ce8deb086a1b6c0df862e813f10ec03a811508c21c7404f83410ee6288439b8735065632cc2a785a50a0202f21a0c09f00ea2e1421d81150bf217f42fd871908c21c7465980e70b2e009c36d8bf719a610e4241862f14de0d02241c50309fa0114156873a887328747e8409f887601d42308771013e120c6f5409f88761c7423080750b821dc42ce8439132e00a404f823b1591265e21d8cb30229165e1e08c86848f281c6be4075887604542f885fd0bf61c64230871d0b2e091c252800b005216bc073850309fa334c022873b055a040c03a832d11c9091e21d81150bf217f42fd8461048e009c7844597887604542fc85fd0bf611842cd859d086a091e1238a6f13b218ba123c247005218bc00583418486027a123cfb5048e027c0054115887604542cb834108c2167c2d385c88d9b008c0058293190d17263b9871d16921b3439b45c595a600a2241c6db04ca2b2424185c92001165e2308341025e03942cb8f9b08761c7438d82931ab9165e23083410b4e045421d8597004a002421a8a8c8b2f11841a0843b004604bc0728c8713da009438e8d78868310ec585843b0e3a11844b38b9d005231ec04f823d123604540058d1b07fe1dd41a083e50b8a1cd21a0c43b0e3a15a41a0871a822b118421d871d022a2e144b3859700120a44569802901ca04bc5e88f9b0876173c50e8b028b2f10ec38e8461022a259c5c285cf0b2e1b4c6028c0101be35ac5ce8cc30051165e21d81150b9e2e14230859701ca265c0058a4f0876118408a8597004603942d38e83170a1c742e7859f0c5618c40e0856908da2fa22cbc71d12ce2e742cb800b005231ec04f45978e3a259c00380291a361b6c11e87710b821c0a08ac43b161610ec38e81151f462f7c2cb80e50016297c08a8bdf0b2e10ec38e8fa3001635e65db8a4f87fe1ce22cbc43b08c21c747d1871b0e3a002c68d891b0ece0ffc3af8da50ad1045621d8b0b17be118421d871d022a1dec527871b0526346c2d385969a3716bc73c891a949f04545ef846108761c7468d8d790b5e246c5ce8a4f1cf135e668d843b0b9e11840728d6b932e35760058d2788ce1ce24cbc12d025e265a68dc11517be118421d871d176e346c0118bf718f62e7404f8e789a3710ec2e78bdf08c200a42d38e8311c5321e643834e822b10ec2e78bdf08c21c742cd859f12362e747d08c7b1dae027c312800b07f230844db858b1a36153408a4d1b8cd20452661c6df03f619fc04f8fbc847b090411e862c8b8317042e3873498f7090c123862c822b04544a64bdf88c210ec38e8967894a12a431548cf92ce24545ef88ce988725cc484892117be236a5f3c8b3108a188e4b0862312e5219e4aa8be710cd30160fa869d0cf12a361488009000a008c1d886e11519287600c8a1c97d32fa4471c909135a26742f088e297d31c74562861703a21bac39b4b9d923629bc505862c93b309343704461887627642304b0b85223af24ecc9fd0aca32cc38e871b1d8e0a4473c8cb488c310ec4ec8b9d08c22c2a5f3c8fd04ee24525cec43b13fa32cc5ce4bb78c6218ac12586e0973b2e743c58434973b10ec38e8b0b1e6e1c6c2b280e5005238745b6c71d036e18c2585c43b0e3a3cca546c71d18f630140b68fa694ff0c5c5f349d993fa32ca48dc6311ae218aa2e7c2851419165e21d871d0e6e2d242f8854f064a426c60e85970012308438d84170b9d23fe0048f048b2f17c421a85971425237e251849f0c551afe31684a70c61173e20e8ee11c39165e818863089ef22fc2cb44578ee2))) (q (q (ReplayFast.packedGroup 6 0x16f422180b08c4f00f429e871f0e760b6c19480470b5b253448489211b4626da01ecde31396214429e871f0e760c5c3b38e2b001e289c3b487b709a62ddc1e4882f17ba239c1fc8433083e006400d806d1b7600f42d6802304e6077c313871a91cf1434283812d11cd2f760e88e3d083e35ec5ee4e3d8032006c03680050341378e4e588510a7a1c7c39d83170ece38ac0078a270ed21edc269841b08322ddc6f18a651d4e129471e8197031e3d1a71ec4190be232a430c846d0a7e1ad4417806117ae16b40058e57004609ca6f1cee70136063c6f181b3004632a43708c2898cb0d4c6328aec9c57272c38f853d0e760c5c29e84e3150f2a1c5904d1581222c842714c79971a1d82625cf4f003920be41784e4964314f438f8c7914c92a1e29e88e7004a04b45428e4a91cf026c27247b78eca21422bfc07d0a3e34520c2c99d030609dc4db87ff030a0b741b287b6830b06140bf854b133a253483c89b11b5238344734185865a309a0bfc99d02fe060e32889b482ff3a844b0899d108a38f476b8a8713222c840c1817f030a23b42bf84d91e8215b438e843b130515fe4b08c7d098a312c4c183670a8a236c0288b510afe38aa590c845133a25847508e3d1dae2a1c4c887ff158e18ec47689a50e3a3d043888c7d098a260c03a8367126e151446d8b2103860b6c1ad8f4384b226da7a0c4dd09b201442be88db092626da543ced7052e2a1c4a68aad184d38f676b89610a5e236c2938991150e30e44a64a879c7a3a844b083c5150e115c6134a878ffe211446d894100a214bc5434e3d86ca0d4c4db8e3d126d3cbe68e89829e47151c1c24f21962a248278fc165186d308e26a854b18462aea1f7c3ef1302263c2b6895e9e332bc429788cc9e1732ec13d86951e1317bc41f4f058e3a1cda742c5f9087139f648889271cfa24ea270c41d086a138466a4e3991be11aa0aac75d02a9370e4b08c7d09b9099e0f181e104ce06826cec5f114e611bc1da8a0a9a43257471c8b8509b5339e38c8404992332445d34ce385561c6a5c2c4c50986258a130c1b704c2078a555c8b3108a3a4a4efc37f1d0a0072474cb85001521d632c89b4814f029c348c06b09c9029e6e18d21129a3c0446d806b003214442a3853d132204ec34889211e520c3447682b313be0bf400683891abe260c60b89b7126e15c42dd886d10ea1f043ca80af1b3a029a348cf0911d23c0446d84d5157601f4690894d05ce151c4c8813b0a22370c00b801913be0c8c476800d015e1ef44ee8aff126e2a5c673869093bf370c6718fdd0a8e264426a8abb1a4223a478088db00d60ad439b86150ef62aac4ef4ce39fba01ac00c8ce307123c12784c5471322135455d85111b8634844a68f0111b601ac00c898309963bbc4db83890ebe3c1639982b29b8701ac57c4d2180d60c7c6068af99b86351a474c7150e2e199c47449df934a277c6908f01061a2be2690c06b1d1e335e30984e895f326940078a2d945a335a555c71d0be22aac30b861908323f7a555c71d1442253435489b7155618547ee4aab80d600645628f0f083224dc6a38d5b061a243c49049df9532335a474c71d0c79211e2d98973182e277a421c4c513050f1e19684b686cf0d0c25b843a86870c5c194834300ea3ddc4a68323121224844b0832d11b624dc1a988e906ce25ca1a1c32312120f1c4b08317124209dc19688db0652253416d8983098a210c4c88385136e38541b285751106211c3fd83430f55210e4b084c504a61cd21b3c909124209dc4a688db12c21c7c03a893706a6220c3fd89dd15fa01dc53489f086871c7c513831712420cb419482db0e6a1c34383890904ee258446d8051129a094c4c88767136e0d942ba834484a7242413b894d11b625842d9813b15ca15b4670852b136e210c517884914521d942c888050f2a21ac4d8836304a6082c1b342598e3a2be208cc921126e2424276835307363aea055c921129a236c173813b00fa16cc2768119015624dc57f880d0f8620b4057844109f102ae82a89b111b604ec1bc807520421d841a189b906461ccc47684e504b2011c41287c1015526e614282b31ac201ac555434380ea0de43b0905511b6121427489b91d71046682a83991eee0a146b48a5b06f201d406f80e71a4207cc1a187610ac6276c10d8bf70d76046424282b10e66138a777c5b309da260c60b8571166d3b664a685b309da01d44b08c7d1306305c760c56d166d26e60238e2d015626e468a4e2d930601d403185cf161638b26f0c71d0be21afc6f04ebb9212310c46d880b104a2f9275ac16f0e2e1c6435f862d0dbe19b4734c739005133ce4998dc712090e2e1c58e6897af17c45eb410d98fa33cc4b9410b821a042c15f4eab85de1caa750c96108222672740c89d08a123c64618b4b11e12386344868b0f390c0e470830311892a8641f8aa1057939061aa88ae9bf717c47484dc58e2a18626c5cdc51d621364420884513ba22cc7ae8d910e9a403c6c5890a9aaf0ffc21a495b92b619344aa46ad8d5a1c02668c28505652cbe7ac8b2e994f0c840ee44b189623f9c6ab416d82da0702597c953127223d459788c686af05e466841c582ca071203fc79d0f321e1c6fd807f194d07a63bf87870f321f2c0f4835701a60cfa449c5fd112538de0cc861e9c5f3a1c5b14e2b8af61e6210bc2170401) (ReplayFast.packedGroup 6 0xfcc21885f1112205940e8848284b3151c272413f924224dc13f868681671c7451080a30f1602cc12c813f088e26442e78a6d12c2254476485df135a25344ce89b711b63a8449b87530bc222cc45c8877108a1e543068b5112ea05e40238eeb124107ae0f5833a92a31c745c245cf888e09643c589b70e3a288405180b3027e2d12223c447027e096425b80b30f16028c1428075182e13b453685cf1c2a14442ef89b70e9a22cc43b884512a22aec7508c9e92a325444bb88cb12f62d4420885e1008e18340bc82b4888f028c12c813f0e3a12dc28880b30f162884223896512a624e44af894f14da231c09d85bb10d629143f389550b9e24924b2c78b13221c7451080a3016612dc12c813f088e26dc288894d12e629b446d8ea1027616ec436886b108a291426c87e7098a258e49b88bb80ea260a415c3910da6382c33b444784b226dc27680a304b204fc38e80b30f1628844c889611d4231f45a28b8900ea21044228e15130620ac459855b0e9a111c3408b190bbd04fe3c58991117636a4007813f032a12dc29e871d04b21e2c5108963182e26dc2ab89730b16253449088db1b162a524b1c8bb096e14f46d4871d0a2209640598a2112e626dc4a6892111b604ec59b85bb0e1221b443587c1101629144968aff0ea2011c49b835119a122ee09f8da9001e12dc29e871d0e6e144412c80b30f16028c5108283087206e472885f90bf6078c68f86f30c5e22c42b28c17136e26444a688db1306177c09d8c90912b132c777413f896e14f46d4871d04b21e2c0518a21027e17ec5068275050a0a0c343cf771322253449089b712e6236c49b88bb13b104fe44a813f001516a66028cb111be2fa2059c0a30b520c3414180b30d0e22546598a0c8fdf25944b8857112c51a1e2d4830d016636a4007871d04b20a0c3c58a211cce10e47288403025632cc1df8f070a03302c4db40b38b520c3412c82830e3a2a043c580a314420fbc28080b308723944343803f196502ce1f7807505060c3438e8a81134602cc16a8a530fde06fc09383be8fdf1c741f7807505060c3416a8a53037e2e2c2b245018f1616a4186825907de01d4141871d1502028c51087ef0d0e2e5c5b385010b4e31d416a4b978f1616a438e830d050609641f78075144241fa5b3c283061a2fdc5c58cb914a606f481d8007172d1a1e72885650ad2140425090168b531e2c051871d14422b4c1918a2704b216a44e5853d07de01d47ba8c5d16ce1a1c5c2c39108622e125b3c8b90f2a2d9c4c84c5d95a60c8c7a145a995a60c8c12c89b70f162644569871d144e16a42a590708b5324843c58ad3064609644c885a918ba37cc03a83ee9be727e44db85711b1738b44c18e3509d131763c58ad313221c741918259144225344db897311b62a5648789368b531c74510894d17fa1c74510878b15a60c8c12c8991136e25cc46d857d05ce25840078df30b523ddc84689368b5316a41428a0d0bf62a540054bf580c63e625f8c96117bb15b44c145cf8bf2173a5cdcea109b12e1638e85f917ea38aa5b3c57d20ca231a4aac95516ce25625a2cea1129a24dc7598a750fcd2b4e0518c269233178448c4ac5869a0d1c0938c5c95730e641a38f768f17028c38e877109232c14613446197362e144a742a799f61374208899a827f0a1c75e40a38e3a17c405180090326315c1538e8d0dd61cd409f8547142504fe38e82a71d1a028c491830d0be200240c98c570dd611843548a150d020c9416d861b1442029c09f446190a2284a153c4610ee20a9a230c5f10146064c14386670e3a2b4c0048a211426214472e84350db239b2153c0a30326315c354868112460c9418682db0be2285438e8a210dd60a9c448806b16ed0a9e05385f10c3604fe7588407136e25344c8892112c225cc63e88db1db23ddc2be8d8a814717c438e8e57054e1dc456280a315020c34141843908c20fcc614843107f210bc0df854f0022185c014813f0d71118615387711cae1bac5f840a39cae12442188e5709220fe4515871d054e17c430b86eb185207040d186810eca0fd47648423158a1dc43028a21052e188405184b7064a2fdc5a284611cf912462f8871d1d1a2f7455c40a3854e1dc438e8e57158a153c3998eb70eca001c2f88a211456185c55c80110d021ae435586eb00ca124461481c100462fdc05180bf02661e2c1f78c17132216ec4358a45136e13be4b084ef126d2e6e5c28b9a958b17c43628c49014e0072153c5f11cae1c74582908715721cdc1fc8ac5054e28324a5c94b0aea24e25a2c9b7130624844b0897318fa236c2ba8b45172539f672c892112e631f446d8f772009305673e8970957f2afc60a4ab98be22ae47464ef7804e09ba6ebc71d1d1a1b646eb4e578be238ae433800a8ea70d543a94de38ee2420a6efc28901aa3bda6ddc5a30a82142a632cddb01612fc62f886170db61b6454c86c50e3a0fe420b80290c62004400e81c115020c3414180ff18ca2fc442c8099025e294a632c08d18c904fe046813f18cb019405f4bf197e2153a5eecb050dd62a62542cb21150a009404d49d184ee3192473cdc713a233d23dbccc91bbe0d22221c53d08861392313c12d0a0d110e29e84430b16392c532803909c601b41fc8019083d110e313880310e21f0c29e871f0e760b6c1948047129a264446d85350276)) (q (ReplayFast.packedGroup 6 0x94231867708f607540e7896d07221c8c6b08e0912e624244c18e151a6e09dc1b2852115ce28cc2edc57512c111ee4b68d2488c709a4127894d122a248449b8bf31eee09fc1aa8c11100e208c0d18815107228121f5c263049e2454490894d05d226dc2fc8029154e25cc1f589371822209453185210e550fae131802917c238544c18915078200644db894d0da617e4607882b0cee1c5c70584a108c6349400581d5039e036c6b08c570f6e24242ea8e190a2225842ba8ae6823b245449086d30bf226d4500824f04da09a4131894d05d211ec00e83eb00520f0455384bb12e61bf43408699136e1e2c49b85db113a229c5228795023a17642ce84a51c2a34944e981d5039e3584484411d929a04cc0a68e65023a0f445958a588bb70eec2ed814d11b50fae50082690da611ec00e8915124226d4136894d05d2093c2fc83eb1a4a18b438b896d028619dc34086990df226dc3c589370bb21d8c1a88bd08bb71cac28885da8ec7176c7c985111c2a22ba23dc69b097a1bf21f5c915140209b413182690da617e40ea81cf03ae0fac34c86790cee1bf43b1875d08f627ba1f5c9b5049e24844a682e90346296c36989b7100e24dc4de889d11361ff44ee8a9b07d62f3437c814314ba11a44b988010bb129760a183771a862f442ec4469924224242d68dad008e01dc03e80bf11b50fae52289b7020e009436985f90cee1bf423d801d12da03b41c887231ac2315c7048973121226744c18e1508d2132c13b8adf197a32ec1f5857700fd296e36985f914b619dc37e847b12da0e44290872312e5296e2888bcd0df2050c2ed48079822201c55f4a018da628044da4a058da617e4692896d0cfd280637f8697131719444ce497d86e20ec41f2496d9c12382a48ac725037223520e2c54b1ada003c0e281e292071c7419587368f2f31f44b987970c4523562fc8c888e8325f44b6890311aa262c4d7851f0b1a04ec2b8874116510e4e1e485630e7216bc68684850725227e7a28ea90ad11cbe1858134838305940e0466f8eba19fa308c7231c3a1a1c0dc846f141604ac16a85c3886231da2ddc5630e72170c68d43d5864e29721ddc5250e55067e2a0838482d73ddc62140eb86f20a141ea80eb000a001c0b5819f00c60acc69687330036107c273419f962a03ac0b583bb000a03a40cf805f1631086e2a78a2682d705ac3108379050a1a3c31e419f850a0de41a6821b14c105ae142819f0e3e1c6c0b585f1134905ae0cf871f050a03ac38d8005162a0de40b583bb01d20d3410d8a610bf2269210dc21b1b690eee0758005050a0de4696801b122905ae0b580eb0e3e05d41ea87690ece0a141bc8063113e14f401e83bb134630cc1e0834d004e00fc6c0419f833e25ca275c30d056506a61868920833f0f543b38175182e03ac58a828506f22a544c8898311b6132c09d851f033e25842b68b370b762484436830d108a28020cfc06305661ccc272417581d6001c002807513fa35f47f681a908d905ae0758005050a0de452d803b1d9a34b2075c3d50eca1da43b38b15050a0de46da84eb0c222a5407582b300de03a45ca834d19a62cac3378ec700ea0f045e8812b02d61cb438d416b82d625cc60b84611d622644490896113063b0446d416b8e3e142a075c3d50c2213ac03a8db50eca1da4142837906460c3439780eb1f0a006400b81750e3503ae1428379044a30cc0cf8d69069a2b14075800902d6049c00c8b95078219fc01384688c2318446da86b50d3e0de414284eb07aa2c540748a61170e1cbc502461186f20a146da83d50566340439786110e3513ae6da83d506f22c9429f86b300d626e468087330c2a13aa592cb251b6a2d445c283d51b6a1d945c486bb090a138a5c4c69113b52e161ea87650ed2085458a828506f21ccc15889b9001e059c61986a50402090c0f14b5187aa2c946da87650ece0a141bc8d69069a049c5a882b3137234fc352847f090a158c26984e317ee16bc3968fb5094a2b2c0058acf1d712d46142834d0e662d1627184e5090a18ca592cdb507aa1d94142837900361ad44dc872f0e3632cc75f4b1586f21d7c3b2828506f20c941588d4f00ea0acc032805b01d6059c58a871f00161c6c2fa8ed681d70a141bc80ea962b1d9c4c8832506f2353c03a898312c21d944d8828512e62c546504b1993b636d258ac68f133a2b6e25c840a952b1da44a640eb81d635a2529c68d174d28be09d85350b7d223e3a2888e93b317c43184607898a1d0430349778ada1314517497586f6393a4b2c71d0721133626685ed107d255619180b2838b07140f2495185d231b2442c2831c4d022e047808b0b8a002a43bc7230a0604b448d462792ce246c0968ea682430a0c1438adb1cf2189a04fc32505062c9409a8121013d10e61418e631ce210e23c5ce2118211d4e38e85f107e61a5670d863082eb1c646af8f0f0c660d34669866f02e91a1e237843103721c8c2f886bf1c3a3814005828d10a6380c56646618e2e1c5418d8e268b9f24844b9896111b6253449b85191629157e3908a8088eb136c4b044098e420c5c39d40f59f1a138a02acb5b1db900565228a290e82131467e874d09b2084c07a84750f321e2400a87b5110a28a426284d908ea1d0441e841108121a542e78055006200bc41f86610abd173e51484d908ea1324785877e888f) (ReplayFast.packedGroup 6 0x1c5c3928723204a1984158804701d208940c684210ad2159423f8bab17ee12845fe801d08ce00a46ef800a88433c94210898d11ae24744b78d2112fe27cc2bf4421982e0bba054c76d07060c6c21580a91596108438c82830512351c73c8bb7004a259c5aa44218eda07fc5eb8ed0815317e438d89db0152017c2fc869f0d4a018c143800b1cf218ac336842108090ae60978b74815317e436689db07060c6c15c82b31f960a14144800b1cf2118c3188141039e02a2215c76f03fe0e0c031831b085617e44ed86cd08b20acc7e58de5050a0a2400584630282041406c845c88b3018c0ff842b0ede0c6c22c82830556405422e44638bf200a40ab8cda88b327d4215c42b0ede1db40ff838300c60c6c22c846308d317c4713446394561c6414184631dc22eda231c71911be259c2b1845d982e26d4177c8db124225cc4b082ef00fa2b7222ccb951c9a1aea215c6b30eda3b440ffc71d024f1da451e40d584da0772031c06301aa07fc2428a2b0636049c03482af001e10342f28ed0881b0c6c38e89e314790bd60778e6680c7035418d82b30562018c0c6800b01aa17ec50682f486eb305c4d88991136e1404209897285eb03540ff848506362ebc23f85fb09c60acc03182b1031a101473c800f04c210bc014851108461c6c3928739136a236c4c1892112e601f426582ef162507fe18d8c0d06fe312a06ac31b050e0a2400580d503fe0bd420c84850856277c03482ab06e90bd60ff80d5063628ac35b826d09d201a41558c5a832b003c0ca41ff81aa1c5c144828700160c6c5618d11081a28ac5ca82f50d76277c112806903fd0bd623f82f483ff07fc35d440d863610642428b950d76277c112806906e90bd614482870e32002c53d84050ede39e47e441d78e9a26da06ac0d505560a1c035806900c60c6c005837503ae0bd21f5c66d0c550dd624282f5803a07fe0078aa883af1c5c2fc86cd08fe350c2028629001e078206ac5f9024e1c5c36680d51c520472093ce291e25047618d8e231e4e3c4c36086d31a85035618d85f90d3e276c60c86a5156a0ae48128fcb13720a240058d3109d20fe450386310dba073c6b881410153041409383de812b15a44c1404f99ba260a018c11d0da6025437e8031009d025636985f9012a1a6433c867703ae235431581b307fe002c054801b1f461d72054c0950d3217e436986790cee075c46a862b0366369c46f802901aa00c400e826901521c0206ac3ff0016006400b80d51c161d741ba856505262f420ebc5f9012a1a6436986770eda25340188991122a26d43918973092e1c0412781d700320bd44848ab1114e1e5471f81fe85eb00646d041ff929a24dc7bb82f483af025434c86d3006217e433b84970e0209a44da801d17a6262a04ac0310ef2025408ec69701f7060c4ce40e19d423aca04ac03104da1b4c380804f8bf2125c33b40318da626d408e8031009e1a6c25e8700809f26d408e8095122a24843bb894d0ed626dc17488d5034600c42fc8da70366075c34081ff126e1a745e686f50da618ac0708029078231cc7b1842f12e6002c29080db0526013c07d40e192da03820ffcabf190a3642070c3c3028606cc2fc867f03fe035c07d85110baa20040708972878703642b441d78da61c042e384bb00521a9c2fc882a812b245449089b5023a1ddc4a682e90ed626dc36985f90e4625cc04a85c70b9a1bd425d86790cee1484395889d1452075c3538d8f1c8615947af802903e200720ebc9831a6e0fd427189611d4215d474940958e4625cc4da811d0ed600c448a89210eee253417489b70da61c043408bcd0d3a0384395889d148a364449b809501ae050c1e180fb8e56227452289b71306385445789d30e9a0d444848575020a01ac4b04095823a1dac4db89b500621b4c38086810eee253448a892105d21c8c4b98bcd01c21cac44e8a451b2224dc2fc8095005206dc69281fb1aae0452070c5110a2e14944b08f7111b502563918973129a245401383c10a422f3434b86810e4625cc38b891512420ba44db86d30bf21cac44e889b148a2a6c6c88f63126e260c70a8a7d099622bc4e9874d0ce20d4448485751dbe0d244b085eb01f638642c5842f0955013e4db814d020203e47b188db069238542928e41126d00c648a89210eee2534174876b136e17e437d86f704d2098c04a85cb0ba200c400e8143029a040407c80290782236c5538be112e6260c265852500fa0eec589889b084627741c88daf0e2e0d2449b403184c609a448a8921129a0ba436985f9003230044c181d70e462f4c33b8973133a11f422c84cb01c2138c014872b12c2051c44e85751636236c5148a450d26181c02780311d260a0420641d784c61b4c2fc862b0cee117446f8029086a047c285409584c609a436985f907d6007404a8bcb0051025613486d30bf20fac00e8025012a349431687230cee117421a40e18a22145c6664095804a09a436985f907d630044c1801d04c6093c48a8921129a0ba44db81a3036607540e781d7100e19dc49b845d0016038414984690c56025428885d5100210d204ac00b004a1cac44e8a29086a200404a850b008a14ec023846288d3068c490894d05d226dc39189730a421cac44e889b14521ff44ee8469056a011c031846399f625821f5c269122a24844a682e9136e1b4c2fc801907d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66467446fb886237ea37bc0090bee428237ac5f103322a6429f87591fc109be10e826e8de7017c00546e395aa1c1236ac5f118421d4c241842f1dc11b060d186288d6f0c94312c54d096d160e3b48a4a8a3b1c5438b86668a271dd451e44ab801e2182167c5f30a262d72133c51319fd08e665184aa82e708e4669817313d503ee21a8e5d14e103562b289828073035463b8039012e0c5c07d409783722e64728812b1bba283c65985fd0c5e025c0448e5d001e34d40d081e08073035463b81b9122a0c247318e6701660e646ee89b51966025c044803912e6236c159835104ce003c51a42678a4a253428e83011322054c4db8ec90bbe22ba06ac1b90bf6035418482831bba399a06ac99d030606e439285fb0c5a283c4ce800901aa099c1dc8937121224545458d6d062e1cec4db85df0de6340c56b88b3001e152c0bf426792121c940dc85fb0c5a283c0a288db0306083453f8a8b1ada1dc405c4145862a0b3a06ac1b904da0c3c13383b501aa003c71881448b0300242fe8c36854b151c3b88ae0841b1ad40528a8b1ada0c5c4db87730ee2003c4a6899106ca04ec106899d167e245456b89ad049e2bdc11bcd0507a108366b6877113221dcc4a6813b151626dc1b284d50e420c5c39d8abb014a003c20186b5041a326c0f281e1134a093c37b826903620f4430f8619104a106c20c85f3109e00740058d1d1306037474b420d932226dc1b2818f046e160c2c0820c846f05e439089cd126e0a2c54b89ad046e22cc3ff82a4841b264409d89b706ca302c15288030ffa1ffc438882311660ea45f283d10462189449b8c611b7e1e9410687988c4b1c84145862513fa2a5c7418f06854b05e450c82a5126e011c66b8ec68d6b0bec17082f3136a24844a687731ad91a964db8991130614045d38b2719dd0da649b836911da2b8414b80030ee22bea1b4c5f306d21a7630b8619083610640cb818f19bd0da62048921126e09e4302865f0d020da461589b706b636fc45987ff09ca011c033829f05c2236a349c29703ee2674349829703ee26742f9865f09aa24d418b832911b624844a68a17152e0a4c0058419171e185c2a38abb06d230ac4c889b70cf6119c66e46938be6285c54b8c2105261064005467b9306147c44a46618dfa1bfc25d8d37198e19ea314c6bf0c6230dc7708b4c830b06140bf4607876e33e22f2c71f0866259c72545d192c2152c6dc832b043726c425b899e815715b44c184d51212236c29580ab0e3a1b9c1918a270872003c10d8565196a10c46fd8ed6843716942d384fd0dc6330c01440ab8e3a16cc055821b16ae03ac4d18b6712ad173e0128027077d02ae63e897301d616cc05545cd921229b4373800f1dae242438e86e70be2196c4768a990646066435a81e5047a09ca055c5cf0156305a2e5c43b17ba211a2d0c9d71ca114563998342854f21b44358845148a0a9c6ec8cfc84af179c13b874504ad137e4c8894d136212ae25c8a2e892f151c72f84e5171e37a223dc9a5129a24844768b83126d0ab602382ad18aa136a22ec1fd201510863bb9026880b398401186e287d717f40dd8c070c590f4e2fd843106eb3ce42d08ea710ee3ce2158c9c112de148c46b411d8562235c288811d18d10ac6288811d1381066e30c86170336295a08ec7230be22f5c5a0811c8243259c48d411d8242108205dcfef11ae14bc4ae406f8bf2009c36e8d8c80b71c7405d8e9901c2016c2fc847f1c160faa02dc05b01763a64070831b0e3a1cec2888a3d0eea17e4054806300de121408e828900161014218854e823b1a8400d8e990d0234b402389611c2a0fbc4c184c506ea136a037c05b01763a64070871d147a1dd46e980a900c60c6c08e806f056232fc11286c080df011c70a83ef0e3a1cec2888681051201bc00b86c11456101c2a784ed1576137c1bac8451166075a070c71d1ba617e4031807510ce1c6c0058d2708c502ee02d85f90152018c340838106fe0dbc615847f08ba1c7451e83d31cce0dbc1a8831b0e7614443ba83ef01c213b44ce8abb1306104426284d9108a22cc05d864d135d038660b89b708c202ec032c8b3109e17ac4b9405b8152018c34080651856016c1a8837f06de11fc1ba89cb187211ec4ad897301c226bc4cd898115b6263a070c0bb11662114070447b8bf211765ac8a0c86eb02a40328c2b1da10aae155895d1e7614847bc894e855714b428a85271fd625ba05dc8a90e9d016e18d837500b602ec00582871c9102ee1ba80bb055627d438e81fe817711741ba831b092e11ec31481e10176289c0ff447b8636125c2fc862d08ba0ffc00481b71b7a0a145ff445d86ea016c03180a900ca30ac36a85f90636117423d862b092f1c5c158447b844a0634360800b08fe101222ec37500b6018c054806518561b542fc831b0cda117438b84051c660ac222ec5f9063611741588ce71e3511762fc8ce286eb0c6c054806513be11fc61580630daa1a0418d837505120aca1bac31b1f960acc005828516b2339c2118e7906ea30e40ffc9b10cae26d2032c019002e0e040328e9b0d8102a605481ff07060c6c136900c83ff07fc1c1845d1d363b4222ec0a903fe019429f8ed088b318ac7ab8bb6857339e469582b914dd10ae31686bf0dc102a60548a7a88431c8c1438e790a1902a63b7876d03fe0e0c031831b0152) (ReplayFast.packedGroup 6 0x106015843b0e3a01042b487390ac603f44b3875f03db1d9c2d741878012061a0e4c23d03bd05d6042817102ea2e5457a876082eb05c4015843b0e3a01d45ac88e9005610ec0b8807516b23af20b8c085005610ec38e80e708b6002c0b8876100ea37445c68d471d7905c6042802b08761c7423f80e781ce30146588e3882af10c456740e789461b847ed80231966055a015c08501ce114c3b3802b09c6134c274854b0e5a3d140b8876102ea14fc035806103922fdc7da85a91d7105d6073802b09d23d140b8876108fe138c2a5808503da11240f9817483db021401584e30a96003c073845302e21d842748f4508fe1aec1128733044207943968fed1ab62b2c1238c4c82e300ac271854b001e039c2748f4508a61cb43998769010a1d640b7861f041e3fb46d082a908b61c6c00581711d7a07b2107cf45089205d45c681f399b226120b7c10304460abc1c6402b81ce114c3b480851f1a3a5c2728b770a961ccc396800f0056106c0f9816f071203f41c68223043e0794626416f9d2e07cc20c800f0ec2183c29f86150e360374005816f03db0784626402b81ce114c7c684e50e5a3a5c04283c90e72158c30180e71f1a13941e4856308a61d9c5bb87390b5e129425487690b9e121c2c58e970a96347c39687330192086c26a8967159e1c643078cb105a61d840158351135a3ddc28889371576021c46d892103da0b9c03e820f102d086e0738a9508a507ce20c841b0be230dc504871b02de3d7a073c08501ce26c20bac06d1a7a3f12073c17501ce138c2728e97089232ac042821a81cf07cc3b380850a7a152c3968641134a2c2c073429386823b24769808500ea0ffc2a582931d710ffe1a08ec91da603ac03a808509c6139474b80df08920ffc472821b865a086a1ffc41b0a7e38fa149c3411da601d476480eb20360d0476980751d922c2c38e81f30ece021429e80e781ce002c2fd871b048e0fe477688ff0e720482123c00b0bf613a422c83ff113d039e073829313fa33645fb85af1bfe321a0f9c075132e1d7c2a589ef048e07ca1dec32d1e090e1e2de8b3110950d064d6874513050b5e3b3837c859f26c44db899d0a4e2d9215fcbed184d099e46d894d079e29d45714257932225844c188db124209dc4bb423384662692129c1d10e3e32a412982570a7a2a5c0b48d9509c9095e2f9869f0c2e32a467f8efb01d62f0a129c5f30d3e32a430b841707f60b3a119c92112c2260c46d8839135a24242b6825683a301040d7c9a5010a40e20d2c91311f609dc0678a31147635720c3c5f71d11033e45f907d11e5010601e871f0be201047d180cf1d16002a067c041007a1c7c2f889cb010a10c45678f3716da033c2f882670d3e0e9a067cfb50dc200945aa40418be21c7c2c189cb007a021406783f316da11bc40f8cff1f6a143c0c380410015061e5aa8025176d033e38f819f1322021401e871f033e272c2f88431142605e40cc8187086618b4007840505b60c5c49b80cf127223d44928353165e29ac5b44187807a17c42188a1303323a2c00589cb0e3e067c0dc81d11e0a344439d84fd0e3e1c6c0218565129a248445f88391306094c4c8416b85060a2473c869482bf11342254131918614d449540bd92e6132c4c14087926e236c790894c810b02141de8c26810b3eb434c87651a9602147698e471ada2de41de86b10ebe2dbc05e871d132a1c7c04384610fe620b4098887d0ede144460b8e17130e2f7441541319f5a1a643b28d4b010a3b4c7238d6d16f20ef4358875f16de02f438e89950e3e021c2308713101e299c1c3816a817b1c7427284e90e62152c0078d3900123162042c7651ada3eb43af8b6f1c8e352c35783bd112a02f40428fad14ce1d943af83871a9635b434c8e4701fa1abc0418838820320c46594083810615a42b284a108d617ec5b940bd810a1d9439a8d4b0a82151c23083410b3e10ec2ce85c1141e2abc01440859f5a299c3b2875f070e352c6b68f770d323b4c39a873705b6124c7238b7906a20ef404285410a8e02f43fd89dd0f56040448c88ce817b3b4c7bb8b79017a22a2080cb7913ba1eac42188ce810b3eb453387650ebe0e1c6a58d6d1eee0b5c34c8ed30e6a144439b82db0926391c5bc81c7020203f41a880ed0d020ef4478854f09da057c04285dd132a2a9c6d38029017a1fec4ee82bf057a01dc0d1813109fa18c205ec877017a17844a288d311062562042cb790e26201405e84110c4202120afcb79121a069448540859eee2de43d687130fe61e8c40b8805101e1e4c43c89211462224415f82bd067a0cec01a811102be08cc0d787df0fc21f243ec87bb0b6e02144b0860d19c2081c0c3441196f210ec3898805146225843f98793082213642b6863b12f11836208860c91e33eb43b2875f1a9635b47238b6f0d5e0ef444a48a98e26203c621489589d234e46bd8b729123242c478892490ef31ac47e4847a09a24da049c0930015210e2f0896a9073210c4b0482b926e26744b089a512421d2413f9058900f277462143b384ca0eca3dbc5f91ae91a5634a862a847304ec17382388f33163459b478b86423f823b7c76702111db638e8b05001e153c3ba87638be20c8c0cc8a9903ca08843b1476b8e3e2e8c39b85410ef5038618f85f114da003c37b8199153228ac13080e111223bec7da85628ec7)) (q (ReplayFast.packedGroup 6 0x1142002c6a3185617cc0388005000e03742b28f63092e166c2cf843b0e3a165a038c6a30be601c40058d8f08ce37ac24b843b0e3a31ec08a407198560a3c0388341087601ac12c4341850e17cc506428f8d461a842f9863304b210ec38e8eb50e3501c63518c2b0ad215947b18e090cda166c014828f08763dbc0388258851f00240dd8de080e305cc0388547051b0da448441738d4630ac06f828d02e601d41478f6f04b2125c0308d3d08b905ce552858b051a30ac06f86970be605cc2cd859f0b3a00a40fd856908ce19b44f68a7d0c0e3a9453789b1136a25cc77483410016011403b80a115ba0d862da8960868326ac0c7865911d90aa64b8807701422b742da895e82e726d414782a90d3e1a5c1468aa518561a040b9834113623a7c4598a630c7e196439589a511da3ba46918f6a82e7037c1a88361025e1b2c0148a5f02e50d861a88bd906950d061f6875685733e6c5dc8a10851f2a9461580df051d0aa634f89b6851f15a466c84670ce227b41a78ea5152e04bc27284ff0b5d0a3661580df0d460a3c338856b0d4630ac06f86a11abe0a146698bd1051a00a2147c5f306c23fc2146c5f31a161a8477e42738a2e130c551845084e31c4429484da813f08fc138407381220c640088ef3013e01ca12ecc1d00f31c745a4909b0be2152c54f86d500f218a2123c5451ae508de53c829c844b00242188752843f370456f421b8e3a0c642a28c6f138e10cc10d812f043e1c642b9421b9156086a10fc545138e10cc637812f0ae6282c146828f0571086e73c850310a506860978b9c807b00f40d041a5934a10ec780800f20ea28b44d240e783aa039c2a387710e7a039c1968323034907ce1948e0d0ee609b40e280270739078638f853d144d07560208eb8834314f438f88510e760406194877a80db00ac4db4041808201b2071cad707ae399a036c71d00da125476b406d81ce061c071800f0a8e14f438e802b052604042c0816b019e26dc0ea873300da06840ef824f129a236c4848991041e0d9409d823683b3283c31741a183b203d625981a1003625a2036c581001e07840ef8ba91c62068400b80f5186e18c400383f900da13a20f0c1e104e6009c1208bdf0479078610a825d043e10ac07ac719157203d20eac71d1e0a07543bd416b862e05aa080c0e301ce061c0d181b90202033e06788c111de0bcc48641d583c607842c0826903410406490802b052624244db820f184636aa07ac94d121226dc4c883651d75038e07381870e3a00ac09084b70e6a0ca407a810101c61dec0d2c25920324112071c6db0db2038a080c0f501ce1c7439a84b7062e0ca416d8121030e00ac14981a5136e1dec36c8a0f0202075410d863083ab068c0ea858b03e6083e4a689090bbe274a0f9c8db12e624844c8851f09e107560d981d51aa215ac77684e283ab03940f941a581ea039c090818704b241142248f4d0ad1038e071802881eb039c08080f5004e06dc5ef8e06820312dc18b8121030e110c2cd8c2c81eb039c38e8735096e0c5c194802b0242061c14981a5136e1dec0ea8cb309c60f246be8f9081c732cc2fe871901c635440978101190e03d20eac2db0c5a18ac0d981d5041e009410dcee109c5083e0148967085e002c5c889fd0d0234e45bc84e7008e239c48441a584b2411422483c91bd6159a0c3c54b078d039e0738043065a10ec03a81a50436083c0c38a73077e1c645cc421b804e06dc703862f0bf6272c21a420f8876010c1078ed712aa00ac4e588e2841f0cb431241f3804a35446598b7313910696073804308761c7403a802b1dae115c4aa86db141e061c4718545011e206a0c3c1b9028a2e2c6fe40e79dae10ec05cc71d0929010e21d871d1dae125403a843b0086039c76b871d0056378c05c4175862e2c0c007816b993605ac56b40e7808610ec38e80750056003c07383170372326c56b858102d708740d040e792c2242449b88db136e3a844b99089124102262a083668107274c1b284f71659010e21d804192aa3b5a01fc719050e05aa015c02b087600fc02087670a9a2d22020c041007e00ac21d871d00ea020c38d82830085020e18c871d0e3232cc04482d305aa37fc1248d11077d010e020802b08762c0c01f83190e3a01d46278d110e6e1cec021856312ce16ea021c71d010a083c0734041810a3b5c01f802b087601041de87690e3a0cb403a86f50be2061c38d8295008615a4107808280830214657403f810a00ac21d803f034a04840ba80410ece0a5c2a785cd136106960f98c2682431c74513403f80821d9c0ba8121005610ec38e8075034a15a439c8043007e086c1128c751612031a112c54f018e088e18b84b6843700ac03a89f0834b05d40208767005601d4090800708761c741078fdb08d6128424f8565007e143c063862f034606e47bb88f7034a04644a6420f88fe31e20f9c0410ece05d4090802b08761c7403a85f1189e219c38d80430ad21594041846d131101060ba8121000e00ac21d871d0eb607cc2f8905b15a214fc39b8c4f1c72010419741f3810a00ac21d871d02ea01d4248883282eb00ac21d8ac10ed20afa0b8c64f11d90486015843b196605c438e807502422d6438d4121805610ec0b8817502420024659871d03db1c6c0b48a12824332cc38e800b0ad21ce42b180fd0242259c3af843103d9) (ReplayFast.packedGroup 6 0x17f4773428f9b7e206478a41eb84fe1e1c3c187a91d3a07aa146c54909ca2e3c02e428998ca136a0f4c74703d101ce10d807281070a5c04142458a3e0e1a11cc00908c5087e16e89d080b7255402d41f98a3e24b20bbc95515a505361458606827b0a0c39740db983600aa005c0db001500ee01d800a8263364c67e41158ada365a04fc0070d3e1a5c34085f3008a027c0328115026226dc70a813d18722264484814d02f2186c20389831df225844a685751556274a0a6ce15027f260c4908961129a15d413b82dd043d04f670a813d1ada1dd44b088db12e604fc2ba874d17ce242209fc8f9127a0d944e982f3024a22ca09ec96108c226944c189730aea242449088db0c4610a44208a9b172504c61f78e15182e26c44db89610e9a22dc4388b1f1321045634f89b70d3e001c0328115013e011434083ef139638543a688b3108a2584484898311b633844c84115813e019434f8697148615041a1876a80cb027c34b8065139614f42718409164200f466a8a850136168c7254065813e1354615869f0d2e01942a58067065a16d439e85d10ef5019602286a3185601942a3849709ca2d14081845d0519019604f80070d3e1a5c3408065081214444db89b1182e26444c18571174e22dc4388b1c80cb264434f8007136e305c03285110d02260c5d388b3109e25cc05e85ea80cb027c007804509c61854032832912121cf440981e507ba0f5c5d2836880cb264434b869f000e011403284e308321a0408a89ed152e1dec1224115920e3dec08a89110fde232449d8927073608e208ac13d026204547564131928604c449e4115921e045209ec8d1119604c621485710b1a104a08ac9290262230c2b884cb0f3103fe349828c81f313544d885470d4a2aea050c0510a5e33ea04fc697189901be5788f1912a501963a08946808b17cc02282850cce18f2030c5d50e661762022cc2b014e011434f869700ca0a0c037809f0ef62c140308736813f3e24191903f095501be34f89b70d42011434f80070d2e1a0418f8e150e6e1cec3ba83ef0e9a22cc4228511136220e44d2896109b6011c793864280cb011434f80071c2a1a8434b86810be6199c030873b0e6e1444032837f0eea0acc1f78047136e1d344598845107211d2032c6671f0e3e22030c31f061a3e22022c717000e1a8c61586a10d3e1a5c34080451ab618547ee871701fe1474390871f1c2a1184030837f1caa01bc3ba8c1707de3ac44db80650e9901be1f4809f07c501863908f88808b1474390869f0d2e412a003cc2b02e6001c02280a100de00b47ee806b00c2185427287170e620ad2037c0a1008a05cc35185f30e3a2d040a6806f063e28f425b89230016119c2dd406f82e60114050871d00de1a7c34b80070ef62c1412e9087027d01862f9805f00c1028605089b481bb195c4d8406f8be601bc2338d8f08623a8c7db811480df17cc39180618e3616ac6a240458d3e011403789b6808b17cc02280f90d4605cc02f8155000e30ac38e871b029a3ad414a80dd00c215942728b77027a16ba037c5f3008a03e40b9805f02aa30ac340806f1ee2144449b89b51dd233b4484406f82e6001c06380f9008a001c0b985f300de3ad40c781b317ae05dc33885531f2101be351817301f2017c0228007185617cc037800b01ba01842b284e50aa622c43918d53123505563928c4f15de002a07cc0450d3e001c0b98ec50d02028407c8155136624cc4c6890512ba235c1ad827915ca15f4028890119ea25244b782f705c223ac48e8d9d0d0d0556340869f02e603e40aa81f8845f15f457141f9936e24dc4b088db11da242417b80511b8d055634f8173000e1a5c02280f90be61a8c38e814d1856374c01480d902023d942a74101896e04045a440f981f2001c0b980c6829b119436e866f0d7d03e605080450d3e242407c89b6827b30ac06c83c30aca19b445883f280df119403740f98d3e071c0528697000e05cc7628557185603b434085f31ff622cc45b88450ffe21c44d889b5126e2644839896106ce272c1de851112e63acc3bd84c9080e0f1425c8b470c3604f42df85950b2605e43e787d10c1628643e38811060a034c1d28e7e8143195c34b89b0808b1a5c75c4007800a001c34b8d591369001e2f98007008a119433680a1005206ec07c87230c5903e601481bb001210d431740a1808a1a8c7044045800e17cc0228f631cd101160fc8114800f1a8c0b98c2b0be6001c7b78f6300be002c06e80610ad215942728cd51c1219b4458802908e6165c5fe87170089017e2338419203d001e00286a302e630ac2f9805f0016363c2338deb0b16166c2b481550dbe0aac06480fd01f218bc00380718e4a18b2003c1730d4617cc23381151c1e1a7c34b86a1084601c44da823b0d0231ec38b89bb0e560bbc72a8c15000e08bc4af407182e61a8c2f98467022a383c34f848d136a2de411d81e713763d2c395405f8d463d8c61580dd000a15a4336869f02e61a8434085f301ba15942cf80290b36162c03887170e4a0a2402f80450142053472a8bf9020a0d444da89c50b3e166c2c582a917e63a7c4574289851218bc0db8c21136a25844b988dd080e130c28b845115ba227403b8a290cba0112144c42312e625844da8ee9000d01c60148c4f0e36246c6a48289084626d44b0897311ba001e26185170f72))) (q (q (ReplayFast.packedGroup 6 0xdf44d888b90f2a0e944a6888d126e01d44c185750526103403089730be237dc4ce4259881a06ec14989b100c226b436486c706320df41d2894d0102242415d827f04b10aee0dd82930d8626c42068061135a1b24363831906fa0e944a6808112121c742a38a2711da0aec1928825111a096649b8285208a096450683fd17e90c9638e85470e760c9446d8a2711da202c03781a30c5a17f42fd8ee504b102064b986851de20d9413b82dd116633d440580470102273c12c8c7d12c21e143d643a580c206ec1be82bb081a1c7436183a50eea144c38e8ed70be20fcc525862d024e11cc223c0271dc10df60dd840d0e3a24841be83130eea1cda1bec1bb124210344d886c31132003c1e28caa86573dcc2ba88ba863301840dd840d0e3a1b0c4db83850ece3c8c00782bf0632248484383c5184e17c41f98629024e06f41fc8482857f2b0415f4319837626dc206871d0ece1cdc4d88319064632aa18cc1bb129a01844b9840d0e3a26dc1c288db00fa1d9c39b82db1e4625844848277087e3b5c1a9837d126d021e46d851f010d06ee4d881bb1955097618c8ca4837709744c8806112e6146c4d884b90656253420686c3030e003c46d813b078a2484219802b03aa06ec3b18908886725cc05e8c1704890f1638e8c9b14e606e418b8ad70e320b4410e8d0884bb264403089730a3626c425c840d0d86258412e802b1306305c5f88cef081621b44ce884f16860fca12eccaf065601842068ed702021dec12e854e865726c46558ed70866103438e83291a2201841958eb718fa0f144d886c3052617c470e84b7124226b44c883ed12c225cc4db89090a9e1b2436384b9167a307c05288b3109a21ac422810d0b7e3d6c3054433881a1c741948d1100c20cac75b8c7d136226b476b83ed12c238bc4db432b80c2103438e89b1021e32bc19484b711b625cc6888511136e3bd40dd890900c60b240ea86a4859317c454c41bb936e3bd44d8806112e6103438e86c30d4a07541f98e1d185235ac211892103461af45d941278c360594610410f86563292037c973200e2482030ced700c201bc04dc32b156d01be20680610e3a26c40378a3f065232aa037c6c3081a018404d8a430c0a13b431089b100de26b44c889b707da236c4b086c90d8e12e459e88b3116e21144388b1f0b7e043c3cf88630b3213146708b63080e196c72c409b8e3a17c431687691a22049c428844680c326c476b84a1081a018425b85410ef63c12030c4a3086626b4206871d0d86055c4d888db095212ac06785f107e618b42f284750376299466a82c90136047c03041bb8b46200466a8e11036e06ec772832e895726c44d684a30866236c2548541068632aa254c9b70ef621441f68b3d164e137a251c9b11dae12860e88caa886726c41968caa881b26c482389a4873b1c841458beb0e423b1c5778f0d1db605342b48cd9005237fc2b0438b808614f42a2800f0e960a4c4b088db1dea3b5c75c89210e9a17c445988b70ffe21c426f8caf06520e2c4848e2703322a642068e9b1a8e046c6b2438b86b62d2a130c5f30c2d0386023838a808714f42a08fd6805b00b4007871f06462554582877b04c2038475180431b1e17e4748438b86a210ca0bac6d30cf105ae1c5817481c70c5c5818f0503721dec13080e302d617c41ce842a893f181439486530c7200c44d2441f883e334c7b6441f81ca27fa0d0c53d0e9606845c78d4c834314f438f850b0a1a1294269841908362c840078d89169206842728de91b2a00743bd8dbb00523cfc20f44938832351a15acaf90569124602b80011a251236214852309f50b0e6db82c308be1a6c02a4433850613aa1a0c5f70681107e38f85f1096e31cc11e832f036e08560cb81de819f123442887670eea10cc00785410e3e134c66a80470892124c1fc841f0032006c71e8a1d1b923b9c5908dbb18e623941118dd3036e033c34181df1a1208541a58491126d124e2198cd50a821c7c6f8850d0b46026c39d831711c912464db8dc7121112362a084330e3e12346f8850d0b463354540809a891b1504219855f091a134c5428cd4891b15041e98d4717ea3352219ca6d07d702d476b41ed8bf23cd205ac5410e3e19a462685f106ea10cc23a81ed0e3e067c2a0873b0be20f4c2468e1506ea10cc16d8a4316ee02d4023806700ba168c72f802907e2064434083eb1f3e09d448488e7136d07b638f85410cd231342f883d303da120a0b4c1690e3502d62a0871f016a142a246c5410e3e166c53480b5816a0182243c5790f3911fe1268f3088eb2b5426044738ade18a2235cb050dee1a52231c7710a8e1cf200ac575002911866c1875088bb1294815444b8a36112a22dc1b90c5d11665078a6f0c5d112e2658571176213ca221c6ff17c61b9221ac30d0165105e3bb8a0f1a32283c01482650dfd0a061408f0888270c54209408b886210cc391808a882702442d085c31ca11046135801c880b145c4de43ff9bba0b421eac1510eee0f521eec36519f905d621c817487170c5c3084155800e05541c58618870b15341c243c78a8e269a0aac5f902a90e962a38a40873b05546c7846712ce1f4a1c6c4dd1bb602b2039c54500e50e1e2a58db886d322147948923068317d477243058ae2163459a8d1c8557054418883e6855336746cd40159452005467d42958bf6) (ReplayFast.packedGroup 6 0x8dc02988b302f6060442287ff0f5a32b42f482f0839305c426a81a900ea385404d894d11da1c7c058816300e624841728c2707da26dc2f8822514da284c484817906ca09dc11b41a981362534476871f0162058c26a807312420b940b88c2707da26dc49b87e71166202c23d85f1044a29b45098bc91211026e04d80b082e3021425140b191da02c4070c08515f502c60b880b1052e058c070892104ee309c4b088db00a223b417583ed136e26440cf8075195e260c70a825719c205e44228a9111661d343408c570465067e49b8ec5033d02c60588909195e1c7c510419f86b60d12070c0b1191e32ba058c17111b61c7c476894d15f6067c5638163010a0fb447682fd132204ec4b0800d0a6a03843df81a1016201dc0288909086a0c3414186f71acd067e0b8816311da2bec04289b713222584490887b02ee1052070c085136e25845148a451a2e1f9c484893700ea260c67e80e119f505c647688db001a058c4c885350e3e14f40b8819f1e7a392c03b80990b1606a44a6813b03421efc3e08a4510da06ec20a8085136e375c21a83910526083a0ddc991151226c20d4c71f062628fa0cfc8ed033e10520d0c13b05fa02ba0cfc17109a60fe463b88ed17ae2b1a0b8c53d09c62a1c61386050a7a058c5a484b702e201b41298125063e1dea0b8c4b701462d7c197416391da32ac4d88163078e10520b1ccab13621dc40b18b490c79058e476841511da153446d800d0a8231f44b9851112c232ac4d887710e3a05dc4848c2700a20bdc2f88f050c52049c203838d00fa2484162871a82b3158c4c1413199ca30d2092c909133a03fc25b410180ba139207cc96100ea014429781311305033e30281fb149e1b7c59f40a1810a34a403640818e923854694893680df01d470a406d80da00ac4d88641134a1c74037806d0056067c791896080db018c484808111661ffc4d889b700c201b44b980a112c205fc32089a5190617c465780b5129a0d940678515096e153446d82f30249033e6b68109124209dc4a040b58eea292a050c0610a8e26c432089a501421dd45a440a180da26c404088b30c822694030854700c626dc427880b0ffe253457d88ed044624241b28921164609dc47689a50e3a25cc25b82db0cd2236c6218523193201f416083a1084a0564579406d80c226c44db806300da033c1f5800f14863ae465585f10e3e06840d9818f039210aa036c061136e018c04088b300da260c4b08909108a05fc05a80a111b501b64b089090ffe01d449b884706b605fc05a8a43128101864d689b1136e1a140318909010222dc43888b511022224459884500c20a4c4c886410972196c4d286e911da0404288806d12c20fb42648b1f01f215140b588db071633844b140f992c226444b98eb3182e379c03a8163126e08b4118828e80db018404088b5111226b44d889b70d0a3b5c32d88ed132219044d2810109721ba4127871d1ad617c403189091166202c01e81a901f2236c0078b0d124209dc61182e10582068c4ec86bf186e077c2158ee1032e2fdc7e7901e80c732bc0ea8ed7144e2c140dd802b010222cc120877b174224dc0b8806d108a018c75c8e871d6506ee76b81d5144e090403781ba848326c42a3854d0a821db44cf41bb9362260c76b81d5160a289c04088b710e22644280877b174224dc0b88cef12e505c64db8545071605ac75c406f857601ba040ced702e206ec5dd808112c205c42a381bb0ece2b8448441bb810225840b88547135a26c44db81bb12123bc44a6877515c106ee4d8808112c205c42a381bb144e32aa0ddc71d0a3a31320b8c08112c201bc0b881bb00c632ba0eac71d1d71018e191851d0e6e3ae43bd8063059106ee040896100de06ec0b889ad136226dc34282931dfe1d342808eb90e3a17c46b58b4f0e36227c27441719362020403789b713222674529898303aa05c20ddc9b1195602044b081a9830e3ae2037ceb912c200ac03781a9017a00f465741a9929a26444d88caf007a061c0078973182e236c25c813b048a248418b83c515ae0904564406f8e3a00ac3b48a23021e2fb451e88510e6a248446d88ed121225cc05e8c170a2209dc2f588e510aa17c44078629034601ba040c9ad010206a40dd82bb9d7226b44d88061052619344ce84a11322149c25c84d517e220e44c18973182e2b04677894d10da21ac4378845109e20f44448e931052156c2ae8407081e11340788c350d021ba421e8d3b022213d212cc407186906ee4c889b11afe26da0d4c081132226b44d88d7f00d90206040806d136e067e26a883913623b5c0cf871d133d067e16b893709aa06ec0cf8ef912e625343b389ad13620a4c39b838505b6236c0d4825912423ddc57f807d1aee20342ee85e7105a269427c84230c562edc235849d15d2242212ccd6d195506a649b827f0352211a0cfc71f033d06ee3b38ac1133a0afc59f4081935a26c4342874b09aa0a4c3a68575130610ec03a871d1ee6144c77f4061852626c44d683190e961a141d2825912c2018419581d680c306ec12c82931362103403089ad0d921b1c18c837d074a25340408909057623b4090854d0eda41e215dc8b3109e06ec12c896100c231f414986c3136210344d686c90d8e0c641be83a5129a020448489730e3a0aec31584230d6e236c03e851909f10aee12c89610632)) (q (ReplayFast.packedGroup 6 0x2e6468789a4844b3c540628225191902d6522835b0169038e522874306b61d442bc8dbf08ee205413c80e3045908c66178f14845f1d0c1ad8279067a2f5411a8c2e845b018441f40cb948a1d0c1ad8dbf0ea215e406588e08437327441f40cb88ee20543a1835b04f2032c071883e81971d0c2f7868b019505c6136830f03c9032e40a8c470cc6032a071c55909a2056c5ea40cb81960cfa030c2111cd6080a021c0e300c2010c522835b0e9626746df810f0d1a0a944d840e380c229141ad8983016b33f44b0408786861cf2030c043148a0034043806106ce02d45da899c816b0034020871d1ba61b4c1c8845d00521ce4353846711610186043871d0ffa0d6c13c80610435021e02183390876018427183c91f210186021899d0ffa29145da854b11b6151c4c884d5157605c400640438ffa1d2c043822f001a19940218973016a10ec2a3854b1322236c071806102e3083435a89211432243c0bc820f1299038e21d854b11b60d6c04f85f30c32185c116817912420b845b440b5845e021c332804312e600343fe8a4506b61d2c13c829706721c742f880b50a8e152c4c8800f11b6038c490890f05c2253450c849502f205c477f40e38e3a003410680e2816b00344b083ed0a9a02d44a0422f810e0d6c5228a290e96260c08785470a8215344b085750c4508b620c81ca810f021c204800c810f1ff4522874306b61d2c13c822d15c21cec16d8dbf0ea2286414f868102f2011c30c85f10be6139421d808707de1a143b889b0845b1ff4522874306b61d2c13c871512422b846df87510d0218640bc82a31baa011c4a684e50eea0fb2112c01f01a5086e39d84e505b62eb20bac5f902e9083e706832904da152c62d42038c122f120fbc2831b96341c09a41959e0206520f6c00d064607da051c31701460da421d41d58c8e23b205cc0b90019067e4db81ff00ea067a0e6c00d11da0be44da41c992420bb447641a9853209c20d0c0e513f506461d78f5508be3ffa0c2ca29148a0db43848f5a830317cc0b8c0070c31058e035853e822b164408a410f9c2a140479540bd82060f0c2338f1681671c94757893105a502c67c08936815f1b5c33c81f1180102b670a80751d89021e4bd857512b101ee46d8973124225344c88c17017a19ec04380eb136d014e18f80b300da17e44d8871d133a25cc60d89b70d1a1a945068fb31a8e119c1c98fdd16b10036006890911da309c029841480e70d04274405381462bea015c08519fe01b2006c8ed00e6236c00681631322014c4b9851b05ee01ec4b08c7d184e0144056894d02760a245f883ed00ea33fc01540ad98fa25844b98991158226dc11788411536049c2e480da80f723b4563810f00da021414988ed00e6236c17b8297001a058c4c8805312e6146c03d81710d021ae40588c8f1242060403e880d0f8620b405780ad0afe04cc02389831aaa031a058c9b711da0bdc14b800d1322146c4a6813b06ca274c45988b711721f044388795075239dc4438231000602c203dc10f00da02144db89ad052623b403988db05ee00340b1899100a625cc28d87e50fc61fa43c88a4513ba1f0c43888270302323c4a6813b06ca274c0d08bc7075239dc44386890d1601ec11887a682e3043c0368085136e26b414988ed00e6236c17b8297001a058c4c8805312e605c445c88350c92269438e85f1189230d43148c57080e10640d1816502f211140ce81cd040608744b48b910ee6375c5e3894d020e274c1288dce830323b403988db05ee0a5c02989731242192403e8277134a0b0438e85f10d8105c6402810f00da02144db88ed00e6236c17b863d0e3a30d462b817914322d3c49b410f91da2bec61385f311da0a5c34b84268203108c2148965134902c61b281a117ca01ec03e83aa80e723b432a816300e624840588f01121223b416f8caf010a031c4db82770a9626741c3894d06ca043c149817102aa17d42fb810082e33dc435c4155936e186430b81790832106c11b85011d2e3dc476d813183220072087c0b11e0223b42a58125082902c605288ed021e25340588afa80f326444d880e118fa25844db83ed0ef601bc03c82ce8163014c0b18991010a026c0bb89b707da1c7448480b100de2daa087c0a500a6058c4c880db0ee6240c04d40db98fa25844b98991136201b425c80db136e0fb403782cf0be6038460f886b163e305c03a800702610386087896080e7014c0b1899100e625840708c8f1362043c63e896112e626444d8806d097217e406d89b707da01bc1678c1f10d62c7c60b807502a901be0378bf281b72b0406d899d0816260a093c9a508763cba087c5cb134903860528073129a32bc4b0872100a6058c4c88085136e0fb404d843512120d9405888b31f0633f445d40b19212014c0b1884502fe3acc2f88407024e18a204dc085136e1b9c4b089730a36269421d89831a3a005442640738e420972029c0b10a8a014c4b0807304363452039c8ed00e603844db40738162014c4b0871f00e6043c4a640738162014c4b0824702c6031c31e80b100a62584123890900e617c41128f3480e70d943a589210a8a267447281851166215c57b81ed1359014e058871f02c6264447684d50a4e05c44db83ed184e181404d894d00e624840d48075107238540e489a500a629b4484405385ca287c56f836504ee) (ReplayFast.packedGroup 6 0xde49082770e960fb4037896113220a5c38f89cb11b621ec02882e1092a01b40cf85f31306095c67d8179108a1864459868103ad00ce3a583ed12c214444c88297062e00cc55b861111b610ec028883909b6099c4228c8f116601b464b80b0806735b439089910a9e0294019877b013617c42378e1d03961bac1fc8bee8067323c06d401f849a0712009cf6f0d7100061ad8279052e1ff400081cd00060a7c0238013022e317c1b088da8027010c14b89b50002000c2d987fd06b609e40e6829f006623b40bd8c51112e02d452287431b7e1d4423b87891a82217c065858900960332000c043136a0a5c0e380c50002004c7b580e2800303140e38033102a29143a1835b04f20ce44c88a251b7e1d4410884770f1201843e6883f006e007c000815b1b09004e05a89b104da010c4da82970eee004c17d8ee911b608bc02f80ee80271ff41ad8279053e011c0c188db00a225842728113133a1ff41ad8279053e060c46d8051016a26c401981790e86291402189b501e616cc062887f0c8a26940188c57135a1a043aa801302fa05740ad883f0cd615642384013806605e405a89b102262674136835b0e86291402189b50ffa09e414f8183001e077c46d81a302e2248402889610a7625cc03e8dad0c8a26940db87770be228540a780f3008e015c014810718ae1a043aa8031135a14e4406882d084a00bc062881501ee07ac009848f0ab207a20c1c0b51362044c1ad803302f21ff413c829f008e1ddc13680c5038e20545148151064e0f5402f81dd073229bc78a812b02b6081c06181890a2215242a187dd12c231f465687a08227010c0c140f38ffa0d6c13c829f016a26c402189b5006620543a1833d17aa0e640f3815b040e0f5446d8c9900a22584089814f07320f541368179001e079418783d9124203cc4b9853b0ca2267472f86b90451044e3fe829f07aa236c02889611932011c3bb826d07ce0c3c49080f784da26d466a897301e7236c03e8525038e05e400781df034636b4406882d084a1dfc32887d6818b02d44d88043136a20543fe8a450e860d6c13c82970ea212d4079835913220cf417d8f6b1dd20e6411788da806f29143a1835b0ea200cc40a8f15018a056c2ac801f806629146df82110e860d6c3a884770f421fc43ce87db0f121f3440a827903122bdc0f7803701a6007c089823081c71d0c13c8033148a0d6c3a88dbf08ee018441f82110b661ff414f84d7192a00cc5228dbf04221d0c1ad875108ee038c24340cd8b0a135c10d879c80bf054402bc4bb17c61c0c24d86ec80671ff413c835b05462da405a8815148a1d0c6df875108ee03dc11286050066015c3c48d410f9a1ed411a82fb107e198c19d833f022600bc11680d280af010c4da87fd04f20d6c52287430ea220540668057038615f41cc820316d20be457588ed00be236c1cc8fd5045e253202fc2f911da0b8c11940578ffa09e41ad82a30e8620545228dbf04120cfc01780c9019a044c1cc868b006608943a880f70d02080c0238b690e960ce411a82f915d60b8c17d883f11da015c2ee87b10f8e034c2ab8a2500be08ce489890d07aa3d4a02fc05f118e24e41f7822f84da1ddc155405f8672186430b818f083231dc78b8fe30126233446988c51c761ddc3304033844a1ff413c835b054629143a1875101ee36fc23b86810406011c5b480b50086205419c84d7006608bc3458209019a0cfc08980c90ab2034c3e587c70f66217402b8589014a0bec17082f70b6626a44ae897f123a23ac2f9805f1916294463b871b0aca063c2a985051e2d08be01984d70c0a03dc23b8681008e0b6c3c48d410f6a197c02b80a505f60b8417982f712ba24744a488eb04da13a42728419083631dc00782a9080607942218197031e1ddc00e8c130aa63d7c7718f16844b1ff413c835b054629143a1875101ee2da4021822509ae00cc119822f00ad08ce522874306b61d446df84770f6a1e2465e899c844b1ff413c835b054629143a1875101ee36fc23b8b69008620fc11282fb009226642f18ff8844b09e45228dbf17f6197c3fe835b054608944ce422d99fa015a112ca450e860d6c3a880f71b7e11dc40a8279197a32ec3c487a10f9a1ed43f8849103de15d41124203936202d602188150ffa29143a1835b04f236fc3a88bbd091211dc05a84d5045a15e41018b6905461e243d087b50fe21244117c2fb1369080e1168815148a0d6c0218bbd0e8612243a88dbf08ee15e43d087f1045e15643ee8279107e21d4101422d816a1354522874306b61d446df847709121ff414b8235045a071c17c800306b216cc64a422d846a08b45228dbf0d1a1d0c1ad875109122ef440a8232846b010c4da40b5808626d405a823512c108ce11980f317aa08bc0ad8cf70fd908ce5228dbf0d1a1d0c1ad875108ee12245de881504f21e243d080610f9a1f743f8883f031208bc01b8232846b08b45228dbf0d1a1d0c1ad875108ee12245de88150ffa09e41b684b10f421f1c3f587dd045e089414f82f903120004119c15b1ec10896522874306da0d6c3a88dbf102a09e426b804b107e034c0898224845b29143a1835b0e961b9c3a88dbf08ee1a042448bbd102a1ff413c829706722da415182db05f20bec07b88ed0f121e843ce87cd0f6a1fc424884d7009620fc11283991dfe260c7748b5b18ee)))) (q (q (q (ReplayFast.packedGroup 6 0x552016c9731322260c60b844a8057003400f802d0242157c0d2802a805b007c01089092036003446d820d124209dc04289b7003e38344a6836505e6264409d8021135a3b2437381c713061404019802d021e118411b804d116e22e41d083a30f2a0f4410584e704b6057c20387f50fee1e943cd84af0d1211e2010c0210066007c2724033810a140470a800d003e38344a689b7008e00b4034832d12121cec50f8721124100b604285011c2a003400f8e0d129a26dc46d802b1212083450f89208057003400f8e0d03c2157c03d4021801a007c706894d132213940238021126e3e4422f84670056236c09d8033121201ac016801c80670034106821f124100b61918194805738340428f011ee201741c78bcd003a09a40c54021803e1394006802111b60cb47b8873b179a1c5438b8b5b1a1a33ac02e802903fa03946ff834e80430e74490801f09ca011c0068e0d129a02144db899105ce008438a871f12e607e43df87fd1b46242403589f90586393c5dc8c0080432484006801f1c1a253417380a5008e02144db8991144e285c48484491e1a0d942b485ad08ce1ff479988231b0e158200fc991001a144401084d50a962aec46d801f0e3a00ac4a68033121200b4042820d136e248401b890f0cf624dc0208b0b1e1a2354080858b03462eca016c03312122644010854b11b600ac4a6813b003e1c7426a8abb0a7a00344d8806d097217e40168733062e2484219871b008626dc01b890f072624dc2748f3308ce227a021c6d108a500b600f871d001a01b46e98021132226c425c854b11b600ac4a6803312120bcc09d800f09aa2aec29e85111e0a2b24730877b1242068c03e84331b5a0464406837b1c9e21c401640338056003400f871d0042152c007853d06462554582806d0ef6374c2fc80eb15922834030807a8057007c05c8ed70056007c01080b900da17e400689b10e3a0ca468884d5157614f40198c350c3210640e78c3680671a0400386a48057007c01080b900da17e438e800d065234444db89b10a96003c46d84d5157614f456b81e503c624840bc81a300fa00ac484827705c20b04404880d0ffa000443882a1126e015c02384e9169e0e4a015c01f004214f4006819900a5007e010854b001e003400f83291d721dcc1368a3703e6092c0e2401f934a00842a588db001a00ac484801f041a40e2015c1af134a00ac81c402d8b1606ea015c0211322144426a8abb0a96236c4a6813b134a26dc1828983001a00ac0519074805700842a589910a22135455d88db129a04ec4d28305034a260a010c021005602942a2804280570084432854f0e3e003c0068021065226dc01580330e6e1254484806d13ee218402d82c8805700344ce8ed506521dcc1368a37160a07940b280f4804325842888991001a25340108909005a0c8c436886b108a2914015854f009226dc05683ed0fce1d4449b8351050a01d4347898310720a9a024c961001a07440428ea1136201245f880ab0875012604289b112c2173426c843b107100ae010802d10da213c422800d12120c8c4b08511132202942a2806312e6020c037812700f22fc474983bd0dea3a82010c94d00421514024886d116600ac4db80ad07da2b7a015c97312c2264404289b10972379c4c18075005641e2024c97312c214444c8800d108a213c0bf8127006626dc042802b00da01d434f8bf104b23a4a010c94d12c22644006854f004221b4435817f148a07441e7402d93222424016806311b601242a740638506003405285450106018c4d88e8501c100b64848991005a02942a2897300de260c5f88cef1362020e0bb809a80df003421d80750e3a05dc03185f90d9a2834030cd4708ce1ce411c402d921225844c8800d11b6003c2a78061087600b40bb89b10156137a030c00d12120c8c4c88bf109be05dc450404992121c7c4b08991001a10e414189a50876260c41c8bf109be02140248351021e22cc4228b11055a3ca44ce4049801a242431d868f1339008646d896113220034010892102d610ec41c8bf104ce021426f402191b6258402882971322253409d887b043e26dc49b808500ea2fc426f401f934a236c49085111322135429e8abb009221a441087fb0f7a008400f894d0276375457689b7126e021403681bb0b1625d460b40219242236c1708991052e00340e3817900c2253409d81f904160ea414d8ebb07a20e841d180210ff2190412d4061801a083c81c405f8ad2107c23389ec80af26444c1850119dd007e490805709aa007c55d40579242236c170843b04ad007e27689a511b60b84006832904ee14444c8854f00921fec14e835120721dcc13681f3003e0f82024c42900fa0b844ee8a9b1b5a2e4c212848d085a133a01bc0330a96236c49082e104ee135455d853d13221d2c14b8605129a0d944878ebb0cf624dc1d180370ef601b4349800714a23c140bc89a500920a7201bc8db1242253433d890f126e0d9417082770e960a5c01b89a5009216b4591804702f213a454884191d2e037c76d85f71429012621482e10ff6200c4ee8a9b0f8606ac02481f8806f1d2c38e85f1169e30d41fa861b0d023b240bc8082806714444c8874b12c201bc1f68033124209dc01b89730a9e0294021894d00f20d9456f82dd013622cc11b85f1108a05e46338b0e8087264406d80b90135) (ReplayFast.packedGroup 6 0x7422a802881ef267432880e6815f1c6405740f582ce085a079c9390ada24fa078c28b0f6d03ae1a0805281cf00144da405389d2014c20d86151b4102b63008db281070d043098f9680e7106c039406d8bee17c438a80831fc60c2c056403584fe0e6c44e889b114e20544ee87951b5e0cec19e83cd0796081401a806c81a71a2c1ae88ae80970e6c1a98277113a226c3fe881513ba0d8c57e8b81053e058419e804b0222034c41f87cb098e1e1a071c2b70566066419a40e18dfe171c38040b386220a2c05940db84da29da06cc00b069103461d189ce819f14c455e40cd8e5633ca065ca0f1851031663d820081830b346ee405b8636016a050c05d014102f64d9891f1d56236205cc8bd060502964538795113627741d1810b0799016e0cc8a99110a389c30d84851a8e3c9c20c8d65001e26840f280a504da046c02d81fe816f020c74740b584da3fd2058c8df1aad02be2fe85fb1862224a017c02f01e20342028c051002902b67948d668157090c0b640a98bea0fec30b40a7850e3662052c38301521d82030c60100c1028e4398dec8143051c6fa80c0813f17c478f8618804f009c011859680d301a419081990569026e38289691dee12fa03dc41b00f502261108214802f005c356821d1429021e0b7861c810b2a9c5078def0051020e2fa85f7186102063928e1c80f71aac30f407981ca008c6648349190e02f41cb40759ea628e2037d0230a1501b609c81370fa901960cc831b04da248c0f281dd00c63a6c7b49051001e02dc3d740638636066413681e512460e0450a85f51d1e30c4007406193d207f410c405f850606e473383091cc6377414a82b280af1484296894e80ab186c1fc8a1280a713a420d841907123a52026c077202101262a485b500ce397a022c6d905e9010e814819c80831a5c0ba403d99521a7c30b8b5d08fa368201cc5f3006f00ac4ce4007800a07fc0038005006200364d280050c8a26d2003c00503fe001c00289b50c7a17e43698679001a21cc30c8652801b18f42fc80070da619dc22f867917c22d6c0068005136a351c1bf8039002e09ac63181f100523d446ff86a70b1604b42cf81231d463c5c01b83df18620c1c17740398c7a17e400386d30cf22d6c0068005136a30043ae80390de6194c0b3861880731b4c2fc8c010cee117c1bf8b5b1a8e2f8401c8ff71ebe0acc08285651e2e0c74183814f202e38946954039803a0dfc06c8141020900de49b8005006217e436980030cf202bc631888b06fe34c47728e94806700140ff4007800e00b64ce8005136a00ae325849f1361008671d81fe801b001400681ff179a037c1b9805e803f001c4c5400d801a00842ff86011db61c6433a845f06e20d32006c00d0322008422f846506e20684014400d93da0a442338054800b007c0068005005600dc01685150ee21dd43b5806d0be600cc484851d1532011451386b70ed900ce015801f005a1dc403685f30eea00140068515006e02b44db803311b6153444c8367096e04fc04f8c3c8067007c0168775129a00ac01b89b706ca0a5c002800d0ee214543b58ef912e6258402882f301f224dc4238cb71b8e333c4c18681080e30d421d402d805600dc4db8005001a00cc4b0801f005a04246b685110a82236c490897300721cdc782851d134a10ec4848429130601445c989f319f500e6015800d1ada248400f810911b60014016854112e601f401b89b712c20b6c19183291212253413b8365087d00de00f8767010a30ec036402b800a258400f800d1d4200ac16d8323065a0d0c19483171212236c2a0894d124209dc4b98ccf06ca0d4c4db80a1126d00ae0068ecf007a00147508961003e00dc4db907913621dc422b8b05005600e446d8909155a1504490827705c225344b98365199d00de3b387368067007c0068839011231f2016c087001900ae00f800d0ee2021a002c01f001a00ac01980050e2a00f40168618800b007c01b8775129a1d9c4db8005005601b404089b10a8e0034513873b121201044ea80ff13390106006801f0a8e1cec18b8921144e242401b8775129a1d9c4db802b00da00cc45987ff1baa05e4528802b1dad00de00f85470e6a007c2a38036807b332c4ce403783da1cf2019ced5003e151c4ce802b00da30ac04f80a7024900ae00f8547006d001600f854700562674019800500da00de50d81ed08c500ce006801f005a151c5288dc5143601b2016c18f032e125a015c01f208a151c006860501ce0f247b18f910e72033c01440219ac6015200fc00d1322007c01089b100da00ac0168187044612dc090812511b600f449083290c0a253409d84b90866138c1e4882e805b00ac010806d003e0034016899d00ca17cc34e402d934a008431b402b803e0034015802d0e3e19a2016c033001a00ac196801f096d00ae4c8800d003e0d9c5f8896111b614ac0168c17006e1c741118797005500de01680339322008407089b0805b1c7c00f800d06861cea015c01f001a289c4844021803e264400680851c1a00844b0836707da20e401582671212289c2af871f00f500ae010801f001a0d0c55b80a5003e00340108343132212dc04d4021801a007c706894d010a26dc0108ec90056061c4e5832d134a25cc39d87150e4224842148d7312120d9416e8277005a138c2728f8d008e18ec67a899d0d02)) (q (ReplayFast.packedGroup 6 0xcc07b86a9020202a463b4101806603dc35480d5013203d43938a8d0e3617d47f28e6f022205b40b881130e022dec3b040f58e4e2a341458b610bea3f940b781a102ae0edc73d402b8e4e2d4c7f2806d0056142a04cc72717ae021463b816b01322922025c101025100ee0e380f7006603ac4a6899112420ba44a881cd0076242407a8ed3009624da07ac9a51242254444e87fd03aa1aa40c181670ec20d445918073184903262c581d50d5203d201dc1cd01d626444a6892112a2226c4ee82e9006603dc35481b101920744769803a819324844a680330d52055c6da893708f62e040cc82630346077c653800e807703ac4c8894d1242254444d89dd113a205401980f70d52074449b847b1eee09fc54c8199030603542fa80c90076331419e41d1806603dc0e7c6a91b6906c60d88920839b03ac4c8894d1242254444e87fd05d200cc07b86a9167205e40e68909160e2c8a0e6c2c9007e06c64b98db50361072e4a88645122d00fe01f8bd6838f00644b041c58e4630a2017c83d09b600bc62241c3a03a3d6a07dc5fb01f506c67698f11126d058e1bc892e82ab24dc01e8ca906ae24220a9cdb512110066073894d00323c0a0a0c27b04f9006600c80eb1ed603dc2f880330d52312459c818102f205040a9893715d6000c3fe818317b622746f4885b0e55054e07b86a9189238fa0a0c019121102560a0809501fb05540728e3a8073037c03984e909c6019c01c40eb806634cc07b40bf820603f403984e88163201c44d408783a602fa00dc0871299006600c801b01ed021e49088db126e2bfc4b94073812a11b406a40538b1a25ca00cc0190ec2054c76b816300a5006607b875f003202c200dc38906f21acc20d8073010e13a200cc6a91b42014c07587610032006c1578c08831b0a0c0c681b081ff03fc4a641b3929a0bfc47641b1836236c416a81db025608fc1df40f9929a0ba4490407780ee271407c40d187420342044c06b059228ac20d8419003a3b940d9808883831c8c313850682ab037c0aa8c0302dd05560aa85ff0ced06ee2f881c1115a0562037c543100206ec391806e838306040c181a0837f17c455341bb8a860f4a0d7c2f911d906ae2f8846f1dc2185a0d2c7271d5e2b3416941a182de03520cfc23f049a03820ceca0f14e6048c01484bb04de1c020cdc5f10e4a283c5398e8d02463b842178e5a810b17c404240db8eee036a0b0c0e502c203520cbc4bb02be17620cac07907c5062e2f6818a83233ebc014418f8eee09b40a48a7712f9062e2f789e082fb27b401485c518f605f205ec58b02d6055c2dc8a0f095a02f2004c00910b205ac04241878be21b6c0db82630c5e1c0408b861682cf05bc3b085f5074e27ba07ac18301aa05bc054c0a902b1036606c80f50109035e62b83f102ce171400e80d706950366391869501b203d60118bbf01ea0d2a06cca0f017a31ca051c9ed0be22f6c0c180d8804f31240c0802706e2315c05183b1075e283c0e081d91cba2e441eb86fc814706044f68c57178206044f685f101460d24005819a804f0dc462b85f1075a1c94013809f01ea0d2c5df800b141e165c00e8e8d0932005a0c1c5f716f906062fa8b3a8107066454c80830c3d05fe2f88f3682fb05bc1a7417b8516369c1db81bf020a0b420abc16b02ae00a2094c15902520252080c46d16e23e2c06a40af8bfa17ec141830b1fc639440574077938601dc1728100819729bc06540af8be202ba0bbc7250bfa06f41ff41759b96092409e40c1858e030201fc717007d01b62fa806c824b1c8c09241738aae16c20b8cf51130505be76d898282db3d7c4c140df81be260a072c0e5130505ae2d3898282c3167c4c1415f8b3a260a0aec59b1305056e232898282af16944c1415588ce260a0a0c45f130504fe3a580070ea100262fd8723001210c434a41398be218a2067c2e1019d027e004809e81a71cfc069413787f21382097c7230df5030616580c0810b1c940424127861607da036cd4700d902ce07780b2807b17cc01e41258bf618d2091c7251bdd04861848884823b1c8c0ab411b9dd2039a08ccf6b01cd045e1fc8480812f283c0dc872508b630a453984010e32025a089c4a71ae21b9412682d88223143c24c8436821f1c9c048831505a902f638086fd04ca0182002c0050179033600280cc81c700140714031800a00c2085c005056102ee00280ba8213001408e4107800a2dfa082c005066d040600288ea81f300144a440b1800a1df2056c005066101e6002833280ef001448e4061800a1de201cc0050aa500de0028550805700142aa4021816218aa00fcd91174e24aa003cec91c2a3b1400380e5003e27b476d81fd0c02008433f8a7d015a27942328fd91ce60f02010c0051d8a001c0728020803f039c762800701f200da003ca5f1d8a27b420f81011d8a001c0308ec50202039c015801f015900ae7628101000e287408289ed1e1a1b2c015814d005204bc096807880571b2c7868909129a039c1a889ed0e16248401c801d02063c5c03b812d005207ec1a78399107620243fe829d02f200ac0c0899c8073039c0fa8227007219e2082c0e7020a001c7b5410582023b141b780619abe0ddc22f80611db9040676289ed020219cc1a78bb90ac904062b58ec505723b7207fc30111b503e607280df08ce17fc0b9867d1eaa) (ReplayFast.packedGroup 6 0x39c4c8801500060344484894d0ae214cc08840159882000c00a8f3b01a2045409d8908802b000c07b800d0be231245ed80d1121200c44a683650a66043c3958681113a30d40008133126d000e4c880d10dce000c00c8f3b0e5622745148961002a242200cc0f7001a013405e80a3000617c479d872b113a291400c8961022a24244d68c7d163604fc07786890532084c0c5810080331c8c55380091fb205f4011816b0069000e026800301ee00342f88c4900fe1cac44e8a45014602f41b88039174e1a04013818118ae1c8c5538fd9153a035c00c40398186009c01c86b8818717c400489ed17ad02f602680c6814701044398a8e80ff26fc08389370e462d3c61f404d81ee00342f886e7009a3cec395889d113622945148a4513ba2a6c4388961022a24240188b33027e03bc0c2836b035226b449b86810d12348c0c3892100fe028c67080e480ff31f44b9810d000e044c03f40a3817a00d65538034809b03dc00685f118922f6c04b80c30e56227444d8a4513ba24240188921000224dc1b88129174e1a040c0818313da37a4051800b0732013478b41298be204cc01c8c3f0251030e28889bf020e0704193814b00ce022c061413b8222253200acce1002904ce06f80728253041c395889d0ffa186c0bc8c931505036637885d48033006406c40bd803202f2002c0190009001e0038280824f001c47341218032252a08ac01920e5044e00384cc8223001c573410f800e22ba080c007107d03f6003833c80c3006403040f580320e52079c019072d03be003874c81d7001c3a740998eee38ec37e86ff09763eaa03bc14f00ed025e1878099001e06e404b83b50289039639580151139034600c89b681930574285407786e601da054c77704da0c3c0438096813309b456c40078032001a04ac1af1211021e0a483b507cd00660198ac3003101de7ec83e480a70c3c209800f15ad012e17d8a4c807b03bc0d2403581aa0394014402f898a2f3a016c79b0f4203444e787dd057a069c0c4402b85060c24234401981ce03ac00c8f3b005e03ac7b5802d006600ac34c80190e5622745148961132213142b684d9080e09847b5872b113a28a44b08991098a15b45cd402f81ce00ac019802f03662a4c4c5402f805a00644b080eb132215b42628f3b005e0a0c019802b0d3231b444e889b14522a6c26c8407006a30d44d28d1d007a25ca01ac02d0032258407589910ada3cec2628c6d113a28a45cd402f81ce00d408d802b01ee00b40178032806b039c019802b01ee2a4c03b802d005f03ac00c896113223cec2628c6d0ada227451484d9080e0fd2016c02b006600640168035005e33fa01ec727152d00d6073894d003200cc0158699005a00d401e80eb126e000c654804b12c2264449081551406072a025c041030e34c201dc6d3038900d6019802b0d32025401580330d3238fa017c69901fa02540a6828b13de0d241a683b903ea00a400e815b009d00b6016802b81ce03ac00c8f3b006a00ac01980f70d5203ac00c802f129a25844d6899100961cac58b8f6b036600ec46d404b8ada131444e8a2909b613640238407186a269444788471e52075201dc06d024100be01a80f7005e1cac7b58163036500be01d89a5005600644b080eb132215b426289ad129a00d41458339006603dc354889d114a229c51487fd111e21c43ca84db09b204540238407009624240d4827b005e3dac0298ce111b6070c04383991c3e0752043c3cd079604cc043402f907a1d14262855b005e113c0a087ca810f014c2c7808711da09541288c70810f02440878315010e187a025c16303a900ee015801912c203ac4c8856d098a00cc07b86a9186a36d42038f6b0f1900be2628a29005d00d607580191e7600ac01980f70d5203ac00c8035129a25844d68991124224dc262856d12a209fc44e888f1452269412c84d8806b26b407b8035113a1ff4514802b00661aa400c89611242131401d89a5111e09dc0a9403b898a00cc07b86a901d6006459c8c3502f236d420384d90ada03cc3b089131b4a23ea01ac0330e5620dc16d8e531ed500ae00c80eb1e7626b401a802b0bce03dc4d285dd00661aa43928b3916a605e47b5872b113a1ff43b083511982242201ac02b0bce1c3c3868707038e03dc01980eb006a00ec7bb894d132224844d282e912a21c8c025889d113605ac4ee8a0f1541012e3548c35037e2dc40ac403b8056179c01980f70d5236d47b5872b113a1ff44d2803b121100d601585e70e0e071c01980f70d5203ac4a68991124226944b982e912a22ce461a889d02f2101c3fe82730af61d841a88cc1006a384c484403b8d522ce40bc8b07198100ae0e380f7006603ac01d894d019203d449b802b1ed6242442380c701521cac1a98157113a1e0413181b50ffa236c5758315173d00ae07b803b019200cc04c80f5126e26943938a8d01d626444a681c70d520064141802b00962d4c093858b02ae06cc4768fe511b608ac395813b0a6e228c45288a7035a21c43ca87610b7a0d4444383cd04aa0e641cf8c5305b2273c0d186cf0915032601d81c701ee00cc4b98111134a032476981d50202012e3548f29009638da064c1c7007604444d28973006603dc0898f6b0e56226c54d80c91d85044e0e78032822325cc07b87250be205fc5a98ed30203211c7b58cf08153))) (q (q (ReplayFast.packedGroup 6 0x398c2098125001e0634771400381ba002c013898b1e06000c008872b113a2914009800d01dd004e0008f031316002c0018011004e1a041648c35080e176c00a803f005d004600085f10a22015c09781c08007262c0058f03004e17c4001801300360042009c02709de3cec3c740038002262c0058f030042005c01385f10d020b24009801b0e56227444d881513ba00647bb8937135a25844a6892101a60d54344827f160203f400e8a45000500763c48f7e8037013402b401380c21b8c04d400b81ba0004009802713163c0c00b8c49003a01ac00d800b1166298c395810900d23102005c001001603ac1a88b5709d2124c071401b80023c0c4c58c49002e007403580270d020b240c08d4717ae2d5c014872b1136277401685b5003500b6030809a805300042888690802703740008f031316005c0108c49003a01ac27484e508321444395889d148a004c0c980a718ae0d4434080ea804f00cc4c58f031882008e00085f10592016c0cc80630f161ae2010c0170da6010454783f50eba34c401d84470c5d007e000813d1b9606f45378c311e3900665ab8000802f00042f886c4802b1cac44e8a29148a1364796401382da01ca008cfbb021d003609085751b99002e00f8ba7127d002602f8000800f389c0004005800226944c9806503a9000e2c3835f027d000601980010232039c000800d0236025c04a40018012008c0028007000203440738909129a25cc4b0892107ba291c2024001800e00240118005005e0344073890912e6258449085170aea000446d862300fa033c42484f90f8a1104025400181ce000407b800300fe3102003c007000a008c00480d101ce2424027894c8003008c00280e700022422003c005004603dc006800300221ddc003800b076a052401280a90e4a17c409c81bd0086315c5098a1500aa01dc3778ace8023000c07b800d000e0062005c7250be2283c0918e8d006e00a421784a51cba174a003c0a90eee054418883b3000e00941da808d010e0f8c6bc826b020602cc07a40078e4a17c4507802900e23a3425d81bd085e1bf47f186b900b235e2002c0051882039a002c00b000a03dc0068c49004617c400480030c0a2f6c0768035021603440738909129a25cc49088db00621cac0888365099601f413b89ad113a226c2bb810f000e029403a89dd15361a2c247802c8017001407b8023001a17c400187250022004c145800b07720054082817705a6308420c8092802b00943928c490be22f6c53981b90356050c16c812d0dd9002e00280f7001a17c4001802300221c94009817b01e20a2c0858c49141e00a403880811d1a12ec0de842f002e3084062801d0336002c6f486811e2e03041a5835101a2043c073401381ee003401180050e4a17c40288a7308de1b640d58ee10e361a042748275008e242409380d080231c942f885490026060462b809f1fc6067402e81471ce9001600680f71892000c3bb80050292004400a8021031e0ec41b88194804303dc001800d000a004400cc0e70046042c395889d00320342008cc490be215240088f7117b500462a48011002601240c083f1014100560548050800b000c3bb80f7001a312401185f1002a00e4085800500ce0dc401386b9029e3ebc01080290df21084252896703b21c5c39280ab068e0e64403889b00dd019e00280f7001a008c00180390216014403c800d000603dc033806f8e56039a033c777113a291406884170d021ae4075814f06a20f8c55983e880a317c43928a8d0e360fdc610400581ee00340118003001200e40858a0f0eee31242f8809704da2f6c6b78703029e1a0425d802902e601dc0db8e0103b204dc27480471a5e0e6405880cd000900e650787770092004c6cf402381ce03dc001800d001201440338023121202ec373872b113a034401c89608047168c01187230be2150c0a3808f00de142402a8165185203642eb406781ee06fc39185f1141e00a448d85c5023a369c11e80670d56107461040678e02045c61a40518e4617c429d83d300a2168c285811f1bf205a47008c5680a32f5c39181bf0b8a14ec1e98d9519a9013e4b989610a2e15d408840399452014467d402187d20f941d680788003034449b896112e60004740400981ce03dc006800300720584033800f141e022c00485f1016a00a404c8123015a02f405180c70186037c02780bf00421c5c66940c781aa056406f89e6817b06dc63f40b58be212ec0af80b501aa312406f80170039019e0b08067017a026650785f10052048c04c808b001202d406180df009e008440e87170c5e1164055834e818717c435c80e1033e08f412f823b0e2e03cc1a340bd82be02d62f880d502b2037c52a40998012026401481b7030e076435c881d009d02660af81bb01aa037c35c408b82c21ddc507808b029e0262045c777141e022c04cc6b90dfa1bfc25e841081171ddc1b98197032101fe3bb80db06e202d2004c5f10e462a9c03f800902c217c4065817c80ff17c455387231b4e05840144039801a000c07b80d1121224dc000889d007225cc1dd845111b6019c4b0403981a2242449b8001113a03dc00685f1000600e464088da80cf31242a4801309ca315c1468067026100e63918543007101363918511017600e61ba808b019100d600981830519006649b80011211005634b80988007) (ReplayFast.packedGroup 3 0xa14000400986ee0002003c199000100160008003050a03dc62080010642066405b8006800700cc001800901f2002400181c9000a008c4c54009800a000c00482db001606cc00082830372399c73185cf1bba04ac22c80af0139002e00080090506001400182db001602e409a81750b9e2e2c04887251492007a005c0011cce398c00585cf08fd0026002800d18820004141872503723914136804508b600241ed80fa801b001400182db001a00440128085184d00460008283007900361368052800b000c00280f9000a000c0d98005000603fc00182db13260004141806d000d000e00180d08017000439283090372)) (q (ReplayFast.packedGroup 2 0x26765898b1e0617c40038a15000600743558015001a00140748009003e005c7458018801b001c011807b0d72003400a400b8006002c5eb400180560002011c083000100860448000803f2a4c000401d8592000200dc109000100665308000802b3c3c000401397420002008ca2b0001003603580008017) (q (ReplayFast.packedGroup 1 0x310478180050006002400d80130002001c00e8011106e101c242889d002a28a4023800d0016370a006c003000e3c0c00e8011090a0054002800f0041) (ReplayFast.packedGroup 0 0x1ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h59 h63 h64 h100 h105 h110 h122 h125 h127
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨Z493,Z3806,Z493,Z493⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z2753⟩,⟨⟨(R u70 Z673 70),Z4058,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,Z2203,(R Z2908 u116 116)⟩,⟨⟨Z856,Z4138,Z856,Z856⟩,Z1519,Z2343,Z3318⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3614,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1099 70),(R (R Z1745 u66 66) u100 100),Z2594⟩,⟨⟨(R Z525 u67 67),Z3861,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1293 u58 58),(R u71 Z1999 71),Z2785⟩,⟨⟨(R u71 Z720 71),(R (R Z4076 u63 63) u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R u36 Z2231 36),(R u121 Z3029 121)⟩,⟨⟨(R Z896 u66 66),Z4154,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1539,Z2413,Z3378⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3707,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R u52 (R u36 Z1809 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,(R Z1346 u59 59),(R (R Z2060 u72 72) u100 100),Z2805⟩,⟨⟨Z768,Z4095,Z768,Z768⟩,Z1460,Z2255,(R u57 Z3111 57)⟩,⟨(R Z945 u67 67),(R Z1585 u127 127),Z2466,Z3434⟩⟩,⟨⟨⟨Z454,Z3752,Z454,Z454⟩,Z1194,Z1889,Z2706⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1378,Z2158,(R Z2856 u127 127)⟩,⟨⟨(R u1 Z806 1),(R (R Z4122 u63 63) u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,Z2317,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z1001 u116 116),Z1635,(R u57 Z2493 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),(R u36 Z1695 36),Z2548⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,(R u121 Z1252 121),(R u7 Z1962 7),Z2761⟩,⟨⟨(R u7 Z688 7),(R (R Z4062 u63 63) u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,(R Z2218 u105 105),(R u57 Z2924 57)⟩,⟨⟨(R Z868 u2 2),Z4142,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1525,Z2351,Z3323⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3619,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1105,(R u36 Z1754 36),Z2639⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,Z1301,(R u71 Z2004 71),Z2790⟩,⟨⟨(R u71 Z727 71),Z4081,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,Z2235,Z3052⟩,⟨⟨Z907,Z4159,Z907,Z907⟩,(R Z1559 u63 63),(R Z2429 u127 127),Z3385⟩⟩,⟨⟨⟨Z424,Z3715,Z424,Z424⟩,(R u71 Z1153 71),Z1857,(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1356,(R u57 Z2074 57),Z2810⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,(R Z1477 u125 125),Z2262,(R u57 Z3124 57)⟩,⟨(R u52 Z955 52),Z1595,Z2470,Z3443⟩⟩,⟨⟨⟨Z463,Z3758,Z463,Z463⟩,Z1202,(R Z1900 u69 69),Z2724⟩,⟨⟨(R Z627 u69 69),Z4044,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1382,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z826 65),Z4126,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3303⟩,⟨Z1013,Z1639,(R u57 Z2502 57),Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3583,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1076 6),(R u36 Z1707 36),Z2574⟩,⟨⟨Z510,Z3837,Z510,Z510⟩,(R u121 Z1260 121),(R u7 Z1977 7),Z2768⟩,⟨⟨(R u7 Z697 7),Z4067,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,Z2223,(R u57 Z2928 57)⟩,⟨⟨Z878,(R (R Z4146 u63 63) u127 127),Z878,Z878⟩,Z1530,Z2386,Z3335⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3654,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),Z1786,(R Z2644 u116 116)⟩,⟨⟨Z553,Z3875,Z553,Z553⟩,(R Z1317 u122 122),(R u36 Z2016 36),Z2794⟩,⟨⟨Z735,Z4086,Z735,Z735⟩,Z1424,Z2239,Z3088⟩,⟨⟨Z926,(R (R Z4164 u63 63) u127 127),Z926,Z926⟩,Z1563,(R Z2434 u127 127),Z3412⟩⟩,⟨⟨⟨Z437,Z3721,Z437,Z437⟩,Z1168,(R Z1874 u5 5),(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨(R Z601 u5 5),Z4026,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1370,(R u57 Z2081 57),Z2819⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1481,(R Z2273 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨Z979,(R Z1613 u64 64),Z2480,Z3471⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3762,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1212 u72 72),(R u6 Z1914 6),Z2736⟩,⟨⟨(R u6 Z638 6),Z4049,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,Z2185,Z2893⟩,⟨⟨(R u65 Z834 65),Z4130,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1509,Z2332,Z3307⟩,⟨Z1034,(R u1 Z1650 1),(R u121 Z2516 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1727,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,Z1275,(R u71 Z1991 71),Z2781⟩,⟨⟨(R u7 Z704 7),Z4072,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2227,(R u121 Z2943 121)⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,Z1534,(R Z2408 u63 63),Z3372⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3666,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1132,(R (R Z1796 u67 67) u100 100),(R u52 Z2649 52)⟩,⟨⟨Z566,Z3879,Z566,Z566⟩,(R Z1321 u122 122),(R u36 Z2028 36),Z2801⟩,⟨⟨Z755,Z4091,Z755,Z755⟩,Z1428,(R u36 Z2243 36),(R Z3101 u122 122)⟩,⟨Z933,Z1572,(R Z2456 u64 64),Z3427⟩⟩,⟨⟨⟨Z448,Z3735,Z448,Z448⟩,Z1181,Z1881,(R u52 Z2665 52)⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,Z1374,(R Z2138 u58 58),Z2838⟩,⟨⟨(R u1 Z795 1),Z4118,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2283,Z3199⟩,⟨Z988,Z1625,(R Z2485 u110 110),Z3489⟩⟩,⟨⟨⟨Z478,Z3780,Z478,Z478⟩,(R u57 Z1223 57),Z1926,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R Z2194 u59 59),Z2901⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1514,Z2339,(R Z3313 u127 127)⟩,⟨Z1043,(R u65 Z1670 65),(R u121 Z2525 121),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3569,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1057,(R u65 Z1685 65),Z2537⟩,⟨⟨(R Z495 u3 3),Z3816,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1246 121),(R u70 Z1947 70),Z2754⟩,⟨⟨(R u70 Z676 70),Z4059,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2214,(R Z2910 u116 116)⟩,⟨⟨Z860,(R (R Z4139 u63 63) u127 127),Z860,Z860⟩,Z1520,Z2345,Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3615,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1746,(R u52 Z2597 52)⟩,⟨⟨(R Z526 u67 67),Z3862,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1294 u58 58),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u71 Z721 71),Z4077,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u36 Z2232 36),(R u121 Z3039 121)⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,Z1540,Z2415,Z3380⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3708,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R u52 (R u36 Z1818 36) 52),(R u52 Z2654 52)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R Z1347 u59 59),(R u57 Z2067 57),Z2806⟩,⟨⟨Z769,Z4096,Z769,Z769⟩,Z1462,Z2256,(R u57 Z3112 57)⟩,⟨(R Z947 u67 67),(R Z1586 u127 127),Z2467,Z3437⟩⟩,⟨⟨⟨Z457,Z3754,Z457,Z457⟩,Z1196,Z1890,Z2707⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,Z1379,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2857 u127 127)⟩,⟨⟨(R u1 Z811 1),Z4123,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z1002 u116 116),Z1636,(R u57 Z2496 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3575,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1069 6),Z1698,(R u52 Z2553 52)⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,(R u121 Z1255 121),(R u7 Z1965 7),Z2762⟩,⟨⟨(R u7 Z691 7),Z4063,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1404,(R Z2219 u105 105),(R u57 Z2925 57)⟩,⟨⟨Z872,Z4143,Z872,Z872⟩,Z1526,Z2382,Z3328⟩⟩,⟨⟨⟨Z368,Z3620,Z368,Z368⟩,Z1110,Z1760,(R Z2641 u116 116)⟩,⟨⟨Z550,Z3868,Z550,Z550⟩,Z1303,Z2005,Z2791⟩,⟨⟨(R u71 Z729 71),Z4082,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,Z2236,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z913,Z4160,Z913,Z913⟩,(R Z1560 u63 63),(R Z2431 u127 127),Z3386⟩⟩,⟨⟨⟨Z431,Z3716,Z431,Z431⟩,(R u71 Z1155 71),Z1860,(R u52 Z2658 52)⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,Z1360,(R u57 Z2076 57),Z2812⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,(R Z1478 u125 125),Z2265,Z3158⟩,⟨(R u52 Z970 52),(R Z1609 u64 64),Z2471,Z3445⟩⟩,⟨⟨⟨Z466,Z3759,Z466,Z466⟩,Z1204,(R Z1901 u69 69),Z2725⟩,⟨⟨(R Z628 u69 69),Z4045,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,(R (R Z2169 u110 110) u122 122),Z2887⟩,⟨⟨(R u65 Z828 65),Z4127,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,(R (R Z2328 u105 105) u125 125),Z3304⟩,⟨Z1019,Z1640,(R u57 Z2503 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3589,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),Z1710,Z2577⟩,⟨⟨Z512,Z3839,Z512,Z512⟩,(R u121 Z1261 121),(R u7 Z1978 7),Z2771⟩,⟨⟨(R u7 Z700 7),Z4069,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,Z2224,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z880,Z4147,Z880,Z880⟩,Z1531,Z2387,Z3337⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3656,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),Z1789,(R Z2645 u116 116)⟩,⟨⟨Z557,Z3876,Z557,Z557⟩,(R Z1318 u122 122),Z2019,Z2796⟩,⟨⟨Z739,Z4087,Z739,Z739⟩,Z1425,(R u36 Z2240 36),Z3097⟩,⟨⟨Z928,Z4165,Z928,Z928⟩,Z1565,Z2435,Z3415⟩⟩,⟨⟨⟨Z440,Z3722,Z440,Z440⟩,Z1172,(R Z1875 u5 5),(R u52 Z2662 52)⟩,⟨⟨(R Z602 u5 5),Z4027,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1371,(R u57 Z2083 57),Z2833⟩,⟨⟨(R Z786 u72 72),Z4115,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1482,(R Z2274 u100 100),(R Z3182 u64 64)⟩,⟨Z980,Z1617,(R Z2482 u110 110),Z3472⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3763,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1213 u72 72),(R u6 Z1918 6),Z2742⟩,⟨⟨(R u6 Z642 6),Z4050,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,(R Z2191 u59 59),Z2894⟩,⟨⟨(R u65 Z835 65),(R (R Z4131 u63 63) u127 127),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1510,Z2333,Z3308⟩,⟨Z1037,(R u1 Z1656 1),(R u121 Z2519 121),Z3542⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),Z1736,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z521 u67 67),Z3858,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1286,(R u71 Z1993 71),Z2782⟩,⟨⟨(R u7 Z706 7),Z4073,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R u36 Z2228 36),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,Z1535,Z2409,Z3373⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u36 Z1800 36),(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨Z568,Z3881,Z568,Z568⟩,Z1322,Z2045,Z2802⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,Z1450,Z2250,(R (R Z3102 u116 116) u122 122)⟩,⟨Z937,(R Z1582 u127 127),(R Z2458 u64 64),Z3428⟩⟩,⟨⟨⟨Z450,Z3737,Z450,Z450⟩,(R Z1186 u8 8),Z1883,(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨Z612,(R (R Z4031 u63 63) u127 127),Z612,Z612⟩,Z1375,(R Z2140 u58 58),Z2839⟩,⟨⟨(R u1 Z798 1),Z4119,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2297,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z998,Z1626,(R Z2487 u110 110),Z3491⟩⟩,⟨⟨⟨Z481,Z3787,Z481,Z481⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4055,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R Z2195 u59 59),Z2905⟩,⟨⟨Z847,Z4135,Z847,Z847⟩,Z1516,Z2340,(R Z3314 u127 127)⟩,⟨Z1045,(R u65 Z1673 65),(R u121 Z2528 121),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),(R Z1687 u105 105),Z2541⟩,⟨⟨(R Z496 u3 3),Z3817,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u121 Z1249 121),(R u70 Z1950 70),Z2755⟩,⟨⟨(R Z682 u110 110),Z4060,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1400,Z2215,(R Z2911 u116 116)⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,Z1522,Z2346,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3616,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R u36 Z1748 36),(R Z2620 u59 59)⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,(R Z1295 u58 58),(R u71 Z2002 71),Z2787⟩,⟨⟨(R u71 Z723 71),Z4079,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,Z2233,(R u121 Z3040 121)⟩,⟨⟨Z900,(R (R Z4157 u63 63) u127 127),Z900,Z900⟩,Z1545,Z2419,Z3382⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3710,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R u36 Z1821 36),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,Z1350,(R u57 Z2070 57),Z2807⟩,⟨⟨Z771,Z4097,Z771,Z771⟩,Z1468,Z2259,(R u57 Z3122 57)⟩,⟨(R Z950 u67 67),Z1587,Z2468,Z3439⟩⟩,⟨⟨⟨Z459,Z3756,Z459,Z459⟩,Z1198,Z1892,Z2710⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,Z1380,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z821 65),Z4124,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3301⟩,⟨(R Z1003 u116 116),Z1637,(R u57 Z2497 57),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3578,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1073 6),Z1701,(R Z2566 u58 58)⟩,⟨⟨Z506,Z3833,Z506,Z506⟩,(R u121 Z1257 121),(R u7 Z1967 7),Z2764⟩,⟨⟨(R u7 Z694 7),Z4064,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1405,(R Z2220 u105 105),(R u57 Z2926 57)⟩,⟨⟨Z873,Z4144,Z873,Z873⟩,Z1528,Z2383,Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3629,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),Z1763,(R Z2642 u116 116)⟩,⟨⟨Z551,Z3873,Z551,Z551⟩,Z1307,Z2011,Z2792⟩,⟨⟨(R u71 Z730 71),Z4083,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u36 Z2237 36),Z3084⟩,⟨⟨Z916,(R (R Z4161 u63 63) u127 127),Z916,Z916⟩,Z1561,(R Z2432 u127 127),Z3388⟩⟩,⟨⟨⟨Z433,Z3718,Z433,Z433⟩,(R u71 Z1156 71),Z1866,(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨Z596,Z4024,Z596,Z596⟩,Z1365,(R u57 Z2078 57),Z2813⟩,⟨⟨Z778,(R (R Z4101 u63 63) u127 127),Z778,Z778⟩,(R Z1479 u125 125),Z2268,(R (R Z3179 u58 58) u64 64)⟩,⟨Z972,(R Z1610 u64 64),Z2478,Z3446⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3760,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1207,(R u6 Z1909 6),Z2729⟩,⟨⟨Z633,(R (R Z4047 u63 63) u127 127),Z633,Z633⟩,Z1384,Z2170,Z2888⟩,⟨⟨(R u65 Z830 65),Z4128,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2330,Z3305⟩,⟨Z1022,(R u1 Z1647 1),(R u57 Z2505 57),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3591,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),(R Z1718 u2 2),Z2586⟩,⟨⟨Z513,Z3840,Z513,Z513⟩,Z1263,Z1979,Z2776⟩,⟨⟨(R u7 Z701 7),Z4070,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R u36 Z2225 36),(R u121 Z2936 121)⟩,⟨⟨Z882,Z4148,Z882,Z882⟩,Z1532,Z2389,Z3339⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3660,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R (R Z1794 u67 67) u100 100),Z2646⟩,⟨⟨Z559,Z3877,Z559,Z559⟩,(R Z1319 u122 122),(R u36 Z2022 36),Z2797⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,Z1426,(R u36 Z2241 36),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z929,(R (R Z4166 u63 63) u127 127),Z929,Z929⟩,Z1566,Z2436,Z3417⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3724,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1174,Z1879,(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨Z607,Z4028,Z607,Z607⟩,Z1372,Z2117,Z2835⟩,⟨⟨(R Z787 u72 72),Z4116,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1485,(R Z2275 u100 100),(R Z3183 u58 58)⟩,⟨Z982,Z1621,(R Z2483 u110 110),Z3473⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3764,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1216,(R u6 Z1924 6),Z2745⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,Z2192,Z2899⟩,⟨⟨(R u65 Z837 65),Z4132,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,Z2335,Z3309⟩,⟨Z1039,(R u1 Z1659 1),(R u121 Z2522 121),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3611,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R (R Z1741 u66 66) u100 100),(R Z2592 u122 122)⟩,⟨⟨(R Z522 u67 67),Z3859,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1291 u58 58),(R u71 Z1994 71),Z2783⟩,⟨⟨(R u71 Z714 71),Z4074,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2229,(R u121 Z3027 121)⟩,⟨⟨(R Z892 u66 66),(R (R Z4152 u63 63) u127 127),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1536,Z2410,Z3375⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3677,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),(R u52 (R u36 Z1802 36) 52),(R u52 Z2651 52)⟩,⟨⟨Z569,Z4015,Z569,Z569⟩,(R Z1344 u59 59),Z2051,Z2803⟩,⟨⟨(R Z760 u8 8),Z4093,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1451,Z2252,(R (R Z3104 u116 116) u122 122)⟩,⟨Z939,(R Z1583 u127 127),(R Z2460 u64 64),Z3432⟩⟩,⟨⟨⟨Z451,Z3742,Z451,Z451⟩,Z1190,Z1884,(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1376,(R Z2141 u58 58),Z2844⟩,⟨⟨(R u1 Z802 1),Z4120,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2299,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z999 u116 116),Z1628,Z2488,Z3495⟩⟩,⟨⟨⟨Z484,Z3789,Z484,Z484⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,Z2201,(R Z2906 u116 116)⟩,⟨⟨Z850,Z4136,Z850,Z850⟩,Z1517,Z2341,(R Z3315 u127 127)⟩,⟨Z1048,(R u65 Z1676 65),(R u121 Z2529 121),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),Z1693,Z2547⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,(R u121 Z1251 121),Z1958,Z2758⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1402,(R Z2217 u105 105),(R u57 Z2923 57)⟩,⟨⟨(R Z866 u2 2),Z4141,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1523,Z2348,Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3617,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R u36 Z1751 36),Z2636⟩,⟨⟨Z528,Z3864,Z528,Z528⟩,Z1297,(R u71 Z2003 71),Z2788⟩,⟨⟨(R u71 Z726 71),Z4080,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u36 Z2234 36),(R u121 Z3041 121)⟩,⟨⟨Z903,Z4158,Z903,Z903⟩,Z1546,Z2421,Z3384⟩⟩,⟨⟨⟨Z421,Z3713,Z421,Z421⟩,(R u71 Z1152 71),Z1852,(R u52 Z2656 52)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1354,(R u57 Z2072 57),Z2809⟩,⟨⟨Z772,Z4098,Z772,Z772⟩,(R Z1476 u125 125),Z2261,(R u57 Z3123 57)⟩,⟨Z951,Z1590,Z2469,Z3441⟩⟩,⟨⟨⟨Z460,Z3757,Z460,Z460⟩,Z1200,Z1895,Z2721⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,Z1381,(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨(R u65 Z824 65),Z4125,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R (R Z2326 u110 110) u125 125),Z3302⟩,⟨Z1004,Z1638,(R u57 Z2499 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3579,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1074 6),(R u36 Z1704 36),Z2573⟩,⟨⟨Z507,Z3835,Z507,Z507⟩,(R u121 Z1258 121),(R u7 Z1976 7),Z2767⟩,⟨⟨(R u7 Z695 7),Z4066,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R Z2222 u105 105),(R u57 Z2927 57)⟩,⟨⟨Z875,Z4145,Z875,Z875⟩,Z1529,Z2384,Z3333⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),Z1784,(R Z2643 u116 116)⟩,⟨⟨Z552,Z3874,Z552,Z552⟩,Z1312,Z2013,Z2793⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1422,(R u36 Z2238 36),Z3085⟩,⟨⟨(R Z921 u3 3),Z4163,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1562,(R Z2433 u127 127),Z3390⟩⟩,⟨⟨⟨Z434,Z3719,Z434,Z434⟩,Z1163,Z1869,(R u52 Z2660 52)⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1369,(R u57 Z2080 57),Z2818⟩,⟨⟨Z781,Z4113,Z781,Z781⟩,(R Z1480 u125 125),(R Z2271 u100 100),(R (R Z3180 u58 58) u64 64)⟩,⟨Z978,(R Z1612 u64 64),Z2479,Z3469⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3761,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1210 u72 72),(R u6 Z1912 6),Z2733⟩,⟨⟨(R u6 Z635 6),Z4048,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,Z2183,Z2889⟩,⟨⟨(R u65 Z832 65),Z4129,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1508,Z2331,Z3306⟩,⟨(R Z1027 u5 5),(R u1 Z1649 1),(R u57 Z2506 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1725,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z516,Z3841,Z516,Z516⟩,Z1269,(R u71 Z1988 71),Z2780⟩,⟨⟨(R u7 Z703 7),Z4071,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2226,(R u121 Z2938 121)⟩,⟨⟨Z884,Z4149,Z884,Z884⟩,Z1533,(R Z2406 u63 63),Z3341⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3661,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),(R (R Z1795 u67 67) u100 100),(R u52 Z2648 52)⟩,⟨⟨Z564,Z3878,Z564,Z564⟩,(R Z1320 u122 122),Z2025,Z2800⟩,⟨⟨Z749,(R (R Z4089 u63 63) u127 127),Z749,Z749⟩,Z1427,Z2242,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z931,(R (R Z4167 u63 63) u127 127),Z931,Z931⟩,Z1571,Z2437,Z3425⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3733,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1178,Z1880,(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,Z1373,Z2124,Z2836⟩,⟨⟨(R Z789 u72 72),Z4117,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1486,Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨Z983,Z1622,(R Z2484 u110 110),Z3488⟩⟩,⟨⟨⟨Z474,Z3778,Z474,Z474⟩,(R u57 Z1220 57),(R u6 Z1925 6),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4053,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R Z2193 u59 59),Z2900⟩,⟨⟨Z840,Z4133,Z840,Z840⟩,Z1513,Z2337,Z3310⟩,⟨Z1041,Z1661,(R u121 Z2523 121),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R (R Z1742 u66 66) u100 100),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z524 u67 67),Z3860,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1292 u58 58),(R u71 Z1997 71),Z2784⟩,⟨⟨(R u71 Z717 71),Z4075,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,Z2230,(R u121 Z3028 121)⟩,⟨⟨(R Z894 u66 66),Z4153,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1537,Z2412,Z3376⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3684,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u36 Z1803 36),(R u52 Z2652 52)⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,(R Z1345 u59 59),(R (R Z2059 u72 72) u100 100),Z2804⟩,⟨⟨Z766,Z4094,Z766,Z766⟩,Z1453,Z2253,(R u57 Z3110 57)⟩,⟨Z942,(R Z1584 u127 127),(R Z2461 u64 64),Z3433⟩⟩,⟨⟨⟨Z453,Z3746,Z453,Z453⟩,Z1193,Z1886,Z2700⟩,⟨⟨Z616,Z4033,Z616,Z616⟩,Z1377,(R Z2143 u58 58),Z2845⟩,⟨⟨(R u1 Z804 1),Z4121,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2301,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R Z1000 u116 116),Z1634,(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨Z490,Z3803,Z490,Z490⟩,(R u57 Z1229 57),(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4057,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,Z2202,(R Z2907 u116 116)⟩,⟨⟨Z854,Z4137,Z854,Z854⟩,Z1518,Z2342,Z3317⟩,⟨(R Z1051 u69 69),(R u65 Z1679 65),(R u121 Z2531 121),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
