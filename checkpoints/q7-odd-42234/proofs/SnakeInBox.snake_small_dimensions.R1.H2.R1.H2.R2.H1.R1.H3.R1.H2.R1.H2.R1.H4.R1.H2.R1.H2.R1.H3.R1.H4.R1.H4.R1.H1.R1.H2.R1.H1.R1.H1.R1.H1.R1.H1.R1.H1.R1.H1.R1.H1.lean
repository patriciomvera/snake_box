import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 15906349229) (lf 15101206735) (lf 131407411962027)) (node (node (lf 5838675991) (lf 138550948364346) (lf 5838675991) (lf 5838675991)) (lf 846777897163456660) (lf 136903762026649) (lf 811091)) (node (lf 1302559) (lf 851282596235411612) (lf 9298167940976408625308) (lf 3449251)) (node (lf 99517413531813) (lf 1663051) (lf 1859747) (lf 3309885))) (node (node (node (lf 13691617436) (lf 3441023) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 14295916691) (lf 15906726117)) (node (node (lf 101715094462613) (lf 136353669906516) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 122610379350219) (lf 2023639)) (node (lf 12819095707) (lf 139650795946142) (lf 140202833862875) (lf 3260687)) (node (lf 95668787273890) (lf 5436448843) (lf 13134568226422339960868) (lf 3473749))) (node (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 1531274456545656852) (lf 9298226494919463764140)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 11584834533905444192282) (lf 51133398294557) (lf 1711438235534327868)) (node (lf 123156108132504) (lf 1613893) (lf 9371954918371161194654) (lf 3277083)) (node (lf 58827831861283) (lf 15906513101) (lf 1108013066850189478) (lf 3342687))) (node (node (node (lf 10182981046451145187346) (lf 117659824472116) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608782372) (lf 1540282755446259734) (lf 16040943791)) (node (lf 2214830101) (lf 33539064504365) (lf 121510733455565) (lf 140204243271870)) (node (lf 1351717) (lf 1026937276964839618) (lf 1013431976714764448) (lf 3375413)) (node (lf 4094009387) (lf 100949364644900102929465414) (lf 136904835899561) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 87421443301523) (lf 1785946) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674166186006) (lf 1117012018962530456) (lf 2023651)) (node (lf 6375612447) (lf 4228341807) (lf 69825498701911) (lf 3383707)) (node (lf 810742502202319010) (lf 12175256455500821782594) (lf 57731139264581) (lf 3375433))) (node (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14698569923) (lf 139104127639781)) (node (node (lf 119309428007061) (lf 123159664394326) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 999920078253867210) (lf 206716776947768)) (node (lf 14966841503) (lf 6644342851) (lf 123710025162911) (lf 3195157)) (node (lf 89464347826474012186542088) (lf 5436448837) (lf 130307766132933) (lf 3408215))) (node (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 121510330671253) (lf 1648378493627121710)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 68725987057749) (lf 16980345020)) (node (lf 3422855203) (lf 55531042021443) (lf 53332690051153) (lf 3195173)) (node (lf 129204361732267) (lf 8707854109071898132676) (lf 8121032805) (lf 3490145))) (node (node (node (lf 117108525670547) (lf 128654940913716) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 9076798002144061571270) (lf 17114718383)) (node (lf 6241624093) (lf 68723570860061) (lf 139103053766813) (lf 70927023841401)) (node (lf 29140078370853) (lf 5839118407) (lf 7181475939) (lf 3506485)) (node (lf 7315234853) (lf 16040730831) (lf 61030211084363) (lf 3309935)))) (node (node (node (node (lf 145138219417609) (lf 3416479) (lf 145138219417609) (lf 145138219417609)) (lf 4228243495) (lf 6107619411) (lf 68726792478821)) (node (node (lf 86871620378770) (lf 2031736) (lf 86871620378770) (lf 86871620378770)) (lf 3825639449) (lf 52233044189211) (lf 1859763)) (node (lf 4228112407) (lf 69823216705567) (lf 69825364451415) (lf 3195149)) (node (lf 1026919682631073957) (lf 129206375243971) (lf 55531981545509) (lf 3244363))) (node (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 11879702701) (lf 51132995625029) (lf 139104127639725)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858360472) (lf 999919527894007962) (lf 136905708339384)) (node (lf 53328528777241) (lf 13624713411) (lf 140202699612375) (lf 3277079)) (node (lf 101716705222823) (lf 7315497029) (lf 1044961022799544484) (lf 3359067))) (node (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 972894631594852500) (lf 16040943791)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 68725718556749) (lf 70927023595583)) (node (lf 11208532131) (lf 55531042086981) (lf 12987084341976450596896) (lf 3309863)) (node (lf 102816082649251) (lf 6376005711) (lf 1908965) (lf 3375461))) (node (node (node (lf 117110136316053) (lf 1523770) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 123709622509781) (lf 16040730801)) (node (lf 14832345243) (lf 11658900734477227884572) (lf 139103322218701) (lf 3162371)) (node (lf 10773132750418941878306) (lf 14430101703) (lf 7181459491) (lf 3424567)) (node (lf 11611234469) (lf 14966972615) (lf 61030076801099) (lf 3424627)))) (node (node (node (node (lf 147339658756124) (lf 3539325) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 6107586579) (lf 68726792478765)) (node (node (lf 18143619768341) (lf 119860995244116) (lf 18143619768341) (lf 18143619768341)) (lf 8120639513) (lf 12765570287955625000986) (lf 2040055)) (node (lf 10805829783) (lf 140200551866527) (lf 69825364418591) (lf 3326221)) (node (lf 1324083581899038754) (lf 129207314768067) (lf 13134568226422340206660) (lf 3211601))) (node (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 1531274456545771588) (lf 16980484301)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051498) (lf 68725987057755) (lf 2072701)) (node (lf 123705863954585) (lf 14161600707) (lf 140202699579599) (lf 3522841)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 16577798311) (lf 3178845))) (node (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 47834326425623) (lf 17114718415)) (node (node (lf 2214830107) (lf 138555109113976) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 123709890978005) (lf 1720445434923302974)) (node (lf 11476983971) (lf 125908377247941) (lf 123709890961617) (lf 3309867)) (node (lf 837765199746654370) (lf 7449731147) (lf 1908905) (lf 3506533))) (node (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 123709622509721) (lf 1071986469257216176)) (node (lf 12684861589) (lf 139100906021037) (lf 9298167940976811344076) (lf 3227907)) (node (lf 125905424130211) (lf 7046995977) (lf 15369789635) (lf 3391803)) (node (lf 12685025453) (lf 1712209) (lf 13355938164705535279146) (lf 3252619))))) (node (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 15101206733) (lf 129207851638955)) (node (node (lf 5838659603) (lf 139650460008506) (lf 5838659603) (lf 5838659603)) (lf 4228276247) (lf 136904298930329) (lf 811059)) (node (lf 2214846491) (lf 1135011022429847708) (lf 1826911) (lf 3482023)) (node (lf 125905692598437) (lf 58829979623499) (lf 15772442819) (lf 3350935))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 16040452267) (lf 14698602707) (lf 16980484331)) (node (node (lf 119309428007063) (lf 138552693194836) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 122610379350171) (lf 2039929)) (node (lf 14966579355) (lf 1144019321196232862) (lf 123710025195679) (lf 3293455)) (node (lf 1384489) (lf 5167996997) (lf 128108474425541) (lf 3490133))) (node (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 483379) (lf 121510599237829) (lf 1957999)) (node (node (lf 120407194837147) (lf 128657893703776) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 68725718605901) (lf 1711436585126035516)) (node (lf 123156108116120) (lf 5704818755) (lf 9371954918370892693662) (lf 3178785)) (node (lf 10994520702001000833058) (lf 14832738501) (lf 1108016365787725990) (lf 3375457))) (node (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 122610110881991) (lf 140203773485263)) (node (lf 4093911069) (lf 33539064504349) (lf 139103053766869) (lf 140204243140798)) (node (lf 29139809902627) (lf 125358554316997) (lf 1013431976714698912) (lf 3391797)) (node (lf 7315234859) (lf 14027448523) (lf 16712016041) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 118207768879251) (lf 1835104) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103722518) (lf 1117015867454570648) (lf 2023635)) (node (lf 2080595991) (lf 4228341791) (lf 53332690001951) (lf 3178761)) (node (lf 1026915284316102818) (lf 12175328513094859710530) (lf 57731139264549) (lf 3408201))) (node (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14698569875) (lf 130307900350669)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716906541208) (lf 999920078253867162) (lf 206716307046456)) (node (lf 8191210140627843104918) (lf 5033746499) (lf 140202833862863) (lf 3227925)) (node (lf 89464347826477860678565896) (lf 6241787981) (lf 128108474179749) (lf 3424599))) (node (node (node (lf 14161207443) (lf 117659019165736) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 990910679573217476) (lf 1958123)) (node (node (lf 102815008776339) (lf 128658162139236) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 53332555767837) (lf 139104060407996)) (node (lf 6644080675) (lf 5704884293) (lf 12987084341976450695248) (lf 3227941)) (node (lf 102815948431523) (lf 1695823) (lf 66527500738601) (lf 3514795))) (node (node (node (lf 117110136283283) (lf 136351522422836) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447603) (lf 9076798002144061571222) (lf 16040960209)) (node (lf 10805813403) (lf 68723570810925) (lf 123709890928845) (lf 70927023841377)) (node (lf 55528357437477) (lf 1468220762757849154) (lf 6778806339) (lf 3522869)) (node (lf 7315365933) (lf 13893198023) (lf 61030211084331) (lf 3482023)))) (node (node (node (node (lf 1245321) (lf 3441021) (lf 1245321) (lf 1245321)) (lf 7449468967) (lf 5839151171) (lf 59930565189709)) (node (node (lf 117657945956498) (lf 2064508) (lf 117657945956498) (lf 117657945956498)) (lf 8120639541) (lf 51133398278219) (lf 1728691)) (node (lf 6375596055) (lf 8523341871) (lf 52232909938719) (lf 3244301)) (node (lf 1368103) (lf 129207314784459) (lf 59930430971973) (lf 3342667))) (node (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 51132995624981) (lf 16980484325)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 1810525) (lf 136905708208312)) (node (lf 1297054836638056472) (lf 14161584323) (lf 122610245099679) (lf 3293463)) (node (lf 101716705222821) (lf 7315628109) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 29138736029715) (lf 128654135607336) (lf 29138736029715) (lf 29138736029715)) (lf 12550824099) (lf 990909030104334484) (lf 2089199)) (node (node (lf 837756402579759250) (lf 136355146301546) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 68725718556701) (lf 69826438225983)) (node (lf 11476967587) (lf 117111747289283) (lf 12987084341976316379168) (lf 3457321)) (node (lf 129204361715875) (lf 7449747535) (lf 16712016101) (lf 3391845))) (node (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 136903762043093) (lf 15906709681)) (node (lf 10805813397) (lf 103916399665325) (lf 139103322218653) (lf 3187075)) (node (lf 10773348923201055662114) (lf 117661570228418) (lf 13060772240729089523746) (lf 3506487)) (node (lf 12684992683) (lf 16040714439) (lf 61030076801067) (lf 3473779)))) (node (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 14430150867) (lf 68726792429645)) (node (node (lf 10330428900450345598996) (lf 123159530176596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638497305) (lf 12765570287955624935450) (lf 16712130775)) (node (lf 12819112095) (lf 105015844126878) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 11342766243) (lf 981897982156300482) (lf 13134568226422340206628) (lf 3375445))) (node (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (lf 434227) (lf 1531274456545771540) (lf 16980484269)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051482) (lf 53332555816989) (lf 68726792364093)) (node (lf 123705863938201) (lf 14161633475) (lf 140202699579551) (lf 3162395)) (node (lf 1400875) (lf 15906480331) (lf 1108016365787955398) (lf 3277149))) (node (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 1540282755446358086) (lf 17114718383)) (node (node (lf 1946378261) (lf 139654620758136) (lf 1946378261) (lf 1946378261)) (lf 846779546229620890) (lf 123709890977997) (lf 1720444884026638398)) (node (lf 12013854883) (lf 116561924366530) (lf 123709890961569) (lf 3522861)) (node (lf 1053937981860438178) (lf 6375989319) (lf 16712016041) (lf 3539301))) (node (node (node (lf 1677910035) (lf 125356808634426) (lf 1677910035) (lf 1677910035)) (lf 846777897163571348) (lf 136903762043033) (lf 130857723101360)) (node (lf 14832345237) (lf 139100906021021) (lf 8265136760400524181660) (lf 3326211)) (node (lf 99517413499043) (lf 1477237857751449668) (lf 15369789603) (lf 3440955)) (node (lf 15906250925) (lf 6510223439) (lf 13355929156955920744490) (lf 3375481))))) (node (node (node (node (node (lf 141841429446674) (lf 3506553) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 123159329751244) (lf 1071986469458690250)) (node (node (lf 5838725143) (lf 1736788) (lf 5838725143) (lf 5838725143)) (lf 1396149973103820838) (lf 1117015867454570708) (lf 679987)) (node (lf 2214846487) (lf 1135011022027194524) (lf 53332690034775) (lf 3514795)) (node (lf 125906229469349) (lf 58829979639883) (lf 15772442787) (lf 3547567))) (node (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (lf 12819226791) (lf 14430134467) (lf 15906726093)) (node (node (lf 119307817394325) (lf 139652204838996) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 121510733373595) (lf 206716776947816)) (node (lf 12819095703) (lf 1597507) (lf 123710025162959) (lf 3326223)) (node (lf 22542605918217) (lf 6241755211) (lf 130307497681093) (lf 3539285))) (node (node (node (lf 12013707411) (lf 102265856147496) (lf 12013707411) (lf 12013707411)) (lf 417827) (lf 121510599237781) (lf 69826438324303)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 68725718605853) (lf 16980476124)) (node (lf 1335331) (lf 6778560579) (lf 9371950412022486253726) (lf 3211553)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 1108016365385072806) (lf 3408225))) (node (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 135804653084887) (lf 140203773485231)) (node (lf 4093878293) (lf 68723570860085) (lf 121510733455517) (lf 140203706269886)) (node (lf 55528088969251) (lf 1630279) (lf 1013430876934635680) (lf 3424565)) (node (lf 4094042157) (lf 14027448519) (lf 1925227) (lf 3162479)))) (node (node (node (node (lf 13020446866) (lf 3375485) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 118208171548823) (lf 1867876) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 1117015867454554264) (lf 2023603)) (node (lf 4228112411) (lf 8523341883) (lf 69825498701903) (lf 3211529)) (node (lf 1026919682362613922) (lf 120410416455883) (lf 59930162520133) (lf 3457353))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 26941189365801) (lf 8043744303020015894674) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 128657222615126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351858458792) (lf 999920078253801626) (lf 1693423836756508728)) (node (lf 1318945) (lf 6644392003) (lf 140202833862815) (lf 3277077)) (node (lf 97318121824421) (lf 7315529805) (lf 1062977070778040516) (lf 3490135))) (node (node (node (lf 12013756563) (lf 119858042454056) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 8117540287063797563540) (lf 17114718443)) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276715) (lf 68725987057741) (lf 139104060407996)) (node (lf 2886000675) (lf 6778626117) (lf 12987084341976450695200) (lf 3309861)) (node (lf 129204227498147) (lf 5436465227) (lf 7047258153) (lf 3260771))) (node (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740197) (lf 9076770979996205891734) (lf 16040960177)) (node (lf 10537361557) (lf 68723570810909) (lf 139103322218709) (lf 70927023808609)) (node (lf 55528894308389) (lf 13893165251) (lf 6778806307) (lf 3359031)) (node (lf 90673421238059478307651620) (lf 14966972619) (lf 59930565173323) (lf 3359091)))) (node (node (node (node (lf 1376393) (lf 3473789) (lf 1376393) (lf 1376393)) (lf 7449600047) (lf 5839151123) (lf 59930565189677)) (node (node (lf 117658348609682) (lf 2080894) (lf 117658348609682) (lf 117658348609682)) (lf 3825541145) (lf 51133398278171) (lf 135255098540210)) (node (lf 6375858207) (lf 8523341855) (lf 69825364451407) (lf 3260685)) (node (lf 2751782947) (lf 129206509461699) (lf 59930430971941) (lf 3457359))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 46734814781461) (lf 15906676941)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 53332555817045) (lf 1121531562716496056)) (node (lf 1297089471455674396) (lf 15235326147) (lf 140202699612367) (lf 3424537)) (node (lf 8560081976655523119240) (lf 14027432139) (lf 1062977070777794724) (lf 3440987))) (node (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 990910679573102740) (lf 1958095)) (node (node (lf 981871590655615122) (lf 138554169589866) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 105180088500219139439820828) (lf 1720445434923434078)) (node (lf 12013838499) (lf 125907840311491) (lf 123710025212113) (lf 3162411)) (node (lf 129205167055019) (lf 5302214727) (lf 15638241449) (lf 3424613))) (node (node (node (lf 810733705035423890) (lf 117660227125306) (lf 810733705035423890) (lf 810733705035423890)) (lf 101716973625493) (lf 119311441764505) (lf 130857723298000)) (node (lf 12684894365) (lf 103916399665309) (lf 139103053717709) (lf 3195139)) (node (lf 10773348927599370608674) (lf 5436399685) (lf 1876195) (lf 3522871)) (node (lf 15906218155) (lf 16040845519) (lf 13355938164705535475786) (lf 3506547)))) (node (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 14698586323) (lf 68726792429613)) (node (node (lf 10330428896601853558792) (lf 125358553464916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119913) (lf 12765561280206010400794) (lf 2089207)) (node (lf 14966595743) (lf 139650796044462) (lf 123710025195735) (lf 3211535)) (node (lf 11745435815) (lf 1053955576194228418) (lf 13134550210374361710628) (lf 3391829))) (node (node (node (lf 5570224147) (lf 136349643374616) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 138553095848026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455803985946) (lf 51133398294605) (lf 1711438235534458972)) (node (lf 88521290514584) (lf 15235375299) (lf 9371954918371161194702) (lf 3195163)) (node (lf 58827831877675) (lf 14027432133) (lf 1108016365787955366) (lf 3342685))) (node (node (node (lf 46732801187861) (lf 1474612) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 1540282755446358038) (lf 17114718443)) (node (node (lf 4093878299) (lf 139654889193596) (lf 4093878299) (lf 4093878299)) (lf 855786745484361882) (lf 139103322218715) (lf 140203773386943)) (node (lf 15235113123) (lf 125358017388738) (lf 1013431976714764496) (lf 3211569)) (node (lf 1417261) (lf 7449731143) (lf 16712016101) (lf 3391851))) (node (node (node (lf 2080579607) (lf 128655343566906) (lf 2080579607) (lf 2080579607)) (lf 828761849185206420) (lf 136904298930389) (lf 130857454665904)) (node (lf 14832607389) (lf 139100905971885) (lf 9298167940976811344028) (lf 3350935)) (node (lf 125905692565667) (lf 1477237857080344584) (lf 1925347) (lf 3522875)) (node (lf 12684992677) (lf 6510223437) (lf 13355938164155175485482) (lf 3408249))))) (node (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 1728595) (lf 1071986469458690218)) (node (node (lf 10256777031044749778962) (lf 1753174) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1396149973103820822) (lf 1008925627905638552) (lf 203416228479026)) (node (lf 4228128799) (lf 1564735) (lf 69825498701915) (lf 3547567)) (node (lf 125906229502117) (lf 58829979607107) (lf 1876069) (lf 3162439))) (node (node (node (lf 148439304618014) (lf 3539327) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 14430134419) (lf 15906726061)) (node (node (lf 119307280490633) (lf 119861129461846) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280857) (lf 120410684874907) (lf 1693423836756508728)) (node (lf 14966579351) (lf 5033730115) (lf 140202833862871) (lf 3178773)) (node (lf 89464347826477860678582308) (lf 7315497035) (lf 125909316706469) (lf 3359063))) (node (node (node (lf 10403111059) (lf 1376296) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 53332555767885) (lf 16980476092)) (node (lf 2885984291) (lf 55530505150531) (lf 1843297) (lf 3277089)) (node (lf 102816082665643) (lf 15906611405) (lf 1908841) (lf 3440993))) (node (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 122609976533143) (lf 17114718415)) (node (lf 6241361941) (lf 68723570860077) (lf 139103053766861) (lf 1148553160883421374)) (node (lf 55528894275619) (lf 5839052867) (lf 1859683) (lf 3473717)) (node (lf 4094009381) (lf 14966989007) (lf 61030211084387) (lf 3285391)))) (node (node (node (node (lf 2751668233) (lf 3391869) (lf 2751668233) (lf 2751668233)) (lf 7449468971) (lf 5704933395) (lf 1941613)) (node (node (lf 118208171532435) (lf 1917034) (lf 118208171532435) (lf 118208171532435)) (lf 3825639465) (lf 1794139) (lf 1859795)) (node (lf 6375596059) (lf 69823216705583) (lf 69825498701855) (lf 3178765)) (node (lf 1026919682631049378) (lf 120410282221763) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 167129056133164) (lf 1744981) (lf 139104127639757)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858458776) (lf 990912328639266970) (lf 136905708339416)) (node (lf 53328528793625) (lf 13356277955) (lf 122610245099727) (lf 3227927)) (node (lf 101716168335525) (lf 6241755205) (lf 1062977070778040484) (lf 3539287))) (node (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 990910679573217428) (lf 16040943823)) (node (node (lf 120409073901723) (lf 138553766936676) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 68725987057693) (lf 2089087)) (node (lf 6644129827) (lf 6778691653) (lf 106390194929471084095471648) (lf 3211559)) (node (lf 129205167038635) (lf 5436465223) (lf 8121032745) (lf 3342691))) (node (node (node (lf 117108525703317) (lf 139650057355316) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 9076798001593970114710) (lf 16040927409)) (node (lf 12684861595) (lf 11658617006051033448476) (lf 123709890928797) (lf 70926889590881)) (node (lf 55528894341157) (lf 14430036163) (lf 7181459523) (lf 3408183)) (node (lf 11879686315) (lf 16040714443) (lf 59930565173291) (lf 3391859)))) (node (node (node (node (lf 630829) (lf 3506557) (lf 630829) (lf 630829)) (lf 11879702699) (lf 6107586627) (lf 68726792478797)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 8120639529) (lf 12765570287955625001034) (lf 17114800375)) (node (lf 10805829787) (lf 140200551866543) (lf 69825364418639) (lf 3293453)) (node (lf 3154452519) (lf 129207314800843) (lf 57731139018789) (lf 3178833))) (node (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 97318457409704) (lf 51132995510293) (lf 15906676909)) (node (node (lf 50031738724379) (lf 125358956118106) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115739) (lf 53332555817037) (lf 136904768684216)) (node (lf 88521357631641) (lf 13624729795) (lf 140202699612319) (lf 3490073)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 16577847529) (lf 3490139))) (node (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 837768498751226002) (lf 1761367) (lf 1958063)) (node (node (lf 1286173) (lf 139653681234026) (lf 1286173) (lf 1286173)) (lf 855787295844221082) (lf 105181121531399715726917660) (lf 1720445434923434046)) (node (lf 15235063971) (lf 125908377182403) (lf 123710025179345) (lf 3195179)) (node (lf 129205167022243) (lf 6375989323) (lf 2040041) (lf 3457381))) (node (node (node (lf 954848893111279762) (lf 119859250413626) (lf 954848893111279762) (lf 954848893111279762)) (lf 103915996881045) (lf 136904298930391) (lf 130857723297968)) (node (lf 14832378013) (lf 139100906021045) (lf 139103053717661) (lf 3219847)) (node (lf 99517145063587) (lf 4765294601) (lf 15772459235) (lf 3359035)) (node (lf 11879686309) (lf 8781650092566125297862) (lf 13355938164705535475754) (lf 3539315)))) (node (node (node (node (lf 1679533) (lf 3408255) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 14295916739) (lf 13429720636300764741676)) (node (node (lf 10330428900450345598984) (lf 128657088397396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119897) (lf 12765570287405265141786) (lf 17114783959)) (node (lf 10671579287) (lf 139650796044446) (lf 123710025195727) (lf 3244303)) (node (lf 11745419427) (lf 1679437) (lf 13134568224772871192612) (lf 3424597))) (node (node (node (lf 5570256915) (lf 138548666662936) (lf 5570256915) (lf 5570256915)) (lf 3557187619) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 10404368998033204142098) (lf 139652607492186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584825526706189451290) (lf 68725718605909) (lf 1711438235534458940)) (node (lf 123156108132508) (lf 8338874188302428700867) (lf 8265145767599913156766) (lf 3244315)) (node (lf 58827831894059) (lf 14832771277) (lf 1071984269831225510) (lf 3318163))) (node (node (node (lf 10182836931263069331474) (lf 116560312827956) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 29140480991253) (lf 1540278906820018198) (lf 16040943823)) (node (lf 6241361947) (lf 1548349) (lf 123709890977949) (lf 140204243271902)) (node (lf 8338730055520019054755) (lf 125358554259650) (lf 8302034753247350751392) (lf 3309873)) (node (lf 3020251173) (lf 7449862223) (lf 15638241449) (lf 3457387))) (node (node (node (lf 47830836387863) (lf 136351925076026) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 123709622493337) (lf 129757943038128)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 9298167940976811278492) (lf 3416479)) (node (lf 125906229436579) (lf 1477237857751433224) (lf 1859779) (lf 3277117)) (node (lf 15906218149) (lf 1513262256791076940) (lf 130307900137643) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24f61a7893d0b32245c3f94a898012002c544433b895612b419d839c947b03bc2574a19943228f43d3471b90121c6a54fc33107392a7607c863095371a1c51e845a8fcb20243f24a99847a09823ebc4390fae167254bc6970d5d2a5630886bc9527192c2dd479f90021e7a548c65d0dbd2a3e34c86ae8fab20043ea473590021cd2546c7e90d792a2e071854c8eeb1e143ba4a7d902229f2543c6ed150d25964b286d49513095c34a4a8793d21b52542c69913192a0e0cd85bc9503264c353478d8fd61e341be4a7f849a1f0253ec80f0d7929ee1b2845a94f31a9453bc9df087129d634f846894e7106c2344a718aea06144b7c5d50b611e8e3d1896f04c529be1a084388f3b1a7c36f47538ea61e72536ca41050d29ae003800b085929a62b4859a92ef1a744bb471f8e3e009a533c9930d4929962e885ac94c7104428287a694c3009c39087e70e8e04ca3e4c7cb0f9128ae00480d11455297e34f846a94bb183c2d74a5b85ca1b024c7c69b131d296612682d694af01c40594a5593a61b02529c9d30da9294618386e0949f01ac13f4a4d855a01c415846018c020b724edc47b13b5292e02d8264949320843b8c8010ee1291e4128705087129162be8604948718cc2d74a418f5a1f2c3b94a3f8152028c0274a3d8f5220443f74a39854228e251dc9cf0ff528e62e786aa8f4f020422e47098f36020438487a708b928de2048438946b0a943584a33881210ea518c9ed0b3528be48f859a91cf1a1c47386aa945b13743644a2b873a12c24b0c69f12c128a628486d4944f1024264843b137e1b0a474c8e90fa92896259845294470d342cc4a2188261bc250fc6110d7d2876206840f11ed184e2b4861306a2166250dc5d70d612866121868686ef117c1bb809c8deb202c37a48fb91f6009a50bc08108bd285611d8286942717f42fb83a70711267602d899c8e1f1c3c00c4a118812283e02d843a941b17241a7859892e71ff435246f392e61662378c6f30de11ffe402870508751fa640987018e021ffc354438780b6098a0e0c0270c921c8c3df87e8837b06f40e08499092e02dc05d8387070623da3c7c8090f1d282e19883b706c1282620e84aa940f1b243638a0589ee18c2501c049012128061e083bd0b5927fe32b819f0b7927f6491839a8ec70dc43b149fb878e0084279864093f31a84005836f13ef16ec4fac5c113e7195c0d049f187860d824f7c6570cf924762e688d0920b15d42d8476b89d224123a9c91d0d551c0e0d487530e062572383c76b0e0e1a9a4f6c91f0d4927ae119867c93d320844f3c9ab0d4927963f5878c8ec719542dd46ff8dfe1d8a4f1c5d90b7927860c9828493bf25b43fe49dd83fa00824edc2a70d65276615386b093af1c243d3845a93ab1af44e9c9631019274632689248f5720043d549cf903a1e9a4e6c1850bbe16ba403c63b05fa1b1a3e0c5770d290f4e0c285df0aee18842d743d187a20f4a383c707100d1c963e086fd804e1bf439249cb85ca0aea4e4c6910c0d271e11d8264938b034416e49c38c6a00824e0c9630fa118c631c8630937f23a43cf49bd8a121b624ddc3f30cf926e629c8920936f089401749b5897215324d9c6ed0a1a15441e9c3d30da926c64088762935f178c35847d390221f4a39bc7cb0e6d26b634d893a93571c043ff473b90121cea4d4c1290641269e36c83df0dad269601380bf0e3a1cf6405873c9347259436c49a188b60f7436a481b8e12206c36c499f85ee0b5a4cec4090879266e3818752933318fc01049978ca61b824cac6c113271ff44c8c811101d263e23986b2931b175c357498b8eda1d824b5c5e312d5262637685070db1261e281846a930b14cc237498385ee1b1a4c0c6430b791bfe37f897f8ffa1aa24bec399096125ee383876a92f311dc35749778ca61b7a4bac7fd10221d8c13247058e0a1e8a4b9c43d0faf1f5c3f587a092e31e8c4b7c7cb0ed11e2e3c5896d90221e724b5c2a50d6925a648b876692cf1a6c35749658ff6258e40e881a92c314c4237495f89721b024aec8030d59256e3c687eb1005256640d870912af1fec354495585721dde384877692a718cc36349518ba61aba4a7c6290d8d253622d86db12971eac40088209293200c35549478ff61aaa4a2c91d0ec5250e11e82e504c1250637486a6927f0d3c2ce493d88161a1a491c3b9124524ee20d847308d524e62d885af078a18dc01049378b6216bc1e2835a926b0fcc49349338cd20fcc017493183ae1832497c19b0bb61702496c64b0c1924ae34c869492531ba436b45f58ad218442fa4927845200ba492c6970dbd248e1dd86c49243196436f491f8fa6247640887fc91db23b4002491b8d3e0c6429d86e69233034425549178e061f5a48ac081050d244e1a78438920f241c3d349118c461812487c2d70d1a1b82486c69d121715f434a49098d121812483c7090f3523d6002816f11e92416273802092070bec31749018c0e183410088ff8776008247ec64d0c0d23ee38e86f780321bdc38846f18de2001247cc5830732182a47bc00511eb006437888090e1d23ce14287fb0edb20743b646318c760082317c6310c5e0082478c3970a6a12a2477c30d0dad23b601386f510161c72475c71d004d23a6380881291cf1fb440e87fa91cb0cd4198860491c7066c2e048e1830a16c246fc29310b9) (q (ReplayFast.packedGroup 6 0x1c7a5aecb4116ba102c5b0884f16ca21625b4c92f16cf1ecc40f4b6182da102c5a08b6716aa23244638b5b16bf08f43e9896d13621ecc2b5856d0d322d8414686b10b8e0d3c5af4b61847a099454c805d00ae0b7c17086f90d921c4c2598b5696ab102c25a8b610f521f1422e854b0a9a0414147816d08162da42b5856d12261e6c3d2878512f6126424b8a99016e02ec1d08b5496d305b4205823d0eb61e5434387b50e0a25ec24c849714662a6405b83a100b60b843a3c1330df61d1a5b0c4b508162d825b3c40b116622a45b2c4b516c72d6c5b0c96d12252d765a088bf116a2134453828f16b92d7e2d084390c1e12cc3624b5d881205b45ac8b5b903e24ba5acc23d12da26c43d98265153215ac2b6805d00ae0b84378870f098e2d5e1a8843896a70e2c5a5c6f90f212a1e5808a86965f218c2828860950f2d0454388a1118a233445d887f115e21ac25a840b047a2cbc410881f104a1e7c3ad87b10f922d4c5194a87966a2d045ab887910e6211443d885b10ee21d42e584b508161a9454387fd0ff620144b687b1139e258c3e48a330932125c22e86d90a96017402b8b4a96af2cd45a08b48966b2d0446d88d11192216444188b3166a229445f886f02da104435284b5053a08f43fe8a7912da26c43d887b306a20d2421d8261093215b401a80db16ab0b8447b4b538ad615b45a8c4990a9a00d406d805b169f1bc405c874302652d3620584b50a9615341e887150e8e04cc06c80e1093210ec3cf87b49697042c05e83cd042a23b639e88ea8e5312d43fe880512da1ec43d987c90876126424b856b0ada152c01a83cd11d90f7614e885f10ca219c43185cb096a102c3528a870ffa1fec402896d0f62273c4b187c909321b6405c830f10be21944318861096a102c22d843b0a9a126422e83dd01c200d404c88eb0e52017a4d9c54d1366131c47d4b49925e20844d58b478d522d1614b829310852d065a08b43116a14444544b438a0e14244534b41919222cc28288be967f090c1424b3d8392182259dc8c5097222ea29cc5390a7600ba59cc1d715a511860408460966f0a6414b8828966b23442e588589667088c113815e9663067c2e24b2f90fe24bc46d4b2d83ae2c1c3034b2b960e1812594c02d07da2c9e30687e703b12c964978870963f2c7c591c8d70c222342590c12301a52c7e46b89f911a128a6308859893f315a42cc492f861a1b6240ec0290a8515062c2824f0d2914f62a0802b0a79204620f85830d29202e0938094901315fc2dd480184f60a04127818a8fe7230425c88b68f9b1f343f986bc8ff31fdc27f844a8fef114407d844a8feb094421086948fe71afc17288650972218a3f8c1ef0c0d1fb600382510fd9116622c82888f9f054c3e747ef82da250a3f6c06b0fd709f413d81fd03151f363e686bc8fcf18140fa860c8f9f07c40c447cd90f212e443b47cb8afe27e23dfc6eb14511e0e34c892e80331e0c00c40058f060012013c7bf004d1cce3df87328e331f9c38c47158fce1c5237dc7e70df51be63fc86f88e971fe43a5472f8ff21cba395c7f90e551d5e40587568e93202c3a4472990161ca23aac8090ea91d6e400875a8f6720443f747b190221eca3bcc8110ef11c8e40e87228f0b20743d841ed8f0a07b23bec7850ef91ce63c287388f6f1f2c3db47ad8f961eb21f0c7eb07c11a1e3fb86868f2b1fd4343475b8fe21a1a391c7ed0d0d1c863f986868ae71f3c2b947198f9a15ca1f0c79507c107b63ad81ec804f1c8c01347158e42009a00cc71900311c4e38980188df71c5400c40058df6001237cc6f9000924c62c28930963b15a449e4b1b8d522312515c42b1455265e34e8996933f09344cf49ff8b0227fa58cc57d125924be2c0892e863f1a6c18f4a9f876e2a7a58bc0fd0a022c5600f830496270e5c2544b1186e21712587c3f507ce19f21f4c67707d219fa586c65f0c092bee14889148fbf1fac3ef480f901e1aa23b1c6a10ec51d9640087648fbb1a8434a471d90221f72388caff0c8a009c38e880b0e222bec30c86170031203e40787fc9617048c16b4b098822225a583c6250c4e0082582c1cf05a91c6e38d8026960707d40ed4b018d3a1b8a57fc4cf15fb0bb43604afb8d7e1af417682eb099a006257cc21504260a1257bc31515eb143c36c4af381ce098a38bc0190f7e1c5a578c51115df104422d4aed8d021662575c4b911312ba633b83c10cf92b9e34b86b095cb26443d446f58dea00124e4c9c905a92b8e028826295c3056c0ac82d495bf12e435e4add810220c2407c811101e1afa56dc1f105a92a1e2838a8695b31a6c35a4ad785be1afa56ac41111312b4e16e82d501de24024e1c63713851e1e404878695a3090c18682ba959f107427186c914122b362548201127703bc4918020863f0494094893a863b0c7c014831c9517204c3e384cf15161b02565c3150a321b62564c37307ca0fcc33c4ac7928a0982562c4f709ea0082561c4f109e60082560c01d003e0c0255fc3c108092af62f18a348fdf1fbc3434abb8bba223255cc1790b5d1e2e21c878b06f92ade34d89b90ca625dc54285d70dc214ec23189b70b852ad632d8ab3862e1b82558c2330cb619f2557c22503412ab64448aa911092aae43988771553102c4894aa782da0d3c3eb4aa58bba16d2551c1f906012a8620d8473089d) (ReplayFast.packedGroup 6 0x17402d843305c204cc37b83fd0aa50e1614e86a90ffa26c43e986a3047a05b42e58a870707099434084350b390cb65b8884680fb01f445188bd11b2141c497869b0a0e12d4205823d1042207c412879f0eb61ec43e48a0f092e126441f80b7017602e423d854f12a2233a03ec07d172224ba0f6c69b03d908b618786d70c86191c5c388b883db11ec4a841bd869e110203ec8250f92207c3d888210f3e08f4159807d114222ec20584b50a0e1d6c5078499092e159c05b80bb01720e042a788cd037a234c5c386290d8e1b1430580fd03e6088c27d81d90786054c2d941bd865a207c3d88827037a15c41c183850bda1bd4378870f11d60b840b4822d03d9153e19685690ada1bd400287450f2604cc2a783a1079a0e2a03ecb9100f90f861a5870e80fb01f4444429b881a103c378407d8d3620843cf8b6500fa0f8420584b5141e2e4c23d883b053620e21f0c89d113e0a6e2ee8b8880fb1a6c5c9847b00fa0a3414d8b850d6101f6410879f103e08f45c788250f921ec403e840b096a1d6c24c8a0f0a9a15c405b80bb169d01f6410823d103e2e3c3b88823113a20c403e875b0ace15c42e983e080fb20843b88823047a10642ba85d3061a0a1c03e8b3e97272aec3574b858ba620e25b2c69b10421e7c5b2828d05361acc23d883116bf102c5af4b6582da20843b28a9905be2e142e68b64970b20843cf8681150a11ec5c24b6590421f545c9859a87ab222c1ea885c931b106437c43d5912a0f541ba8847131a22345c8829d0b962d925c9c60f0d8d2d965b286a692cf11cc4b3498d912211cc34d898c87ab222c1ea88951723141c4444b8f8ade105c3d94b738266154a1eac3d511292dae1fc867a969311d4225496592ca1a9a1eac3d506ea2d24436885716e2236225bc4b716a30ff42a54b49969220844d58b4711212d262e886d50c861a842ba85bb06e22c6c5a44b4d8b6216b40ff8188969318cc33a4b1b94021012555c2e102d209821eac37508e61a6c4a8437596820f545a48375114622f446388b116d623721bacb4116a20dd446d88c910b222cc45288bf155621ba1bacb5116820dd444b88af1096229c43088a9081612d414e86a90ffa1fec402896d0f62258c3e4843b09321b6402d80b916990dd65a88b4106ea210c435892f104226ac14b86a886eb2d045a88b7306ea213c462829d16ca2c6a5b9cb7310990dd64978411104220943cf87ab13561f2422d8b8f0d520a741ba884893af275c3fd4b8f91420dd625a8374970f15dc31486050d8a1b1c4918b8696a322545a08b8f112e229c43088a9081608f425a85dd171222b44978821103e20943cf875b0f621f2421d856f0ae22d425c7c5dd171d2dae20484b516d624ba5c7cb41111210442ba86990d6224bc41087710f56116c1b285c103260a345c6c30d167d2e2e21e8265068205844824b898aee18a436286c70b5a0f0c5c3c0fd09f52e164178b7d11092e0e0d0800b02a224da5c0c94b0da92df602d84b508752d261ea8b7d1691065e2ee85ae80fb01f40c98195032d0f861868287050a01f403d8193032f065c37c85bd0b821c7c3218365070a0fec1f04b7f861a0a1a5bec5d30d321abc358848105550fce1f9837296f715d42e986990b752db62ba85ae9693217444a8b4116da2d2442a4b6d96822db44974b798c6616b25b6c82113562db44484b77883e0d5c19f4b758ba216ea5b9c8bb16e30a743548b6596ca1fea1eec5750b590f56446853d05660f541ee4b6d853a1aa21eacb41110e22241ea888a96971e9c42043d587aa217259ac0bb11ed0f564238b55166a08f420883d50f66207c5a543d582da0f545a5c6d911290f562b4856d0ad61044410881f0faa1eac3d8845b0932125c05d8b4b07a92cd611e8411085e2cd439187950ec21eb45b6845c966b12cc4498569166a05b44de88210eca1b2416f828f15312db60b6823d082212ec25b828f0f4e020c54c826500c20b845b1c72b0e252d561868894966b235c3e1c6230d890f763e1830712ee0f72555c29d081212d435487fd0ff620144b689cf16c50dd61ba854a950f213445d816d053a1aa45ac87fc86eb0dd421c43dd96822aac5438b350db220843cf89ab16aa2db45b88b7308222d7c42483dd11412dce45783dd10952dc646683dd10a12dbe11e87b296db213445d83dd87ba1aa25aac84f118a0f7458d4aab96822aaa543c88516822a1c45588b3114e22a436c840b16a92a1e2048a87117e22d445b884d10c61b640b6881f051e2d62543c409150e230446884b50db22dae41088250f3e1eac5b1c7c90872116c1ba854a950f1024543886f10ca1b645aac4b510421e7c4894a87950e1b644648b5510b12a1e2048821103e1e7c5438b5f896a244a543c8c7109e05b45af47c3950e1f0c5aec6970dc51f0e5a087c3155721e4439888310f621dc43a84b516ba25b455548ed91da02f25aec87310f221dc20584b50f521f1440f845b08ba152c2a686d90daa0f3c08282150e2a1d045ad84990f6a1e7c5554b5b820a00ec06c80bc8f872d043e1886f10be21944338863096a102c5b147c38f8622121eac3d5071617341a683a70b411f0e5a08b5d1182234445588b7096a10445ad896d0f6210e4519849900b602e45b587ad139e20943e186d9169b0c3c5a64b6b88b60dd42a587c316cb258c4974b618e5e))) (q (ReplayFast.packedGroup 6 0x1cd411e82e50a1e14341bd8813101a1d943bb896304c60aec15c86d7006a0f321bdc5091096143428785030e6a08f41728a5b0d7e12cc2668549070a1aa442a869b08e62a844b3844b14e601442e3834106ca098c3b389e506f50e1611e87fd0ff626c43bc896315320ae436b81e907090ca614787350651027e04f8735847a0b944314329891e08f41728329102620343b2877712c6098c15d86d9006a143c05f873f0e562d8c0304329891e027e11e82e514b61afc26689550fc21b64410881f0e6a1d943bc826305761bec01a83290e5a042c0818061001e027a431caff102620343b2877710c52d8e286850f047a0b943f08813101a1d943bb896304c60aec15c86d700a60f323f0c50d0a1e08f41728a5b0d7e13344aa86f70e2e23ac3f08b630dae208440f87650ef20ca415d4b63847a0b94323820f0572187c3bd87650fdd255611e895496c32d8c0304b59847a0b943fe87fb132226c43bc896314b62bfc15d86d9099a143c1944b51899a2d422a8c033082a11721e8c6f711d6143454383d1099a1d1c2a84b478bde07121f0c35708950ca611e843504c61bec01a8741017d058e03e8b471192216414784c914b6204c4d587650f3e08f417286a9153228f421a82630fde236c0b1805700b6234442081ed1166102451b875b06521bc41f04b4780fa0c345a3888a96a707b441b4a5d847a0b94323820f11860ae42be85d70ef61df43b2881915321fbc35f816114ba23025a7c73b0e1d2b3e11e82e50e2a1c6c3a08acf14b61afc26884d30e1e255621a81e312aa1d82567c23d102620343b28777159e0aea2f9c5f303892d1e2648a5b101a258c36c850d0a1e1b5c172823d0eee0ae410782bb10261d943cf848f15761c544758741017e0174133843b028e1d12567c23d147a098c02b80be9577103c02b843a9343145c4d04a878a1a2a1a03ec07d10b926ce34c85c4930f15a443447ff8ada15ac37a407d911601f44494745881a103c37a454f8aee16ba099c15903b102ee3b7881f050e1b6403c898680fb02ec03e8133112905a620488b2826705a4099854f168a21522a7c13302d2153a265c34f0879084e1a785cd08721a0449f42098412084c0d34385841e23ea099c169091e211c1c281330a06143c286850911221aa43fe88ef0da61d143ff84ca8e8b26c43e9823d02da172c1c18b5889971aa43fe89b1147a1de411e86c70d8a0b7c25982bb05720f34207805706e90ea61438af916c2021a099c385047a1b64188830f11221aa43fe880513621f2451e84351366132c099805b07522b3c13144cb8e861d1438d84cb150f0f442a543a980b609940b183a8870b20844d586a9112105a6423828f108e05a41c2823d1576140c28486d3169e2d1c3bd8a870d920b7c15d80b50956108c4434b4f8566190c36386c509d20c040fc85d70ced2aee423838515762d1c410892e968f1d9454c8acf85be2a1c3644abb8c860acc36386c505be12cc2748a9906021da40fc87c916d6152a3ffc633169e22aa1d4c6c70d8a0b7c259805b04c61da438287c9141e11042a6854b053604c41d4870e870b05b4446863302da22340b08abb16d905a60b4838511dd1cbe2b488ac898f016c0de438590421d945a3416991de211c26385090a1a143c28188210eca28f440f877902d2058c11e848f0e5e0c3c443871f11d6108c1c28a870d8e0b7c13180570ffe2b3c37c472f8e5e221c5a7ca8708460e12397c8210eca28f440f87790ee208f424786c705be098c15d805700b602fc39f872f010e0a1a263c8470daa20843b28435098e2d3c5a3ca9905be2d1a5a7c3110daa05b44468633103e1de44108771047a1b1c16f82bb02160a1a263c30d091e1b54410881f0ef21d9451e823d168e0b7c13182bb00ae016c05f87410e761d0c09988250f921bec263854c968f1b2454386c6959f10342b7875a959b07343034aab88121172543c4e90c6128f611e82e300ba098a431c26301b60aea413caf903811ffe39e8757038a0afc01a80be8be315d431085f08e5315dc31685b28e0f003c1bf46a38aea17c62e885ae8a9f0a7444843fd82da172c3838a9887ab05b42d040bb80fa224c05d8884879b083c4d243858d921b1456684aa856f18bc36340bb8566138c36486c50402107456780bb0c5218f401080ef01f212bc229822d87da2a7a05dc4e30d921b14100841d159e02ec07c8021124612bc0218b208177080420e84e308a60f141ae8021066228f203ec3d500fa21bc42f884310ca21b443180bb10d608b44338b4710be219443184b50816141c3fe87fb0f62258c24c84970db21b5415b86430f662e1c2f88868845b12d420585070b961a943fe87fb0f62258c24c86d901720c3c15b87288177217c4328863096a102c05d8867070a090c116438590ca218c283892e845b20843cf875b0872159c11640bb8486141c49784b50816208440f88250f3e1d6c3d887c9087215ac2b685690932125c2a5835101760f345a943758ffe1aa2196c4bd16ad01f603e888a845b0d042e98b7880fb22541ea8375108e01f414e832d0a0e143c2868899117a0e1445b86a90ffa1fec402896d1362258c3e4822d11d61c7c38d874307fa153c2658a0f087210ec02e86f707522dca265c4cb098e1bda2a7c29d086b08f455543fd91320a7411e840d081e1be40b182651532) (q (ReplayFast.packedGroup 6 0x59447b4c0782ce08fc132409b8102026a602c9df08792f362be866117990ffe007870707fe0df2601c66b0ac51c661a78718980319343704bff897e29e25fdc41117f52d4e0b68b530d0624fa5fec3450ad616725fdc51108b92fe628886d897ef1044282845c97eb132451b4bf389520fd43024109820e042436c4bf1848e103c3d943ff879e0ffa5e1c34f178628325f7c08115552fb625f86c097d7102c25f843a8e0311d43804be98e9605ca28bc22906410da628b836908b52f9e08c80948f470d2437c47698c1e17ea1bbc05b08121e8c13187610ed2273c39b837694231acc35785e305551c262058a110a221c225a9c16d0b9a2d4a5f2c657043e16f25f1c6450e352f861ec849e82270c5414381130db12f7e30d83d5075e1af25eec6a91476117a5edc5df0b69165e3ca86870f661c144bd87fd087a09942cb86aa97b310742294bd78a0e1b6424c8307016a0b5a193c327071129b60408a6d0f4d2f562058bd48eff021422e42ef8df61dfc1774bd580b625c25e9c7230ff52bd61888af497a303a40728a32979f0b944074af986262be436b4bcd83aa181a5e5c99117961af221bc43704c92f2e4b687b30b1a10e25e4c6550b7928be2e5816d145e1a9a5e3c12902460b625e2c56b0ada1bc25a9c34f127e09943408b5297871a0421e47398e7202725e0c68d0d652efe1a8834911ed2ef6391880c920f10243d38907141d2eee1f684ae94d3047409f420588e20812316c16f14d118ae316862b00412ee6038827a976f007400d8640976b0bf417f802097671b1c36285af01fa27725d7c2f905f62eba5d8c7750d0d2ebe5628021078a1b125bec40b16f91e8e204805b0f4610f25d6c2d703e60b72581ca5905b608845814bab830a16ba5d4c59b174f1a0c1304ba5823a04f24ccc9990b3123d60b388f4952715f45494ba385d6187435f4ba18ada08fc3d94b998dee2e624b8c2e5097e098c4b8843a973f047c0484b9d8afe2e6e2c0800c97330f6c08a88ea88270a1c108828886cf104c1b3845e972f014c1208262964f1a445934b958b961a9a1fec29d07f92e4e32585bc971f104c37a4b8982c2250a5c3c35914c92e1631986c4928b25141314b7f828e077c0e24b79829605ca3d7c40908ba28ec35447398e721eba5b9c80d0f0a125a5b8c7050f292dae5b588ea96db107426c844e8e4b102402d84ca8a371c9428d4b6b8ffe1c8a5b2c69912a12d8e19b83eb06e52d66275835c96a725c421e4999922e1c8231ec63d133115ce27682058836113a0d5c4ed0d9106a60d581a9040a08ba002c0050ae52d1e3e38a8b16a21c3a579c1e90d7d2bae17386be95b3186435f4acf88962b361988a5d876e0d7252dc6891599290e2058438934b02d415f494186ce2502019c033010d263e23a844e829f053c5a34955883610745a049418826116a3c4c9cf0f11218e05780b101e604fa414c47b15b12066204845a8fc30fac1ce45498a9212a23e6c6210b591eee2e8857514851ee6469856911991cd62c286948e33003c1be4549824612ba26ac0ed008601d2171c23d05c50f3631d86ca821f08f413182bb0572015c08783cc85c70b8c579430f85ce1afc0f182b883db090c5bf407d80fa21720b1c6d9061e0c4436086bd0a962a1c17383ad11f5027e1da840480fb22540b1807d03da0a3c04f449189922baa04fc16300fa027c0f6c84f109a0c3426a409f82c608f403e82e5013e22d418681ed0ec225ec3bb896310320aec36c849114b507b618681ed0a92226c11e82e51532098c3f7816100a2230438c880d12c61b642ee896716811c6645a823d05661f3452d860f09662a845a088a90db21044410875b0ace065a2a4c8b5047a0b9425f8a5b102620343b2896304c61fbc36c805b11822d4c5a041ed916a23140f682e5047a296c35487fd0ff61de44b182bb09221b620f6c8131356173c4a0409f82c601f4186873509aa2d6435488bb013e1d844bd896310321f8436c409f89aa1cd42a4842f0fde22dc0f6883516c61b6440f8991013d07b626a8719101a258c4de81ed114d1c6626a842f013d1c0620d84508a9308f4172830d09aa22642648a5b101a1ddc4b182b90dae1b644d3820f0a1e2b3a26ac4b90a0e296c4e986d886f7042c01d80be82c7058c44a43298c96181a0b1c163091e01f4194884f061a0a3c11e82e506f6231426a8813101a1d943bb896304c60aec36b86d9134e036c01a8a5d021e269226ac23d05ca296c35f83b312aa10d406f80e70576098c3b2877a86f708f4172837b09aa20343bb89630576043c36c44d5847a0b9452d86bf0766255438084350ef6037c15d443589aa1bec3dd437b8fd20b941fe823d14b61afc380877b06f6039c1c2c6ff04c50dee1d9823d05ca13543dc87bd0f761cec00c843503c618643b082bf017e0004001803f0e321c8a194c163091e08f403e82e5061a0ca4424841d06f60a341c286d91042207c3b289ab13221de452d8aff0d7e0aec15c84cd03c61c4c395874b0a9221543b3829110511d9e24085958d321aca2a4c29f0d4a078c2ca806104ce051c2a44595800200d413385498b2a05ca1c2c28d0a12212c5a2898f10a90dee11e82e50e6a0dec36c8821103e1d944c887791532098c52d82bb0572077c0a38035099a1c4c38b86fb0e961d643a08173017e287c01181c486f7) (ReplayFast.packedGroup 6 0x16e40af4d638a1223026b0c4c91181357e2b48c529abb1af444284c91115356e34e89209ab312a46abc41d06bd35561de835a9aa71a842364d51875a33a26a7c02107262caa08fc2250641011e08f8047012931562b48998861710a462a430986120c2c4754d4d8a52149401744598f521dbc22c4d4b883a2eec54f84ae870b114c02883849a9319ec33a821703de177c11b4d47984e22426a2ca370872102c4534d4385d21b0a6a0c5df175534fe12587229a7b19743734d3b8d2209f2692c5750336349269cc5750b7617142ea81a09a6f15d42ea817982f224da69accef08ea3102699c4751a5e01c422783c3158a2ed4698c181050134be03887009a5b022c2374d2b8aea17542de4b35816e2cd2694c52712ed01d622887f700e9278e32989e28c2b016c43886151125349e1b7800c9a4b17542e04d2386de1712690c21b0cf5249e1fa8129124d347e33e867503f608da68ec74b0e25346e1b8802e9a3300841ac844a8e07264456f42a18542003c3814d1787ca0dca68ac47f1996113a689c015090a02ba5f1c64717c5344637685c29a1f0bdc63e827b00da18c2686c4bf0939342668484aa9a1710745048d09895203241c980209a0f1a6c2398a72960b0be45824ba5853220ba2b2c565174a1572681ca071a061b1c36284f51769341636486c51a0718e45da43f38b7a0fcc2e04d0182fe16ca0e9c1d3005d33fe33486e099fb0fd41f885c499f71b2c67cc2fb19ef0be40104cf59862281c679c2f9158933c613c8a4d04fd33be20d888699db1b5c4d381c08c9f193c328802e99d7233c2e5885699d307ac1774c1385b60b540908c1297a710245e986a899cf23cc3534ce58c461822671c4e509c20082670c07101ea03dc5dc8693089d313e2b48c4e99bf15fc0064cdd976a1b1c66dc1ff04fd336629a8537005d30de34783c5078e114a5d5c185175616c41e28c3699af25645fc4cd583fa334e07e830299a3132454a4ccf8c5e181a53ec6eb14f933360208090961704a458549f38d1a1a442e089f31011332e27584ef0041332627084ae998f182c302822303b1331630286090b0a330e11081d8985b30b43624cc19852236265fc3eb066e0e6a65ec25504a6003265dc6690dcd32e62b488e6811f023c0064cb7824a013a04fc3e3013d0226044800c996b07bc11b4cb38f3e290a658c47708d132be3d9881f0db5294e5298a94995b07f416a4cab92c61e1436c86d5092e08541ec81c0945315a45144ca987320dca653c24310b532961dc839c977b2ef435e4ca390f605b44224ca1803614024b8c6e312e21b7a64fc491113612fc45a4c4581f20c124b8c125126918b6113802e87a31bac1e84615881625c22e1c259188916fe30a862c89fb170c2df44f989f2007427e4b538b9a2d4a4b8c23d12e13116367807c97ab08f45ea4a2f853a28ba5c3c635170d2ca61fa8b2893731a7c4dc4c2b8cae30aa598c581166130fe2c28c3e98231974608457388e215ca0a7c1e3029d2dde2bc8b768267087c09945a58b4a311260ac15318292e7e0238b9e8d5b26543564c9d84a61a5264dc69f08361a5264cc5070972152a64bca9f095132560a885c09927001c03a4c918dd61af2647c05b0522098a646c07119170a8c13e4c8980e2122a643c2e50d7d321634e869483cb079c0f281a6990717442de415b82b6068222cc4590f4d320615489ae98ff054c0c54c7d85ee1b2a63dc1d70c0d299e53386be98f301c413f4961884625824aec91712b92bb64b687d315d92ea63e989b117512bb6576843898ef08ec1444c7588a6115420d848a98e70d042cc4c7188aa113c20f835c95f708ec57d4c6f801201d2636ca550dad29f626486bc88b7142420484c914fa116a2a9c3b3075a154a518c569146131ae3088569143e166c16f816104f131a60a8818a98cf142448a8a4108c1319600380d295af183c56b4c638db20446088845c94fb29f43d44c61881229e262fc4d30d813176268834b0871316e21486949343273c4b189a0923310ac48c4c5982fe09fa62bc9bf17d531561cc84a8825f04bc2a64c538d4a247c2ce4c5181a20b6a627c6110b3517a624b85e90da93136032848a95032a0435e4c4b897e1af21b0c33506c1312606884ae988f0cd41ae4c45866a30825b3c41116ce2fe2025c04b00921a521f0c41f07c1170e34485c2988702c4059804101293106038844e98031a7460044598d0a116252ec8e514b930fe0eb860a986f09f413c80f9186d30f6126827918770bcc17a80209873093c2bd827d04f216bc2d880f9078a30de1008020986b075416a82290c0d30ce34682d705ba03f40f98020931b0f1c07e8020882f105c4c648ed986213cc5618631093f0be436340df893e125c08680df11d930c636486c505f618c2617c40b11cd30b631782ff0d9130ae2ec8b51833a16f2511c61b14450fee5a8854b0a9a0fec07188fa9853224c613c6e911292c9e128857d0d1a093c006824d164e0cdc2dd85c50bb20682612c0190fc6187a5ddc41d17762822611c0fd01e20b62610c3c506b9307e1ae8452983b144436a4c1b876e0e6a60cc0ef01a5305e27686c4982b07c40ec4c1381e20352563c29304762b1c3534c118afa1a742e24c0f84f609fc152818a981b1a842e248f586a20d2447a4c0b8afa192c2df43db88be0f6c22e4c0982d6)))) (q (q (ReplayFast.packedGroup 6 0x21f26e0cacd06ba0f0c2544dbf8d4a36f63fe89911b77268c4494db982da21b24f8c4e313e136de26c89f098c3233444e88ab1ac231826d4c11f132d268e4468a95111d0d8624f876a823f174408f42c58d4211a208fc9a3066a0cc4162811f06c2338c6da8da89b670a4c4334da9823e0d8416289a306620cbc26c84290cde36cc6d483209b670c5c6d9802f07ce356a6dac1cf0c1536ce18b8319005e14d432c83f68cdf04a43374db18d4236be65e86948e5f1cbc4554dad9b42224a4d1c5d1134536ae458886d15f620fa6d0c8911b3b1bbc4454a0b849a282a6c8c129005d3616128800c9ae3137c0104d21914610244584cc781f603f413f4cc390ea020441642c58ba20b123a9c753146d328e172885c96db2d1444842c5858a0c72594c2291a412c4e4498a318dd6222a36ecd7f00fa21f443d888110fe328c3088a30858b047c1b084d9058a04a436e85351b4127b64f689f894bb159c2e242c586c2107408f89a300120cc416249a3823e23c61e1835c8cdf00ac0908a9f0961168e3ec89170e0a200c35288a1146e22ba1b0c11f07860d8a191c24313310b1625880f10242034a08fc9a3023e0c8c47885a30b56361c1b083571b220b146d5800c858b342c50481cf058a181c337820286c30d840948323023e23c42d18d871b4629721b0c323023e368c1b04a0b987609fa478c8f10646047c20e8acd095e0b442be860a91e30c8c08f89a314163614624836111e2297652e83f5005d297630286090d1e0b4425748f1845223940064361895212b434782d10c150c8e1b088f11346364408f85a31b0e2c4c6c38a0914ba034c00d8cc30c0e193419148f1823e0d842d18d87134623c40948b13965200ba478c11f06c2168c4d1830b11e129762158b13005d23c66d18cc706b50d8652e89a3023e0d846c883231346047c1b08d9114ba1074478802e94bb047c1148a5d16d90d865058d8516da00bc6c084a916520fd41b0801f1989331e00f8cc696db08a459e8cc4823f268c08f85ab16da36746b84d8f9232366c2544d719b1e35c41904d9d805a088410d8d81153e3124257800d058a03241aa8d9c9b5700bc1f68c49885631226c7cd71062e363c29a802e9b1f0c5c6b889191b36363a527c251149d368e1db833106b52db65b6831c9b3b080c0104b6d96da1b746b885350a423674690831a9b27360c43a87a7105935c60158a9f1b092db64d18d81095612a40908a9f103700b418d411f9ae210745b689a31a9603446cd84a9058a1b2c06482d11b220c1c1a08dab0642145c08f802d043600341978353066a00841018da30a8626cc28185c71b3217640b0818d1882206c6c988d89b4714746d14dab862e363a6cdc3310019328e651885a96db35c46c88d9b16da0c8a6d4c02d0452086c6d14d7d9afe35e436c88210faa26ac6be4c978ad221f25b6c2290436325c0168da31b32352c6b48b6c992f35c420e802d192d369e19783729b4b200c35288909b47367433d4d9b9ae2352c0908d9b0a6a1b742908da19b3a34840174d9f854609ea6cec3bd0809366e6b88d73883a2b342544d718d8a268c6b985d71b36282c6c283070682171c6ce8d71005d367650584a908520d7a6cdca0b1b0a363a6b9c229043635ca6bdc8df112135ce6b9867a8fa31f4458f86d9104226ac3538d7a9b1f00bc29a8d81095135c6281851f1af235c436c8821103e26ac4c886a51142233446988d919a2231260ccc190d9535a60218d688efb1df43434d81885210ac0064b1f963e23726b9c3bd06c5356600e801f0605268e6ac8d731b2200bc6c08d9b0af616ac6c7417b82f6080a40dccc11036268c46e481b974a36243e887fb10362c7a6cdcd591ae63644017821b0452002c1ae8d95877a19ea6c9ccc11b2622544d1c9a31b11364e46688db11a61b644e08c4e9b0335646b98d91005e0884114841d1b0215ec1ac86071b262a7c254802f0452086c6ca8d998aae19ea6cbc46306e53656202867a9b2304a40908a089b0336046c84d93883a001c2278d691a9536460148d730016001c1ae801d01a6352a6c0c5851b0d35ce6ac800b1b0235cc2bd85ab1b1e00bc0678129095a2a7c1c9835a9b1f094c1128d8d83a2057a6c5c317063200ba6c4cba50d4d36066ac8d809b0f08a411086068fa31f4448b896310061b6435388da9b03002c1af835b0af616ac00e83b71b023616094812109593606003802f136e034c11084af0d26057a6b4c0ed01a535660158d59005a35a41914d7f9ae2236c6c088dc9ad335a420e853509520e346bf49cb847a272a6bfc00b0ba20d726b4c00b1ad235fa602cc050d49360e43a840910e535fe0158d59005a35fc1914d818dde23226bfcd590056002c0038d7f01a600741ad4d619ac222726bfc535095935662e885d71ab135de0168d7580560c826accd7517760b143658d7707da30fc2e383411ab2147c6bc8d710a060c1c36c88210faa26ac36585c7068230fc6bc8d711afb1a946bdc8d3119a28a446c4d719af635c446c4d7b8dd21bb44634d779aea10740058d77095133066a38cc09af3236c46e88c90dde1a9448f8b1e9ab3002c6ac8d77871a0d726bac5d11ae7002c1af4d598a6a35626b8c6eb118935be11b867a9adb23744588509118d358e6b188aa9ad716044954d69871a0d6a6b3c569145d27a64f486d89acb) (q (ReplayFast.packedGroup 6 0x37fe1d9859898bf0bb462f4c7f83e231fa6fec4d317a21b026fdc3510c361662635c7d3132231aa6fcc11701d604f26fbc16d189d37d60358bd89be723bc4384df18056148c19d48238fbe208a6f7c06d05013796172823d057137866718a089bb30e746244dc98a6a24826dfc76b0d89314612a8c5093ab275436b4db9885212ac25480c9071e00826d4c0d112322eb416b84b119c635c407e83b90a0105163e78145031135c626d8d70995b32b40c44b0d872e2c3256cc2eb15b1369617586c09913112c64484529aff13845054ca1975a338a645c01f1941270652c82db0442076a0e5c1fd060905160fe82d8823f175c0e5811f160205121adc429005e033c2584145828a2704271835a938305142e889c107860d042e3836309b235fc6454d958d4226126bec1f30d8d35e600a8dc899631a6c6584995941609340f883ca8acb07cc30541cb8bae072a111c223043e30321adc3c306b5072e0a283c303960d6e2e8836283970d6c0a284e303960d5c26c84b30b8e26542b28cf79b7e22424cac3570b8e35fc67b46dd932a1a921adc1cb0c9623920e5c145023e1b741e1835b0946338c0e5839f1759072e12981cb05b935be2978533005d306612686949627379446147eb8fd627e443447eb93f20f544294335962622520a2c5d7028906362b488d4828b051419884290952051419884290012063419a84af0a92306219ac7eb066933de1a08c8b911a224c645888e990b1a7467f4335828a0cc419a8bf30ba20d042e38c8511b2234c4668c8b8c22369448b89f8990b0d042e386a50ffa1f4c4498c61911a379c4fc888e97eb22445c7c8950dda222a0c6cc31031926fe365835319ed06363f58da9031916e64df8bf4879730ec16a42cb97de20ba0c6c14506620cd45f98429095e03242a4811f0ba217640c6824d05960b7c44883cb0b470a5c42343cb9bda224a165c33505aa0b2c10b8d6e8597002c6ca81da831b17640a28331085212bc2a4833517e61744064811f031a2c540a28429066215242e384af01920cd45f985d10bb2047c0c683cb005e195c16582c9004207e411585b90d290f2e16f850306820f2c297851f1b1a35e40fc8d7d00420d4c6308c8519162e3c2b4886b02ce168a0c6c00b031a0cd41978db900420ef46ec86570cf6085c10c82d50d1a17126ecc00b005e076c0d082d50d1a33f26dcc3351b2a08c46b782029b2b00bc6c681ef05aa1a340ad8cfc9b1b0f9c1fa867a9adf071c1118d9500412fce214854917e6370c0174d6584a635aa56dc697156905162eb81448fd733042b2c5211b590e7e12a800c86bf312400641d184a615920a2c1450ba227020a2c7eb0dba07442e885d906be2b341ae8d4b1892007c0c8800d04a616040a286cb0d2a0b2c6b241458fd6174436e8dc1159a15242e381d10bb2312408f8997001a0d7400f819104a62b6c297851f07960514281839f068235e46bf8d7d171e21a446a8c85062a0c4c17682eb11f52e3e64588af10d62364466823b062a0c4c3088569133223ac20a8b8e99171a945a287fd12ca1f4c4c88d6f062a322a6b7cd5f13f218442d54c8b8c8e219c4608711119d321646988cb10d2214c0b68ac69667094c56dc5811b1a067c01747eb883a17441af45ab9b72215a2b2c1d705b9074636e811f049a37840e883c30892338c61d8adb141507462eb86dd1bc210742b284470b562b341ae8dc11892007c1de81d1001a10742a4824d0b02376434a8c85091616dc2a1802d1ade05dc64541d19bc210742b286dd088e16ac6e0835d077a2b342a48c7d049a047c1a085c71baa17644e087eb0a42147c2c0802f166607440b082d505be22446608b371bda233c6af88d49bdb203c6f5cde7111916ae2d58de986b2282a2b2c6dd1bc21074227806b0aca1744566835d1b82152400f83bd173a17641268695190a36c42db8543005a35ba6f3c611111d15966f0841d089e01cc62085d106ba0ef42b24dd9884637642544b338a3e2cca6f0cde106bd3796264889e966700bc6c68b33043219ea2d1cc610b3a314c2d188a111b213244624c6198c2233a6f1c0cf0a4612b26f0c5ab0d4536366c6802e8dbb175c36e481d805a20726b4c02b1ad1377e13f8279054e01da6eec6c11bb7328c4384dd988ca1a526ebc5030ac1375623f8c4092b712b4069842b09511c1e4ad8706930b108c4c2416982d222926e9c523095a045c2b14dd180de34525f9c39717e5373e43c850910e9373668a82b09b970afc15d820d0389372615680aa8dbb174436e4dc79a3a05c26e2cc0501ce29e24a2c9450d4d1fae15887ea9b871814111860a9b6f23bc43d499d9162228c436899d107d35ce066800c9a7b1a7469e4d579ae6352c3e8844e994f07cc13f4b2185ca0afa58fc46d008301040064a298b0a074c30346dd93821b724f8c4a90fa212ba4e0cacd0c9629124a4c23b194d1b766ab86dc8fa3048c6b446dd8dba27c436246dd9b52370436e8db706820d7c2ec85030b8e252466089c10fa228a423f8b36938321fc46688d311b2184449789c113f128a63e88b3718822d123e8c7d10d4e2f9c3fe87d31451252646d8b1f10b2245c14b89488dbb37046d48acd06ba0d7c00e8cc91642010c02685d9000e007c2e3818b0dba356413f4be7861a2202514c30d14511fb605987ed17ce02ba514c87b1452) (ReplayFast.packedGroup 6 0x197c4984a279c6e28aa49ac2531d3e244c0178b331cfa2f32489ce9f1cbd0f060678361001a10ac1e044cb9d3a26dc49a85bc87833a7c25584b1162e0ee41cc8501001a03ec12a8e0d196d07be2eb849f1a1607bc2118b9d0ec635941e041ef893e342c2eb8699173a3a940168655179216ec1b6800d1c86094c59c819b02b22b8416e80c905be0d942eb81ef1592183c4e18e7b1256101c19a88931c56204c3cf87ab1ac62214265805104fa0a9c48988a9142e20da489c4c91225132e2658a2711553a962eb86990782002c12989ff005e033c751c2dd085305641b985c08783127c68585d70d320f04006842912fa3a8419b835b0962195c06485bd0a0208641e383bf0cf125f625484ab019e3a7419b800c8783342c1e08b07001a03246c0897c9d43127c64585d70d3217042dd800d0cae18b421481db019e3a7c58b82d89d3f093449543c187822f340174aa78ad22a9a6b1c89d115623446b188189d3b170431685ba8f070dcc3c1800c9d370fbc1f585ba9d33178c72a4e658a2e399419043c9871e0f22165c2cb110d271612a89c49d2f1b644e986be95a71a3434481d515a507be11b81ef03f20b5274ac1ff031d36e66b88db89d2710243d9876f05123a46040882e9be3100c2ac8df09ccb086c33e4de380162d32684c23b10b923fe72988ff0b59323e11d8c8e945b35c468443c186c2033c68581d100190d86014802b1cc904f626e8a2d06c20bec67c83c11246158c2ae8de3090604f2747c29114953a362f18828993b15ec64e4e0d9c1a0b6a745c67f0cea087411b4e2b8d821afc71586111ac13a2611981b89d0f223c668888c9d0b131c446473584a61cd2741c8850992224a414c2a910513a0615388289cff07b44384ca5896232942554e7d83fe064273dc20106090d8e1e283629cf30d542d64b7196e2283a3d1c79f0eb6091e21c8247048a1e8a6f3cde71125289e4608a27119d39de19a86d49ceb31fc0c581fd18a139ce00d8187127139c62f082a5175539be1268c3b187a09ec0c3806d004139b62d9811f0b5d39ae5d681da9cd314dc733c3190dc504c6098854c86c30d843624e6587320d6a731c3990c19398612a8b0b175a31140274e018db21b5418386431671316e2c18c5a961b0e5c7008b0c977b2294464816911ba2c8c264823b1779397e01480cf095612c41dc8b171916140416d80fb196e397c1ce800b03b5397e1cc81d700192da61218b688f9b15dc3e64e5d8c1e19da71ace3519fd361e33e8abf957e19da12bc0090016095a6abc05d0875058e37581628e23191c3884d33883a355a150c5cf054134462a38d109a1b0a8c6994cbf8816343229dc65d1c3615f460089b90d3e1b7c29d802f044218346c383bb136e32fc2e24e5b900e2b0c682410f87be043a388c6eb0e21355e6ab844a9c73107471c4cb781a232da22dc6eb08b5270612689c09a1f09346874cdd803e3372581c24d160518ae2bb862a932b007c4ca4d37801634da699c41b1a6527ce00589f299331bac64c470d80361c32590c23d1641278e34e89e29a6b115c69a4cc9883a332265dc69d19752cb62c28b2c9b2f09646bd43a387e2365a193c3a3064d2e1e2ba8b8698370cc460d498d840226322a7c6290a9d396601a8dca9bff016c1ba495b9bfe22421f1c4dd12b628b4362820115820f8c18043e98cfe0fa42024add95ba225a510ca4903d9105620a8a20987305fc61c4e558906395272bc483054e1ada72ac2a90d6d394e31b85ac9ca3368c2d64e4f82fe24da6e1cdc3182a182a726c0ff02360502725c291105d17d644e85f5113d03b602180ed00ed131e263882e9c930f1c1df867e87c703bc07a833b095a0f8c2b14dd396e210e2553c86f10b205a4553495b89ba28b43628bb507760f046e9895a9c8f201c3b58d0493330d3c4cc4db79b6e2342722c1f703f209fa3f6c071054e12043f64e4382a20032474ccd111d227e2048c0090121390618688729c7f0fbc1ce4e3d915a245441d4dff97a6221a40dc02b10351ca61d78dfe8c571394671862b0e5207c43034e3b920207cc18140b1823604940584e319102228c71888b092b700741e3895a9a1710ac6854e39830e338c6444e37877212c26bec6231af938d61108ce509421f0a719c64d0c4635f436f4b0d960e2c32718c40904861c8a717c29d0fdd127e618876b0c76127a650c4a3194138b6004839c9c572c4c46a4e29805600b432c831b0dc9389e12182ba9c4b26444498e2393463584589888519a2222a6dfc4b31b75328e65186be9afb35f46df4bf38b060e645f94e219b161b826bec01b0c9a1a246be8cce9c3f1a3413d4e1d8d1a01b46cf4e1b8a621e7270cc08b0019385e48186c88f7b034400644d780321ef426b4a15852628520afc1d702bd385607980f504f5384e54e86c49a7f0a6c69f86f09c23094c16d4e0f842e19ea706c22105ad382e11e8722967b138c50387c30d8a18c454e80ef1a962f62386cb070ca22cf21c1c7d313620e0c3d9437f8e1a0dfa704c25f1809381e511868118b93816266861b0d79080e313820295d718745754e0397461c3a1bfc01106fd36a62c183990fcd32de12a8da9196e00ba700c0c90961080e1798235039e06041014b398b0a094c59c4d0b84aa36a2108cce31a1505ee0e6817a84132ed43654207841224a41038211034d))) (q (q (ReplayFast.packedGroup 6 0x173446248e98b921a943fe87fb1322388c5598e30918b231446c8cbb069e23a4469480b8a6214d46288ca7015622142988949111e22345b6856912b5121600a85310156121429b8535188604fc07580f3003a03dc68984af1c5a202a653c69d156931462ec8c5093c3278427e406980d2114a645c8c10dde233a1f5c3eb096131260c48890938b116450f47df931a336a1f5c3eb066e3292068c569138a312412a80d103760e0416b85fb05be1f7c40a8a1e989b09346504ab391aa15a446749f1982a329a4bec5771ca524ce566835d0c120ef410b8678903b15ec0be85ae815702ac3298e1a8b53233c4368a2f10ad03360668ca4815702ac32e869d0dbe02ac29a853719b21136226839906e630444db8c00889b15f449a8221180106265d286a881a716a408f40ab92ee02ac2e8818881572cf464585210a6e14d4626802f18a236b405584b3196236f406988cd0b9a2152069c5c90d520a5c42840ab8a6e14d43298c4d005e322c2908b3d1b5a314434e881d156602ac1b984fd043224cc1ae8c21077a19e2055c015083a00242bf897d101227c4257832f089a034c0238c89055a122c07580aa989b2cf464585210b8e31342598cb19b5a33da626ccd919623134610811e989b1a7429a8537103a32c40068c8b0a422acc6268d3299632cf429b8ab3001232c408f8d4b176e034a658cc8b0a4215fc00485d90ca61a7429b8ab3083a3224370880b044a171419b89f1095e1134069848b01d635e2628c69d0cd206742de8c5109f9062634e85350a6e20742ba818906ae32c2626cc4d17b12ace34e8ab2873f15d41ab8c9d073e1a52499c41d19122f64225848b00ca00342bf8c2b1266379c4464cbb91a6233430888d892672244446888f10ba359c42341898a4214dc29a869d191615d472985b11d3a38e40c48cd9126632de0ce8d2a996314d429b8a2699171a5c6458b518bae194c54b8a550dbe1b8429b831b044a2d442654c8b8d2e2ace6e486531cd22acc0174c73849a282c17981f105b531462bf837297971a5c50d4b5189fa15fc1d14b318ca6249258ac06508a12c36639845088b3204c4c887ab08b2118257dcacd0c122b342d2860c94ab14d46ad4a2d84a224aa515c66116a1289e1b98e9c92fb3a6c19b8e9c85970b2c44249358cc2183248cc6990d6a39a435a869915b6208e6e4802e903b002c01783730cd22cc23c1c31719751ad609e81fb0afe16042be86b5019e04a42fa46b59046127c2eb81fb0afa16042bf86910d1e04f434c8b9d01a2244c0168657103a383448c86b509fa26dc3c146b588ce118c02782730d6924664f98b171bb1208e34c813d0bae063428f8e65104600bc4e2821713dd208e5ce81fa8bfb208c2fe4913864208723c1c21f138917d6014800d04aa087222dc9ff005d10a652a86d4867731fc16d41fb827a1a642eb856303f6002c12989ff005e14cc06781291d4507ee34c813d0bae158c24f8d811d3e10a43258a93071a0d946a780c903f6148c299833b001a0e64302860f112a2214449888b08b6221a0fdc4cb03f600ba214cd811d3e127c09e84290052148c067833b001a17d419b854919162c5c0ed8bc68beb04f42148029019e04a4299849f0d32175c6c08e9f0676148c19a85630a0616ec2e08ea10c8606842578381045a2c345de8e77103e264438e88930bea3a1c44544298d32175c2b184cb085200340178be5138910a634c85d70ac6002401784290cae07bc0c6867c8ac70fc41fa85ba8853150c6938e9c8677049c0948e60843b39ac16e41fb8cc2075430689c5073200320f7c21d043216f20c6c5570d5d04f60c681fb0afa16042bf868f027a07bc006413d827a00ac016800d0642342a0fdc18d0d320cec2eb865508023a6c33e867503f635c42b1855d095a120c6fc435b916621bc57d88408677063434c85d708520cec003800b04a627fc01780cf194a108c35886af090637c43c183730b82056416d82dd02360aac2b184db18750cee0c686990bae10a46c081ef001a36e44be891306b60cdc19d49138bae1a64118891313dd0cee34c85d71b02063421481ef001a36e419d85bb0b82195c0c9835b153e394c34a823902b61ac474c828d110e2214446888f0ad23a4a489c5590d5d10a62eb86990c962a4c1c68a2d1b72108c1b9438d839e189c303433b9a4e32c20c6c49f031a1a3c2c0857d173a034448c81ef0962322c016838d18a107be0688a27123106362eb81ef0d3206344ff8d75126a1a642eb818d04a6002c24f81ef060e132c067891308460cec1b982530bae1a642dd85c10c8605440ac82db05be0bd449c8895066a1b5c40f89911c56224a19dc18d03de127c12986990bae132c4898423019e24d4005833b08520b6a19dcb17067627ce00e8b14926b0634129849f0bae07bc18386990c96075c5968a2b0b7a181c064819b0c1e188416d893505be108c1e0c895066a224c74b888b0a12221a0c6c5d70d3236040c686551d3616ec258836d0f79063624f81ef0d32175c2658335024a033c1e083071d3e244c33784b1095608e412a84b3001a0cdc2dd89f30b8226143218885161a06345dec86f11ae23442b48bbc831b1b5c443888d1042207c204875b17960632586c5d70d3224140d786b08783127c2eb83c11b022c321e0c6990782132a628c50103b603f46284a2b872e) (ReplayFast.packedGroup 6 0x21ec42288810b9a0d3c3eb84bf10ed0f2e16d82d50242145a181c30705aa35d209ec5bb09fa16040d08c69043207fc33b412386e6345c0168d7080ef175c34c86af08fa28d44bc8e5713ea2a4c03b89f70ace1a3c3488e5b027a246429b83030796190c32a8657024608744898307024a00340278051080615145db879b12c6338442c88d1164617344ad4545917a1bca201c897114a2b7444c8bfb12963382091c0ed1bf209fc201898d1806048c2a243cb89fa068410c8225043e2ba41e543038bae194c56d81a109f904f634c85d71cb604f432989250dc213f42968225063504f634c85d7146a01dc4fb86910ace2a4c358828d0d5e11f44bc8e5713ea04f416f827f00a20c0c442842d9aea0c8e44384090a690c0e43d8873108a220443e8d830c220c0a09ec87113ea1a642eb8979146a1abc23e8a931cae1ac4146813d016a27dc3478323085a13f40d0802d043227bc0c68ca50a6f2b545198896885b195432b8885146600bc2918ca4864735d429b41fb8cb621640b488d71106234459185cd0486315209ecd751986064c2e08567027a196c42c81691106234459185cd064504f64438871110a2b4412184090ef901de2eb869915261ac414686af08fa28d44bc8e57000e093c2c080930b76170432986550c5a064c0fd8a7d085a148c09e831d00ee09fc16f8d5914aa2cfc05a8cc31aeb2d544384cc385161dbc3bc8e2710e12cfe29184ad0ab604aa145cb3f19860a2a03bc0ed00ee03cc095442d8bae1a64357847d000e093c4bc842c96472c8c46e4ce1962a1b6a45ec8b7117a184445c4bb797d610f45a1c34f119d1bce4538ad50de52c5628888868de722dc44c884d0de622e2201c27f14160bcc2014a7d94fa09fc17e8bb50807100c7454a7d84e601dc07d86cc83f7194c2eb86990d5e11f44bc89f51cb607ea379c56906070d3c2e686f283f716041278007176e377c100830303f610b62168d6a93eb175c34c857513ea002c0bf86af14fa11f449b4a7d8d3235d45ba86530bae27d461c8575001605fc3518d7d0d5e18cc31086430c6a295449c860f054e093c66385b1066a222c6708335112a29f40768b150a0612b45a14b15962a39da53eca0b110a37cc40f899114fa224a6bec967126d3386223889504fe282c6f982df19c135d62ba85d713ea05fc1278e710d3227fc005893712ce345c1b98d718caa347a670c81f13221afc4494b1590421eac1654ad594662b524facb150aea175c34c8a350d6227d41978339120a09b44954cd9912612fc4424c9f96aa2cfa58ac5750bae1a6400682511ce22c544fa8d1706e630bc0d08bc8985f07bc4f749f58aea27d45ba4c29805a08da58ac575001a109c516455d8a4e157209fcbad188a0b5a08bc0f5022e04fa4d6c8130f6a24bc25c84110932125c35e86c1074e0374674498b985e140c4d68079162a37742598aa100a239fc4c58c28962b2c544094c2f88e6106c6178051089e12cc3344c2f964a20843b288931853252442e826305ca21c258ac7711cfd178e2f18966897712042108b14826312ec0984bb1993e22f446384b511452e7e149823b0b9230ba5a8cba1047e187c54dc5710f6526be34c89ae94ab3a6c1ce45438d221a4c19f453f8a7e02ac2a14a33881610244534a1b853e0904029826492c31f4c62781670b7e26442b48a95143e1ca412d82ed0f661c4c20b843492b723440b488a50cb61bca46fce5b185102ce03982a7090233840594823881622fa3f8c699143519a659289d31bb9041e2ba87dc820b041c08282868cb722941a788d08a6f211c41782950a6b22344178243176114c631387f10ced14860c385ae893f20b4647885a890b11e45cf40ab815614844bb444d8ad22232055c0ab089a1a5c600865d0dbe28cc66c444d890a11346d680ab19b238ca242c49f0156121471940ab815614c434f879d0dc608a44b08822815702ac52a8535005e14dc5984535990a19a44ad40ab8156127e6d6844c815702ac34b849f16a102ae4bb8e47093e14d429b802f0cb6140c4a480ab0d3a32141128c51110a221c448888f111a102446f856910161fec54d86ab06ca171c27e4d67998e377a6b1c33706e52ec6443888f122a15a45d8445f8f5a117a6a7c0cf194934ce31b867896eb15d45ba4d138336278a4b0c423024a04841f5896099ff02fc0a382be95231a745484cf782b20682658c56919530a4c65844138e261c3c37c8ca90106104a66dc5c9111932ee0f881da996308ec5e94ca98e361bc404183da92e71ecc4b94ca78b02066c5e44c838cd22492628c57519051dfe49c81830041142e285877e969b055c0c7444d889a25da54dc569153511362268cd8946715f433285350a6208941108c111952183204cc4c90ffa1fec40289ab12da273c3e48a8b14662064555854b0a9a0f3c04c44859afa2d32226c4850a6e14d4298844c969b199471a44858a6a196c242869719fe256e2eb821b1b0d0266082809914c123a62648ddc901721c4705885c890b14c440585d10d3a15d405585350a6e3a741b289ff1b0230ac2818da712b61a54482826d090a22144748c4892b714d429885371016174434e85751d3a369c4ff8c2b169923a63fd89cf1032221a462c5cb108d202e4058e47015614d42988c51194e23144668851119e173c35289931c45231644288e910aa)) (q (ReplayFast.packedGroup 6 0xf161e2844a800f0bdc36480070f4e02ac27186b4800f0bdc36386c9078e1df412680070fae0adc0108b03008633723ebc01b01f6303a3d3c2f70d8e1b241e3877d049a304c0fa8ac50042359c07d8153181d1e8e1f983390b811e2e2e58df68f13134430b86bc8efb0bdc4a946f38baa15d42e0462d9c1617244a3461f8bb2302a2b2cbfb0a222e022a2c4ed0f851186037813b015910a60d584ed04021b121bec4ed089d0cee4d58188864b229426488dc8177361c05d8d1e86470234045845b00190a9635085bb0d1e34b45ce4275985e07bc32b8abe83f71a8423381271d39048e09181fa84df1a6c4ed40d1931a03f42c185b307860cc42b2802080f7107c1ab8453131a16ca01bc5cb0d56247c6274019932225b42058bed0d7a10e40f580e507621c3c37d80190e5a1f8c4b6840b08720ec43d8834f0686187c03d805f006e00d43d985ed197d01ee4b6843907622aec5a886f080d701dc445806b00f6140c59888948177101400f823680f701ac44a807b024627d42eb80ab0176034445388b70a762a5445c40d18bae1a644fa812300f602ec3298adf0c1e19dc33a83f90a961f143d880d1081609bc4e8857d1802158c0f78d9084df1ae4192896704ea22b2068c497070229144d140bb8156204c3cf888712ce2ab4446407b80f61fc4153882e80f701ac09189f50bae1a6444a80ab0ca6020403d888917ee152c3d483f9132219d43078ade80f71f144c887c70f561ae42308a6306ca1af45498b23015622f2035c0771116175c34c89f502461fc415286b90d9e01ec05d80d1054e01dc035826f13fe1604005824d0d9e1a6474f841b12aa0fcc0ac832300560dcc2dd864307960b7c214432382b209341908ae105ba0bd406a406b84b201ac21083230afa3a7a191c88d11121ae4283888f108e37ac09e8a950b9a204c19188870faa11cc586426f8d32175c12c89f500ee048c3f882a50d721b3c03d82a70176034466f89f71a4e0cea068c24d083a3a7c6b580d1103e264436082df173a39d452740d1883a3a7c2be824d1ad61ae41be83071bd6223c446826f1a163134068437d8afe107436c85031b822e6c0358e751afe37d205dc7f1054a1ae4367807b051a01dc34c8545083a222c1be80bb10e10df609189f50bae1a6435e89a30c1e2a4c2be864b06fa0cdc30240bb8d9e35d4406899112c626f412186cf1aea221c23980ba8a8b1fc42eb8699051a048c03b89f511162e442a2880d12c62c922a2c6cf134615f432585bd164a064c4108771089b327c43843bd837e0ae219dc895111622244438b4106471044449882f06461e9a13ac8ab152a22c2135cc6d1129089634c8abc82471a6455e84b300ee34140918893111602ac1de41238966341444984b304ea048c11284b90bae1a64444841d089e112c135806b001a0a562bf844c84d710741278d6a824701dc25982751a0a0cd4091826b1126222c44a84b9149e11cc240882f108e221c44482950102142420e826f164a2884438426f849a24ac6b58cde84d709d423985d70d3212cc4fa826b001615fc20f89f7065e114c137869484d712cc135868f0b02062c00f835d08a609ce035800c84d70fcc634815103ee07fc56489f682470b7c03b89f50bae1a64358827304d6048c19d8c210b4a002c226c32f13ed0cee19d801f1c8a0fa2091c5d70d321ac4146827508e6120403b84b31a0a0cd44fa845317b21a3c20f895502462a4c2e08193085a2304461883711522714463442d91260ef625c888886773a2c1de83e9188e07bc11b427580ee089413a807b1c8e221425a888884eb12cc0558d05176107ee0fd807b13ea09d472385d71d021a64417888d108e221444488710816090c1a7833b1ba62a4c201c569111d01ee0fd8077066a089403d8893112a01dc5d889f50bae3a0434c882f111a211c44288890a0e102c19d8a93111e15a46688a530c8e204c40686450f46258c57b871e86770d9400785cd069e1e2a03dc5d700ee0cd44fa81fb1d021f2c211891906760df403d88131b7501ee449807b10e10df634c857d0a8228b4006407b910a1dc43cf87d51aea20bc446884704860a54143807b0b9a0d3c0de82131c0e10e402c840d18110cee7418224864b227454a889e86471eac41089ac84eb093461882f70d8e18c466380f1067509b63f8828d111620bc6ba8871112a221c29a824315260d94633422580ee222a0fdc5d70d32276403b85d7090e2a3a03bce5b0d32175c51a8077001615fc4fb833703f6192c2de81a117ca18320fdc6990bae25e451a8077001615fc11289f706721abc23e89f504da3a7c0fd42258bae1a6432985bd03420894617818d0dc905a60b480ab0a6d09b62eb86990d5e11f413689191cae25e444289f50d9e35d4358828d04e30c8c438426d93ea04f44fa85d71cae1a644bc8a350d5e11f403b800b0afe27dc1b283250a6e09b4442888d04e21ea44438a171032144441a4271869e1f4c4b68bf118ba351426984bf109a22f4604859e84db20fc42b88a31162233c5a1800f142e17343c4837c827b113444740778bae1a6451a8979024601dc09e8581192904f634c85d713ea28d44bc86af024601dc09e86530c861ac413a826d04e231fc0b08a93051a11f472b818b13ee007c72281ff0ace1a3c71f867f1cb606342ac84a90a6e0c0c1e58403085a) (ReplayFast.packedGroup 6 0x89405586b510ba35d44428e4b04e1100e2de81b10cf9033621580090056033212ac691049e09521f1c36f10110efe293879c86fb283c21c8b8110710dee442882f10ba185444443398cc6199401741798af605e2136ce4b10b909561288d2713ed089e449888511160cd447442198a222222105ce4111490666327867a81eb175c07a4171940e13b4709837c82b7221c208888881eb1a6435886af01ea056c682817108f60aaa0b8c69902b61b2468280f5077e188c50081990c6203bc61886390c1e22344a484030416101c0b885368417211c44285cd1331077e422823d1085066634c86af0d6203d41df815b0d920b7c6828c310c46280459e8473051a211c42e888d110e05b4444888f10e210442b4880b0ec22a6207ac69901e9042e647882e81eb0efc0ad86c9153a34146188639140203d4203845f190228040ad8c31077e18c43648d0502160954311863901de03d420381710671013e027800c82e312bc25583ed073a15fc544410b81ea1abc0ad8c31077e188c23b847d0a6e0f8c291851f031a19544f5802e81eb0efc0ad8c3104aa188c35786b1051a320450080f508ee35d410c40f5877e18c40ad86c91862095431186af0d620a346408d0503460b7c06b860f140203d42438457027a22346ba89490eb61a1c3ca87210ef625ec3ba8705122e222c1138287050a0aec15c803b0216053410581990e9e1d4439e87490e660dec043888504da2df40ef817084db0d3c2cf40f5877e18c40ad86c91862095418e8c811a0a03d40778a9d0c72280459e85e308be14f4347841f08420034049812b194e289a12ac15b18620efc31886c901ea09b412a445f88a630846238a8884db09b4601892484db26ec0c68ab084ab2adc3be8254844f127c43942198a6a21c20adc3bf0c76188c50089fb158a056c33682190d2e2adc37086df04ae086c29f823709f21df210cc3bf0c762b143b58a010c4627ec113821909f21a64640826c843328041df86230c761dac1138ac50a6e056c336863101f603c425986990fe22a1409182370436086410b81ef09fa308c2b3868f0d2215fc5cd8365009e28fc03c894908be19fa3b3c98710cd19fe430889710661cbc5b842278d3619fc1df863b158a1dac500862313f61e9434d86af08f619fc15586b082b70efc31d8ac50ed6280431189fb0d3219fc0ad8c8109f2089c19cc7a504d9089e1df86230c7628044fd8699156e089c12ac2550ca6095e37081290dbd0956017853f1905089e587892082b71a6433f86b1077e18c407b80f10c762b143b58a010c4627ec25982ab0d5e1ac423d80a30a6e089c34886930472056c6b2825513ee00341b2836d1b0e190c3298655168214f4095830704ae32bc4a6872e84af216446888a511ae24745534227844e002c2bf8695067227da113c767044e1a3c2c08a3f0019089e34a8a6b13ed056e34882570ece0fcc2dd822702b519fe35783bf0c762b14500862313f62af44ec8123156e121a27ac88508162222278c82311490efe34c86c50d8e03f435783bf004207e433f855907d10efe07e801f09e213d41df8e8b09f22af41804a018bba18cc5008bab0d121ac436286c701fa07e401083c3077e2a940d98e8a975718cc2ee87a6940318cc2ee867f140218cc2ee867f0d121abc36285591c920fa2500ca0117652e4e11382190ced2e463218c6c97030d3c4184b7389da1b325b0c2a31bdd2cbe4308b2f0a1202ac4374b519672109a532c00b0af6393a1aac355004118fe2ba8a648c7b093c6c242fd8c7e0bf417f863d15861b1231fc6c70d9218fc561406780ce0032290c63f0a412cfe5008e8a937714ac4dd4b2387ea14fa0cbc5770c42065a4ddc52d005d1d9e1b98d1713750aa6154876688bf117c3ca4b11801616041f94b0d979217041f98da71bc52ba6213810695c32dcc35e43478dea0d1c37b4add849a0b6a4e9c6d713a6328a56ac60707de182a55fc65f16212aee347842508462ab6303860d07760e6a213c427084a003254ac06f01fa113a057c481054e01c40574a358f62258c5eb490785b60b54090832089f3221448c84b309f2001c51a87a514fa221c42e8907105d29f615489ae8f4b2214746888b10ba2224417823b08162df43cd87a50e4625ec64782df0d8e188c319813c946b140c51a8a538d2e1b7c37182290632293e490802e946b28d444a4a41836a19b42de4a3592322224519c507111528b611d8e8e8e731ce45554a2198ae312a330c1d71c2108ae25c8b7315bd074e017819f03a6198411545258afe0dbc0fdc2c50a4a354c0fd82c4942f332c68c49ef80e613bc22741ff805e068467e418b83fe062a4edc5631d3927162ea89c484f31a3413c448d891a11aa4e2c575175526b63f48ade92d3027c302495b818612ba4a9c05b02da0a3c11d8a4b12d22d4a4a5c4831509251e45084bf1175195632b8654923f12242b046558caa00ba48ac57d172509b629b85d70d3209b2489c57d165522f603980208bd31fec4b187fd0f6217a245cc959164922de560835c914f020448a8a4117f505460a881a0913301c423f837c90ef2fe44a58bfa909b059c0008c0704c203945b04835912a206605588888fc7172435245ed89721a044c887b1192217b424b47d78daa085436c47a78d8a16b41e18bb289e71b2427982b68efb206c37083f50dc5))))) (q (q (q (ReplayFast.packedGroup 6 0x5842b382e5172e02045b284730b0e1de42e9890506ae0fcc0c98c770ee61eb41ed807f06ce0c2400241d993620b9408f889513221b0c30785750bba2b9c2d7828d1711065e2b387b2823f047c3328226823f222c113877913220b9435c823d0dd62bfc64386c10c1e0ecc259811f0b0e07640b081e9154a065c38b874d0b86068c0b9842d028e26946a541d993220b9437586c10966257c11389b1047a2a6413380511112096420e844f090209b208fc99105ca1bac3608c8707662bfc3bc823d1bd6179408f8c25061a0c3a08fc9910dd60b944af888913221bac6438deb05ca1b04259860f044e26c411e82b3083a2fcc2c7826700a2114c550811f06ba2b342638dc1003a007c4cc8cc90a920fd463281d915f5163e4c886eb190e0b9436084b3044e10745d185e507662bfc4af8779047a059c2c787170df61d643a08dcb016a12ac281830d16d2379401f8b7f070f008c05f42278d9e264435c825905660e1c113472588ee120c4438725105d0e1e44289b105ca08f43f8894b051a0e1c41749dd851a2b8a194c57d0651276e377895e93b3163c5bc41838306270c2da449f9b02127c11684ae93af18f434a448d8d4212324e9ce19009d26f64c88c5e9333152429f84a8931715b4124c2490e45063e4c58cf3031d262e70b86c492b7360407e80f912b60e64027498789b2033c2918a0887df019422842cb801616141f74219910e086416540c1811e03024bcc33500d505f60be802092d70d5c1e4469b81ea0cd2048c41b08e61a6c683846d024e02424a6c065089d240612682a703ae240433043ef8c0e182c1f7839a926700b46d34783805a00a429f8782923b15fc2c0827290ef020443b43dd8ba60f7248dc1550d29244e033804e91d30bac5798ba691c70d5c31e407b84fa01ec14048358a0a142441a48df882225ca411c0610002396237fcd9d0db901ee348807b0c7919262bd864884d31bfc134480b897236923ffc5810d291fd64dd8e67005d0cee19d8820897731bc64984ba81233334048835d08a10b6607c82d883eb07d416c4513898a1c4a1bdca8500ee2f2c14680f50a2611f424180ab06f506be2ba85d30ca6278c5bd81af1b4e2412289c5130d2e1fb618b83191376293a3e0cb8316191efe1218b1c8a2732144dd8b5c88bb1bac409882115ee1c4203fc4110a2601fc22e4019897e00623d2c4c515f91e7625986ac8f2b1044473477585561fc23b5c69914a60f9c7104751956a26ec36f474f8ca6246a3a4c40b069e2ffa399c655136e13f2390c481150909161228a9a81171a843908d5308d2023404589da8e431a8434788e3084d0c8e1b783710d420c8a35ac51918c50eae4dd86e486ff090c14b80b2868f1a7432985d10d4631445c98150826b15546d3844a802f005c1d983ab068e0f541bf4109821204d2343c6a51326317a33fc2930476044a338c531026510de2c884368cdb1504139466588fa2a1232ec47712a119262bc82728c7711cc34d80f51d1a25ac136898a8707059c1c18ba08c2b17244f645f589a6170602c83748b731aa43fe899109a206d41d886bc8a6f143c084854c8a6b1ff41a78aec803325b400c8bea87071a0434283828a4b1a744bb85d90ca6265c3be82570a4e26ec06689b7156215fc68b84fc868f1ffc2cd859902ce0d1a1dec57f0b020102184c2430df21bd438f830907790306060804e87c311fc22783e100c913e60628694821f28f408744f78d9e39da263c65112650a56005829482f3002c0bc40cb819617d225dc427163d127e6c08d8e884b192c4894421884a149220fc8df171d048e112812281ab197452240c5883e0352006c0c500190306060800c8197032c006406580ca0032031c06300190136026800c808b011400640498092003206ac4210019010e021800c806300c4006400980120352049c0090125117e66c888888b3144c0428aaa879332f43e0432580a22faa181c4bf0e110ade44988870b722b7a025c04b01250a9e3fa8811001909be19288c8818f031c00642518812275c35441b9881226820dac40914ee1aa2059c5cb197102be6928d3881331fec04c89630fad025603882a7090200540598a57015e04640da826f012a1fb412883591772277413e41b5815e0a9c2408a57023212ec6978094831f1b2427b82b6804b008c01286488117022c5ce40cd8252132a034c22504e20aa4215801308fa11cc2ed869901ea02ac0668b110372063c44a8013036a08cc588823503b602ac44983351bd601a20d9c65509f901a600981b5046a338c20e81b3004201a42de83f30b82195419b854880d32e7462380688367004c0da823519c608cc0d98a41077630dc26a8cc8836727cc05581b30d2215fc48383030792190c27e8d170ce90f264e98870836716f41f9867106a60f220c7c1b31d2a063c00f83e88373176c34c81b8819b10ac13882a90326217405580f508e611f4449826d019a0cd444a888f105e222c44385090102116463b87110ee2208456541b9837206dc5888235031d033623980ab01ea11f442e8895112620bc445888701021efc5248c7680eb107406684b11b3601d2215c5db151d09c605586b504e23a6411280f51d1a0cd45de8d751116389440f89bd110d09c6055822504e2176c34c80f512f20cd444688931c46204c3cf888b10ba221426484c684e3) (q (ReplayFast.packedGroup 6 0x1a6464e80cf01622eb4348824d1ca61784069c1450b6608040fa40b1883a04a42ee83f480eb107409480cf1bc201d406983f50baa114450483f3024a046c4c380b11af2122a069c0cf02523784092841d01a619bc1ab8621197a207402740b19b2a041c1b78cbc80eb033c0948a091bc20fcc20e844508920fd403a85d5002a0ab40584075883a033c6f08a0908920fd422284e5192631bc03a83c90b6e18aa1fac02b1ca625f42bc8d4e87e713846398187187a2934224864912dd0f7e30c86170e1d0f6e70c846a83d30d3c49f859903d2371a1d5c88b106a221a1c3c5c90b9e2142194cdeb15190c4661f83b905950c3e66588bd183d0b96665820484a32c9444a41e18c1a0fb4556403d90fe21d4128887280772d4460c40278ef2090c477892f061a07b457c811307be0ea4013803d00761d643d98ad1058207842f942e397a233a204cc6ed01310b6e23f842909da06ac44c844b152a2ebc18042bf8dd612e456f86c1092e12640f583a701ba3092141c9cf1556020c4b181b90db21f5c1418b6a85232cbc432428f8052241a133c82f110e2214444845f0e11089e2d8832f126d078e4c887b1092e0e0456f860f01a907662688b56832f1a740bb41818d1e1e8a0bbc751156a19643fa4173800a25fa0adc68b08fe34540378a16829f172435540cd819a047e6468177018903360388c8d0302345205fc621065101862a785210c5216b46e183b71b462b14104405383e62b0a01fc1cf05b500e64e186371ba1008e3838a38800b033444a8023007e26441728005019a351c36089b104b234445a285c300a6047a011c99105ca00140668d470d8226c40d180231b2e0b8a011c991000a03346a38c8705ca1b041d9803903d21de411e86fb044e1d043d980bf06220184011800119fd02fe4c882e50d8200e43bc8de51396051c24a8022807f001444840238072264464381e905ca1b041d987170eb21c4c3a586fb0e821de411e8173143e372c01f80bf004604340ad411f85c608f401c899105ca1b0464383b3044e1ecc0f485471362098c21980610869014e01c89910dd2321c0f482e50d820ecc3bc89b1047a38bc186829d1396098c1718c2503b210cc02940618072264464381e905ca1b041d9811f0a2500e606680051a8e00e2029c495086900e64d8823d05ca099c54c87791322321c36083b301ce014c2c3803900c21bec61287410e5a053c14f87b30bde0ae415f810d006a065c05f414f93220b943608c87076626c411e826700a6161c0738061184a00e406680050ef2053c46d41d99322321c3bc823d029f1ecc18685ef1bc901864d882e515320a4c4c88005047a1de418780cd061a236a01cc9b1047a0b9413389910d82039c6438a990ef210cc01c814f03c60c3c15f810d092a02fc39f872b00c1053e01c843301ce0ecc37d872d00c1014e4d8823d05ca099c4c886c101ce2a6402984330072053c030c29100c1053e4c882e50d82321c1d980cd0ef208f4393872d0e761bec5d181e3061e234415f8311092a02fa029c9b1047a0b9413389910d82039c64383b3153200143d9814f053e014c4668bc51c05053e11e8991190e37ac2f289b105ca099c54c800504b2053c6d988cc832f2fb4030414f93220b9436080e7190e0ecc3bc823d17462e8437d87170e821cb43ac88231b9612fc4c88c5f05ca1b046438779047a10cc02b87b3017e04346f289cb070e053a08fc99105ca1b042628c8707661de411e81d9023d056e5bf8de4823f089c3d940cd821602ac4c882e5023e183c36184b3019a065c0ad83bf08e219ac2ae419793220b9408f860f0d8602ac35c845e819b08f408f81970f66159c08589b112ee14ac4dd89970d3a30ac06685d1108e38bc4464197847a0014085899105ca183c36186530156251c1df81970d3a0a3c29686de851f042c147852b1ab50a3e34e810b000a00bc6158855051e30bc22d84cb0b76031437281358aae04d2147c00513621744466828f0fdd047e329811f021608f415983bf0156222444384110f6615a434e8997111a1b7c3be8129136e314208fc10b05ca08f4447864d077e1de408f838101561ec435c8889110e10443d985670c0e06ec15c83070dc21b941d5868b0a0614ac10b849718363664259844b08bd0d9e2bb88fc821700146d0810b015600144d8899105ca321c360860f0fe62cec149894302c21a8a0ecc495082e051c590410b8156161c4c88005021622ec45a86ef190e37ac32682e50d821244259860f0ef208f408f81d9060e37940dd857d0c0d076605586e10dca1a2c1f68c1b05260e12085c0050d7236b4085411f8c1218140dd868914a20ae2085c99105ca257c4454005821626440ec800505ca1b0c6f5860f0d2e0dec3bc864d0a76047a085c23d05ca26c408581d90d2e12cc1ed83670ca607621edc47315422774359436783b20dec34b82b3124a1b84184c1290efa14fa113c1e91a3a276208fc3670dbd042e542888505ca26c408f847b0215047e172811f000a25b411383090d720dec5d889910d86183c6f586970ef2274432683678dc20c1c0948de50a7e06ec1f68608861322fc45284f1097e196c21c4005800a089e05581d9823e2252002c005111101fe2b180cc800b047c5b288950d2e0dec35c81d9176212e42398481115220dc208823d0f6626c414889430296) (ReplayFast.packedGroup 6 0x246444484f508be24f421f825d0d8504be0188077111a0d3c087888f0ad237ac35c842f04e2089474c84f508be217474287a10f3e245c409859f0d86096c6e9407780621a6432e80310d322544241882f110e01dc42e805b0bba1ac41468409085e08ec040842b06ee273c6ed8919025d055e434805b107504be1bd82191129043e0188077021e1fc2091ce9b1ac5043e087803112960aaa087c03106f6225435c842f0d3208942be85db1caa26bc357885d08ee192c5498403031a156468b830b04cd043603b80308207181c65a867a81bb0d3c2e689f881771a6450840318bae02ec217810301ba00c2081cab7006102ee53e80310bae2a5c23d80ba81bb121c54b4031885e222c0188889123221c444a86eb0992048c03e86691bba376c18683ab102620346368e8d0eca1ddc136810f10b900c608188250f9220843cf881f08160fec44584c908721774264889513223244283840b0f62125c1d386eb0d8207ac24c80dd0c1e161c1a0870f057e2a942d6873b0bda055c2bc875b00620ad405e812f0031040e44583fb0206102c264810d0c1e29bc1ee410d912a141c37587d70daa1b6420584c915be08ac40683d90f0a126408688eb0e7a24bc21d80db806a036c05e4103912a141c20586eb0992040a1fdc88b112a1bac21783fb111224646ba84490db20eac6f984c9092220343bb88130eca21c42eb81231bb601f442e810f1052392a1fdc449112a1bac264840b0a0e223455481038f3625b43cf87850f8a204c24c854d19221b0408181eb0fae0fea224c8950dd6132440f8991092211244444491885e1b0448c81231bb5112626488950dd6207c4c889a30bca1b0464881eb0f6220843cf840b0a0e125c24c83a701ba2aa4612444580b600620a1c0f3028510ce07a889288571e6c3b08b8a86a30d4425e8a36885315445e242ff97c61c3a10fc21f19ed02ee1bd865316620bfc05d424f849e31621fac75711d50fce02b805d11ed0a7614e816d12ea2e521f5ca071b5906d625981b487d31bac70243cd8f9e32b21e4ca9100fe300217fc02d005214fa056c0fb05fe09ea044c139011202b21ddc6390d9902ee49280bb07ce347a1cec699049a075c27c438f8f1e1c3a1b0c6310d950a3e062845284d7106c4c74269830a2f6a10ec24f0ffd07d61518d3083a309cc227411f8d26047a03dc0710546061403d41b79d160fa46148404835f1a2c0ac80c481470d64051415d8aea1a645e58653035e2dd41f2840282b3066c588401b803634cc0fb893881a71a3c68080c4819701bc07f40b1824e280a054c8b108e2231a053c5790af6018a051c6350b69024e61d8e0c80eb03a421a402b883a02ac01480cf130e01d4053800b016200ac126821d025228246f084b10966138c179833d066a2b7434a81f10d3209e4146889306522242015c0b1014e002c067841d0056138c2a48a09093e0e3c0fa8cf9079900ae05880a7001601d44c380cf0052107405580a90126140c094821d0d2200ac051881f1322032c24f844a81970cd46df40a38156225434c80a28057029c00580b1019e00a40498129043a1a4405580a90a06225434c8987066a01d420e8481112600ac2a484b3134620344b180a380d213dc0d085d7130100ae05880a7005610742508a9f08a607d400d8c6e812700a406780b10152032c05588950d32261c19a8075014e002c015841d141212c41f584b309ca2a7c19e8093112637ac0518481028604ac18389d50c86175c40440a38d3210ac2eb89f68127024c24080a30b29032e20e8d6f07d6341a054c0ab0162261c19a8075019e00a420e80a91ade28241f584b30d42261404688911b7a0622058c0a7083a0d841cc85830a92338c0e78db504022f1a054c0ab130e01d44488d7b066a033c08080a90a0635b450484b3065102a644988911af60cd44ac88951af60cd427b888f10ba1aa43fe89910e22222a051c0a301421142053c0a7019e02a46f081cf141202ac65e8bad051e263405886890c0e190c27182df130e0cd418384b304d6224a058ccbd014e107448540a9814e32f420e8129024e32840e88548814f32f4067802b083a353c09482dd01960574495841d197a00ac6a78129194215241ce801d019e0b74065815302b206ec6a58b0b0a66261c055845317ea029c32180a906e6034c27e40a985be01d4067899f00e2224c6f586bf102626ac62440a78156261c5fa841d019e352c229854907020b7c094850300ea09a4053899f00e2224c5d28dec814f02ac4c38bf5083a033c6a5844b08a601442a4838105be140c03a8c930152029c05880d3036d02c65b68269070e2594058886e84d3236c46987b90bfa1b52069c5d9019e352c16f898716da02ac5fa885d083a224411d83848163236c468885902da09a203ac0cf00561074058807501a632f41e48bad05ba1a246718de10a92049c0e8839d01960eec0a98e6c83a3033c16b8bad072607444ad802081a7034c31088f917e6073c67140d386ae15e400580b100ea033c014821d049a034c0fa8de081a7394c2ea80d283eb002c014841d19c6076c2a48453178e0e3c67c8c448163033c014841d0d3232740588ce31bc2152409481f508a60f241c783990042076c07c8bc6879332741e480ca83eb10741ab83c91a9502c634c80cf083a02c41ab8cbd079219bc5d640b1883a))) (q (q (ReplayFast.packedGroup 6 0x8ec44384110eb6159c2de864309ee03de05d889481e7003444988891bd603cc22440d98f560362079c8130ee209b4684804a81b31044531875b0ad220ea065c43f110902ee34c85d70ca62cc456d8e210ed6347c5e5867d07e206c427e40a18c1e0e04570400d81ea224c018800d1109024644284b511150036325800c80970a247488886803b32f43008dae801b003434c8b39018a02840e781d501b21a4465e801d08e6012c05d80210fee0d5c197846d08d2024409386991d1a07fa05dc3c70789012e30288e507221fdc010401d8142036416982c7197a1a4434c800d167202ec0ea81cf018a007430288e507220e54010802f0fee11f4240804b121e14f409580f701e6114a00ec0f501b232f400e832f0142075407d802f05a61a4434c800d167202ec062811b08a6112c23e84810096050c065411b81b232f400e832f0142075407d802f05a61a4434c800d167202ec0e780c519960f1c08d8021090203dc02580cb871204aa00ec0a103aa03ec01785ff0c1e036416982c7197a09343488699001a2ce405d81cf16ee150c1a9802101ea224c00e844314220aa40d089b2803b007409b80ca803b222434c8a110d3211f422383ab01fe04b400e86e70d36112440b87c9136a222a07dc0d9197a0db407d80a10bfe036416982c7049a1a640068b390176073c062843303c2243c09f41e18d3211f468a8a10827f2254444860f0a7a1a6c1fb844907f2205c3e481219932222a07dc0f5014217fc06c8cbd049a1a640068b390176224c307869111122cac07d806f01e604fc0908886827f1a642a184471421048634c836507e20f9437383b7112a1a6c5788ae50891046e22587f9078e0ee430240d98d32003459c857d09f102ee0ea81cf00560844671802f07da2eec1af82d318b502860068b390d32028405d86911cc632f205dc8110f7a0b72050c00d16721a6405080bb1022010c16e40bb817602840068b39018a1a441268cbd0c1a0cc4225848118de135416c40bb8142003461180d9160e2ce44e48607187633e43488583008604fa050c0bb014203661e383b90c11028600680bb1846028205dc00d1672031434c845312d62bea050c021071a003401089951672031434885830aee2c1405080bb09fd028657d8452801b02841688699059e204406c80c50f7a010c006812106722c1c304811b0736306c1dc8452823735dc1f6892481b3028416886990e6a107416788110b0a048419c8aad03c227446bb40a188ee046c05081d70cc2036416580f513e5036605086611206183c16f86990e6a106c0eb8585001611dc18380d90782362c33181e113a10366050847703ae1614005837b1aee192c55640a182361a6406282c31022160c16680d908e60c7c19c860d06620cdc3fb845108da12ec0508bc081b303d434c82c310220b342c1892d0d320b0c40882cd0b06031408d847711120c1c19883951b1603643fb84510e4231ba06cc89511260acc23e848107560cd415584490c1e222c30384b910ba190c443880b01b10b0e34c80c508bd02ee062847d01760e845ac83ee823711dc00388930d320b0c34780c5073a198461d82f51202249c19c811b06322c1c1888c3f076a25e41dbc47d0abd0b0e34c824d10221cd460c8a7f0cda013c09283b7067211ec0e782c3181d11ee56e8609186e30ea19cc3390a2d0ede3018add18760ee41db845288ef1a6420e802b0156145c23b84af0732117a23bc699083a338c6d4845f8afa36ba1d0c0c50902253206cc5070822307441287b7092e12643e485650a9a152c06c8b5b07422d3a0afc58502bd112656f888a887f00c4219442b986a241a193c7550f1e070c19385f8875318842bb86070c0a027c6a440278b0a31ea000c9a70486009c00083a8880719242d38de887f71a042c88c0487bb01c46cf43d98b02344a1ebc6cb05be0e121e4c6e112462422097c64d0c461b1c09786e119f20bec344892316550e9e12086f8804b143c01286d4874b1a842dd438f8ffa1fec4c889630e221b521c4c9970a790dde350857d0cbe0dc455f85bb0326171c67343758a162a0440784cf03ce104a18bc61905ce203a147caf919d909de61d83590b6605fc13b828e861709fc13d824f030a03146e642bf8466397215ac23b15f10a1e2fb85f90ade0e941eb838f0711094e0a381c2834b0394177410f810a0a1c08a87ae80bf10f46e2805e813b1ba411d86a90ff61db44b18af90ffa26c44c887b311d2317c1448287013a20cc2dc8bdd17321eba04ec6a9100a1cdc3fe89b10476016c5168375013a0694087415f84a6057a155c813101a1dc44b182718db20d6a133c65518a1074606281d081130194044425d990a26ea12dcd0319ea2522115c63d054d086634e8c50831b15f434e83c882c71f1c40988211516152c35e86c102c635420a5c57d183105066c68e28825f0c6418b802f0cb2188c0a0892107da04bc30441418c461a24303812f85861b1a08ec69f13722ad401785391ccd043e26984d1136225b421e826504c610dc0a582eb17d21c4a053c0a71a75007608e8a690282007407980f7090231c2086c06d014e24e206ec8050f921fec4b1853680ef133430b8c90806300c403b812f021a2174446810f111e37ac42380dd0fb21c143928917102a1f6c4bd85cd069e15a435c842f0bae1adc14687ef10e2) (ReplayFast.packedGroup 6 0x11b613d827f030a054a1fbc3331511068615885750d3a174435182190ca605fc55781a107ee07bc23642958aea174414a85ac88fb09b41e383b914a9108e65e802f08b62f94211447b92c61c8c2f386d488ef17443d3447397aa042a236cb1b0cf111862ea85750cae067411984fd0cf20ab42d6445f8bbe08321cec39d07821b2c2bc8e7919f1110e11a8d32841b15ec55c400d841a003221fc57906ae16b221bc41b169110ce2ef8185139a100c2da442d80e2326c201870088470f0416e43bd8622041a079cadd1c1a03ca025c3110d4231f4126821d0d2a0e941ca857f00420f04166804b00c60ef40ff841f87260ce4017441d85561f441e44419845a2a7c6b483c6882716046d840fb8bd603ec5f143f78cce2dd41f88b0084bb1a7412e86e28107020c37a4267936e099a1fac819083d0fbe23f830b02e1036634080d887db08fc42640998a1202620e1c1c31ab90fae341843687cb102c5db42558d1a0952057ccb7015d0b2e35082ca87c7123c27d4009891e00221cdc48f07350f262578888878f12ac44443c59ae622221e0c7bd1111031e0638888876f128444443b589c222221d7c4e511110e9627488888743129444440c3818622221cec4a3111103260648888819f033c4444399894e22221cbc4e311110e562738888872714cc444438b8a4622221c4c51f11110df628e888886f7137c444437789ba22221b6c4db11110d9e26c888886bf0e5c44443398a5e222219ac39911110cc61c98888863f3604444431188462222185c41d1111036634180d8802f0ebc00b42b58aea2c32149c29305690c06217837c84eb00b413a42e38d7238aa16cc1c31bb904d61f3813485a71ba42dc42d18b5204fa167c5df0efd008e2e78022859b007c63941af883606ba030c57700c10b2e2bf8d2283031a2c0c042c788fe1182161c57d145508663298218857b1a841f142b781422252158c575139904166458104855f33ac09f42ad865e3552155c4a911110aa6256888884db12c444442258afa0e92003c0070615088e00383ea8443001c6bd4211800e31d20ffc007091900f6003803c83f3001c48f41e3800e35e20f0c007191107460038bf4838f001c67841c3800e36820c6c0071b5905760038cc082a7001c158414b800e0aba0a0c007055904fe00388d8826f001c245412f800e22ba096c0070911048e00388a08237001c435410b800e20f2082c007119903f61c5849c81ab031413981d111e2114205ec1230b7502ae4c880ab1112376c4ed887902162192058cc2108a5028600380b101422242058c6230d8e1f0c0588623025e193405580fd060207e40f98141199e160c4fe8ce48163188c097864d100e1b1c6168bb507920ee466240a1800e02840658dad023602c428183ab1a7a365c1838d8b04760dda058c007014202ac096842d019636b444980b1111a046c1598889026e1a1420c85c90fc61bfc3fe87fb100a26ac17682eb0f621c0c3b687c9168e183c2a68d970e76035408280bd0702126a09bc007015604b421680cb1b5a224c058888d11121f8c0f187fc8143001c055812d085a032c6d688930162223408d82b30c9a222442e824d0d3a15f409b83ab110e104405082a7110a04fc307861b01aa0e0424b87b50f6e1e7c40b82e30d8104fe1a782b6814324c40508026826f1f8c3fe896d1552221420d814a806300c469a412d8196222a08dc11b0162336a08dc007019602ac445842d10e236b44498889025a1ff44c88ddd0236257a096c007019636b4352411b800e224c173857d0d3a02ac065888b085a36b4058888d0c9a22243fe87fb13222b7c307861b01aa181c1c082430236101c340890d043a03d431e83e306de348c2ec82230341046e3d8898b093a1ecc2b58b3481eb237c44340cb932e065c326881b019503662b5856d0825032e055857d152204a44dd89b70442304449a8337155902ee0038ba5112102c6058864d0c4215dc30283bf017502c632685770c42181404f8d49016102ee34e8b750ba2048a058c62106cd01f66f5844880d7001c4484059887210ec02c8bbe80970bcc0e38adc806334bc1e183dd191a343461d8cd4800f03d44498031110a03d444985d70096259c390818d023602ac44484b900d6001c6ed80d9129205744468deb0d8602ec409404b800e21c4035804b0d3601f407a889300622214025869b112a001c07a88930c7601ac025800710e20eac42e812d125d01ae07a806a812b0b140588d5280d70254443889300962adc34d806a812b032c025809501561a6c09b4095812a012c2eb8137031a1a6a04ac13f0552025209fc9f5000e046c41a888d11121044438888f105e15a450c413781ea01ac449412d800a207a08dc04b111503ee05c82bc81ef00143b740f382a632ea006c3f50385001e065800d000e036639087748177036444340698972222a003c007009719940654007800e224c05d89788057221c531882e801b089400685e30195003607b800d005601a406585db0d321abc23e80f5112628c4079885c8057032c15480f51126176c34c86af08fa09b405d8335110e217405d88950756032c154800d0d3208ec0158821111e1b5422e888a80571dc43d5804b032634ac379865506ca00ac578888881e7032c15480f5112600344448deb089203cc0c9880d12c6204c1d585db0d32)) (q (ReplayFast.packedGroup 6 0xe1c35587fd0ff626c43b68261111a38f40b6856903bd04de34e87ec81f303e400681d109da18cc24140f980d600340e88c171a0600340e886310442223444785c90ad2340c42e88ed10e208f427681ab05b603bc2b980e38f2a221a06fc5750c66038a006c00d0aea037c071cb87094d037e319800c80cb08fc1d3400d801a01aa023c9770ca600ac2ec89b90a7208cc6c3400d808e33d4681800d0836252434e80f9044221744cb8653140e26e412b831b05be2b044db82cb06ba10141c28a051651011e00680f919ea00ae34e8997061225da001c0030656037a006cd0301f20034015889500d6011c185402b912a01ac006830b01f225540628d03044233bc35487fb12c6380442e888d0b9208ec09e8794801b2254035802b001a340c07c8047844228cc45c402b80d603e4681800d00560e5c0238503044201944a4839310ba193c311849f0d9622dc1eb4065872e106459284750675003644a818f00d6340c1108959001a019436a87d701f2340c015822101c6222c04b842f111e217444686450ad217243f187fd100a1f4c4d887c90b7e12dc1f6813704d61c04259834101ba166438f84170bd104de0378631095104c635082c508d60dbc2098e1881c7019468180f9001a222c11086a9100a1fec4b186d50db21f5c3e487fd0fa6223c42e888d0c8a172425b85bf105e04c418a88fa80cb03e4519800d912a03e40158d03072e011c1c9841f00ca00340354065872e07542588623066233ea006cd0301f200ac1cb804706720e4c006844f08a61194566822d090e0d8431882f9059226fc34a83c1169a2cca006c02b1a060e5c42e800d086e01bc1b08cf906a6104c032400d80a2340c07c8397008e140c11086a90ffa26c426a822d07920e044468c07111e340c11086a90ff6258c36a86450ad21b643fe871d0fa60e5c15985c90b7e08ec18a83d7001a1da2023c201078e0aac23a84d5159a0842015c8950056340c023806b04421aa43fd8963162a2c92023c0e3008e2252071c3970f85011e03580f900560e5c20c81371a06088435487fb12c6011c2298acd01c30aac2818b24808f340c07c8221072e1064223806f0c622c941cb82911b9e08f41eb402b831e22540358047072e2b140ee84b301f2340c01580970442256426384990da6085435488050f92223c44580e30c8a037425b854d11d6038437b40e38442256426384990da61aa440287c904c6222c06e84b70a9a038c3a3404781f2340c02386230d9633e417d806b022e088435487fb139e078c46488b309a610443258425004e0e445a58acd00ca114a0f1c2210d521fec4b18117098e1264183864307220e8c0f1845287472ce403283a28723160c1c88604874704dc22581e3959a109208bc331079203d625080cf0c9d011e0358047022e114c1a08d0304421aa43fe87d310ba223c44685690b9216744fc860f0d960b7c131825f01e9045e681822100a2045c037836105be098a08bc0f91a06011c015c2210055011e68180f907de18c41b083f7089e114c09b8acd045a26fc1558117019e0f041d18b23008e078c0cdc5d903350fde07c83ef06c20b7c68180510442098a0cdc19b09f9098e35487fd1362217411d826287df03241168453089601bc09b41df9096077c3ca42db89da1b2454e8c1681f303e4035425b89da1b1423f84cb05b503e607c854511da21c468184ed170a1b140d58a9d0c72096c16f885d04421aa43fe888d07fa0fbc20387b30ad2149442943ef88a6307c2d2869d07ed05c620d869f08e2149c25d40f980d603e41f7847f083605c21f7c8ed1aea03e444a84ed170a340c476894907de151423f84ed09be13842278455097a1b12270c8ed1a062524110805100de18c45b982df1546251413185c70ec219dc4b186431be5137e3b38b6710c108061858acf055503e627688ed040203e40354201883611c40b840f99aea340c11086a90ff6258c3b6835b0db2140c26f830b040103be18580f901de08b422944df97f2221a015c88b0d5228ec01544dd87562c9226dc6a1043910661858419089d13664ae85a08933307436a8507115108b61e4822d078d107620884c70a220c1c24c80b514b11066185841d0832112a18cc3190011134e28285071165132e25e8454898f26245fc88a88163106c05844bd8666308225dca5f12e229d2258c64f19c912be3678d75075622342e489e8895b01ac3f1888c8957168c03541158dd21aac436829f107d044608a811089531b1467986c6894f17445d942018d8a1b2410082ab12760f1a252c35f0555128e198860a8943032424f8b2d0781127e19a85830c090f9e2c08a8286e30dc41f3420d8aea08340bc8e5105550f6e23c8d4d084e122435083da87cf0f9c152448f8afa197c247449b8936181224ec605071a126e1988020841b0c2c21f820d0451125e2cc85a10ada079c6e344958d42022c191846a8923030c1e3417982f20c7a247c35f0c0912362ba876282b302f40ac87e7063e0db4155448b86be0e24155448988f21082243c0c9079108a61e083c68437086c114867689071b140ae42ad855a18fa124c2491a7d1206005857f06de109c19f436d86da0dec01043559b4623fa19bc0c905770d541e042a986261c6a0dfc0c3055102e619b87e0816f1dec41082bb057202e405b85eb037e1c3c36d85150e35) (ReplayFast.packedGroup 6 0x55c5e14091939e258c4978d92810f0dbc04a406190561c64421405381d2135a026c85f08122182023c40b161100ee5b182aa80030804000806a80570fcc132800d8b160fea000c001103200340fe840b0d3a00ec026822110ba265c3298977023a011c4dc8257129205044db8387002a1aac3fe896d0f662974231846710c6222c25a8300801b0134000802b000200ec110869d001a159c341899712ee0c1c6c5807f19fa171c0c988f30d55003600680010d9e05a401d822110ba20644cb865312ee0c1c6c583f104761ecc071876f0b8e2782026c06b000234a40008819009a102c06581970076252412e881b0d3a088432989770a4a095c28189b7070e1aac3fe87fb0f66273c3978a7b14b90136000819700762524367800d009a34a40b4404d801a227400080cb113e065c01d822101661494424403b80d6000401d82fd0c66068201dc001014200ea025c40b12da10e41a4843b027a1ec43d98243009a1cfc3c880db01f900ee446803b111e000472d8819001a21c4442840b06fe011c423403b9a0a0bdc12689830c62331c07880f2802312d4283840b0095000603588950076088400080110bca014c0e8800d0159012e02587fa807701ac44a803b0002014c0e8800d00c22214445809110e2102c04382f7049a1ff451a87fa80c30004008803b00a607441598b5500c2171c51989e8807700040088053001a034401d806b16aa074444a88850816222c4468507028a27a42c48b6881a301ac0e8889504421794056ca330d521fec442888b081612d4025c0dd195500ee0358871112a0934008862318fa0004029800d00760a3405683e30772109201dc0110c4631f425982f70002014c0e8803b0d5225643fe88870f621072020c64b009500060358895001a014c0e8804104421aa43fd8963002217940688d751be62c94094850308ae0c4444588710a1e0002068c0110c46192c2be86050662127c07a8bcd004e127465e8cf905ae26a41d280b0809b1a1412340418022188c029864b0afa123c488849f0c0e0cc431e8bb504120e941db83a1026e12740e681f103920c7413f802f00c601040a1812a802301ac02680110c66014c00680d1112a35d4442863f0682222c0a2c40b131212d452340d1809a004404387fd12da0034442840b002218cc029800d0c7e0d040488438810f18cc02981d10d52062414682210956343c73783c304d101360268567002218cc23b404d912a07f4008863300a607443dd85d10aea18fc04382210d521fec4b180d106220ef4350848d02aa2a7c02685030726107c03f8b250caa32dc1ce8144809b1eec0aa85750c660aac13683a5072a0134167829481a3221c654885c810f18cc31f83410ba20ac4043805303a212ac35487fb12c60eac5928887036a31f2043c2550779012e3508c50802301ac008889480671f4c06885bf12da15a41c1829b0f6609045df843d04be357a008c05303a212b40088053001a1ff44b6888511162d7c4464011911a014c00881d1095a223c2b480531116003444281d10ffa1fec4b186d50fae2c9457b8645031e23ac443804b0442217411d87b30e8a17241c1401180a628cc11483110446143c28685090a06014c0e8800d110a223c44680110442217435487fd0ff6258c3b680870dae1c744d88569062608ec38a86fd11d61ecc3988793081a1d145098167180e053451680330511021e44282210d521fec3b687fd10ba223444785690a1e143428485030da6191c38a8731142a2fc403c81ff010d0046447831100a60744006804b10e235d400888ef04932084119c9ab0959004644688850c862f8c385824905320a5c2d180bb0022176415282330959092600086a881a3184c068423386ca200c2e4834f0f1900063fe87fb12c61db40f6800100f207fe04b81fe8453014c1d5422380a6222a025c31109b6012c17b863101922c0a0fec00d110907ce1a5834304921c3a0eac6130b7e28f450e40b982da102c2b486ab01661ff411f82410fa625b42df859d01722efa068c5bf0e1d02e620584c11aad014e03580b90c46192c2be86070f86014c27940b991da034410080b9001a396c4478885111a217406fc569173d02e63508e5b06ee0c441be80df078e07cc05c81d5058907ce56083ba83ab121423740d183aa188c72d822311da15dc4a786c515822b0c1bb81f303fa2b5430580d10735088e0ea8e5b11da25246ba8221001a21c4442888d110e2174311864b0afa181c0dd8223029e10243fe87fb12da26c43bc87b30eda273c1a88a3d0572116417080d884470ddc3e14129929208843fd89630eda37cc4d388850252221a108c5d9020507560ea82018c6617442ba87a683c7227c2b4889c83bf033c1c583c683ab003472d8221111e2214446888710ba10242e485690476239a0d5c885111e22344438cb110b900ee350857d049a0bdc60c803b084e075c1e5418f88120a0a0b8c38b005d00ee60c803b084e35dc0eb8aba827b102c19640858a3202143d741378c5e126a094c10f104d03e626085c081bf0df41bb8311055502c618f8228801b02c405080b1001a15140e840b181be01ac07c8137001a265c4bb81290ca61a74681822319ea2b04015877d063610144db8b290596281454e80b0826f03e40d582df02e2340c42e822110320974183813710e208f416d852504b6)))) (q (q (ReplayFast.packedGroup 6 0xc3416086d7041e0712045c85d031e231435387fb0eda258c42382930c3a1a9c3fe89910f4a186c38b875f045e1c4c37b86110ff61db44b18803133605b40d38ac70cfe065435d88eb082e14546554079861a044c147405f92c600ac5f18c1c806703a42cd872903ce10d2015c9cf12c610445fc8c1d0d6a0da410a81c0801b01ac44282210002003401588cf020a358446088670d521ff43fd880512da26444de89630eda1f244d186c10d7a179405082eb184a23441a5855301ba2a1c220805b05262982015c00d10ba00040c6818f0b921aa43fe896d136226445d180330d0600aa019c6a90ffa0e0c019402b8d0215b42b581d90055014e17686ad01ce2512026c0c9160e03d2019c6a50ffa26445d187d30d0e37ec387829b12e609045df8e0918a5008e16f879c802f03c4352400d80d6003440c885d0142065c3298221002e22740f188730b9208f43ca83bf112d005e006885d0442065c05088190816005c00088cf156618b44404017911a217440c840b0442065c05089490066001464b87b2801b221402682210046003404b801708f201741c386ab0ffa014c002805f11a221ec374812901a1017e0268221001a005c011805d070e1aac3fe80530ff61db44d8896d0fa6017c32d885902da0f5449f82130d762e9a02fc4790d42025c374812906fa0c4406f813100f239fa029c001136225b43e988cf16860e0c029405d8d42192c2ec82c307ce0f6a029c00110ae16ac5a983d5127e084c5fe8ba7076607ac1f94017809a088400b805d11a222ac37482d31952021435487fd0ff625b44c889b112c61db40dc8dfd11d2014a02ec017184e005c02682210d521ff43fd896d13221db44e78ba318be0174459816903b208ec654810f01b1017635487fd1322317c5d187fb00af221c4e7876d12c6102416981b90d6a014e37b829311d5005e000804d0442003404b88b1119e348411d8b430b92053c3a987fd10061f4c4b689b117421ecc4f2843d0ad6017402b801707e605bc5d381eb0b410136000886d10de1ba4433800d012e014c3fe87fb00321db402686a108f20df418880df026201e411081ed10b5013600089cf0eda258c04b886d10de1ba44c8896d0fa621840268dfd0d6a076404581a3044217241a7805f0c3a125c35f408b9086088400085cb10da25b40ec886f12c6273c37488610d6a26446fe876d012e1f4c1a7805f0c3a05ac2d0405f92da1c4c06c872b17e2017a011c0230442003404b809d08f202e46f5808b11a21ba43548bcf0ffa21ec00c80d0811700340118221013a02e423c86a1012e02540d185d901160c8c06f81290dd2235c2b480fc82531aa4078c0190ff902e600084790d4223544678ab3017217640458323173e037e1be831108d502e600088cf08f20abc42b813701722204068c37d062204c204ec00102ba06aa04acdeb070e1aac3fe87d3069e1faa011c86f000221b4374802300a7088435440238ffa1f4c0aa400d80d60004006819710ba008c44e88a301e221cc00280338ffa053a011c8190816065c050885d004608844a480331072037c41d403388162f5443d887d0ad204a2011c001119e2acc41f8881053e016c11e8596801b01ac442888d013a00cc011822100a600344174061866a1202006c57d0d42003437482b6801b016c11086a90ffa25b44c889b117d62e8c62f8c0706221a5411c8a4b001a04a4207829b11ea1c3c268844080a7000432586a1107e2d0c02d8953029e215c3fe85d905860f9c4b68a93057a353421383e50882346c1e280d08067000401182210066233c46588d1107237ac374805b0d522f3c40781570ffa1fec17582ed132226c438e89630eda268c3c48a2d0cfe0a4c38b870f17c61d6436a8253050d00ce01188950442014c6f586e90d52203c3fe82ed0fa625b404a85c90065014e000854711aa2acc41f823b00b604a420585c9029e1ff43e9896d1362184c2df81bd00a6323a011c00104420274350854710da219c437885f0dd21aa43fe88030ff61f4c4b689e50eda05542be864b0b92381c01185d907ce0af448a8427032636bc5c6885a80470d3c2e4882b08ae210c030802307fe0d941e787970f3230343c3819306d60a84206816b1b8a1bda0aac00110ce21b46f58767141902760358885000221741108155119e0274468415582aa0adc42e822103421ba435487fd0ff626444d8876d139e317c5d181b500b608ec5168887001a2f4a0dac6e910660b4c04280d9195106861108001168626744ef814e82ab00040d08155114a228c37481aa82ab08840e4815511a2235c0b488410ad206d20aacdeb04421ba440786a905d60bb43fe8991134613443878155013b20e44558409010202720aac155107632c441941558d521ff44d8896d00b6301c14d843d07d605520e4c001119e2acc41f8d21036b08ec09441a18002088443688670ece21bc42f8deb0dd21aa43fe87d31419063e000889282af1ba45104155825217d411f8241177d05364418145905a21d409ec08117f504de2b486ab0ffa1f4c4d8838303aa2dba094c05b0b2d0476376850d0c8a2592008c6ed002103f620582210b92053c1a787fd0fa625b4122861308722e7c26081e881e320c414f885e81c70c4420f80ac81b7106c48e87dc81a312cc1e340cb866a09b2056c4a5078e033c01740959196) (q (ReplayFast.packedGroup 6 0x270c06fc2310ced0376345845b063d036632a85750ba200bc054809901a2032424380bd16c61a3427e8733043e0b72068c5d10aea270c33b821b03de08c410b868d01a20b52016c0990ba215d401684010712032c056801b06d9032e2ba868b0f8102b62ba83c7055603241aa40a98caa02642e88179015200bc0ce84610366270c5b1837b090d02a62e88401071202a4221836c8153174410683c70192270a04cc5d10aea1a841be83110ec602643e580a9019e077c23e837b0c96188424e40a98ba215d413384228133174404c85750ec60c441be86a1185600bc06781df04da0dec1b68da30305026618886a106ce11c41cf844a80eb01d442e406f970e0c2c1b3847f0072113c35183e100de05f203ac075031d025618886a108f207ec19180de80eb041403a40778072117c1f0401180d6222c44a818f0022074406586a880af0264443401d8c960252008c18f112a003400880b903a21aa43fe87fb1322258c42e8077111d004644a81d1003a063c35487fd001a17442ba85870152004442e86a90ffa264457f87fb110a13246d2805680231a843b183111856107c01780cf078e09b425981030772036406b885d0ffa264464886c103d6221400880ad111d02a64c882d910ba1324002401d912a063c0068b870aea0b3c1d7830b03a2037435487fb12c602a400e83ee81bb00345c38575059e0ebc18585d101b904561ef870f09861af2041c2450105037635087631856107c248802e819712e440287c90ff6258c4d585070daa1f5c06e8a8703820e3c0b140b9817e1f3c2f84011900a1f243fe896d0bca0044612804d06220eb41d886610a961104281805100b609b44178335197a274a002c0e7000a21ca056c7fd0ff626444b1807795fe01da00ec1d1003a03144aa8e00803b0ea432186510daa1b5c2818507060e02b4013804d1866032c00e407795b201dc08a870e801b0034035409f8c9615f45e686050172027c108415797c61c6c18986d6822b2bdc38886d50dae14341544001800204520aac00104dd053e0008cd8827f00046d541378002334a09ac0011c7504c600081ca824300045f3411d80022672088c0010319043e0008d58820b00040ae410380022c5a07ec001027d03d6000886c81e3000441f40e78002228a072c00111b9038e00088b081b3000428040d180020c1204ec0010c8101f600088cf1182041456f403586160d9c1554027876a189408b40258c3a1afc0f3859a801b22340008025031a00d4006802700cb1a74329819707b2176406289970dbe1df41df89bb0a5a2ac409a8732804f063c01a885d004e1ff41c386aa804f065c3e98005004e1e2c422403580020574012c025014200040128819006a233c03288c109720ca2032c0250142000401a88cf004a21746f58001119e065c5e7887a806b063c01a8065004900d60068025031e17242a3803510b901963f48819014201f201ac42f0d4e1ff40028961004f02840cb887c804b22544468025006a2174006842f0bb2063c01380a9013a15f432580b90c1e2c1c1d7806501c61a8413a40658d521ff4445899107d2019444340b992d219d204ec2b3001a10bc6f586a9101e02743fe87fb13560bac17687d313221c744b1876d111e172462783e90c2a047411d8af908ba059c193870e8153217403ac6a90ffa001443840278bb20034185885d06ce01d40ef8655015215f40138053160e121c1af80bd16c600bc3998ad28153151c006842f013b1aa405487fc80eb1764006885d1bb637b43258d75129201d4281838b07123a5c15f802e80eb0d9c18582ab159a0e12029c47101390096446800d006a21742178053031e02c41c386a700ea2a043fe88030ff6201440784cd099e1f4c4d8899b12c61f2417588470e1e05b46fb8207145e1f945e2802514360f42058c60f1bd615f432586070c0a027c7078102812b181c2988677042e08da029c54710ba0034217818f00a6231403ac6a715021ff43e9899117461afc4238bdf00e9014e00683670a8e10bc3078deb0c3a186c0138ddb12920e1c35680530869009e325848f093e2f340138171016101962e486a90ffa264435f86bd01d22e8c3fd89cf0eda26c43e980750e1e1c4c284894100ca02542cd842904c902560b3841506e900d64468001006a237415b8deb012a000446e89ad11910256000885d056e235c46e800d085e151c2e486a712c21ff201ac6a9031e00d442e87fd0ff620144c887c90bb20254224807d0c1e192c33a83f9024102562a3800d085e025420d8471013a02a644785c912c102762ec84210d42192c54982c307ce346c6a6808f08d502564c88ba30f4a273c4b180950d7a221c261808b082230745fc811105fd0256308808b8056221a01ac0351119017e4e789630822017c0888bf8806b225442e808b012a0e1c4238a81098a1a9c3fe84c313222e8c38786f70ff61db44b1880313361ec44d8816d145e081c3408bc50cfe271c47580350a2a2f844b240958002022c42e82af10ae16ac16886a709b21a043418ab30ad215b42b587fd06820a745d4834d0002014415786a70ff6258c3fe8779012a000415786a70ff61db44b188031336215c00681dd05c207940c888810326057c062809d118e141c33f8a251955027600085471996115401580a8812b039438b870f0eb21e0437882f1006a) (ReplayFast.packedGroup 6 0xd40418061014a183c58386bf06f60b7c0058693007a22540a9812d012238546eb403d80021a4c1bd813b00da03fc13f839918fe2c62005c0011032013c1fa83870d4e1ff401a899101060184052860f160e1afc18e8d7505be0dec3138779001622540a980911002140c02c400b80022c1c1bd848b06c615f409d806d01fe02d4061800b066a062c58c833f055609fc0dd83650a0608e4160803c81872c1c061802f0c960dcc063819f03a619cc27e40a58002018402783f5070e1a9c3fe8991006a020c325857d091e1814303849f16c631fc31e821f0b8a1a2c06c80a5078e331c1b68135039a09e413f806302a50296000881907ea013c1c386a70ff6258c05240d98002127c31e86050662181c06c8021026a0734021827e80c3000401a864b0afa1a8418880dd06c601844eb40dd81ba000206cc49f018628a406340838162070a01ac00107ea013c1c386a70ff6258c325881901b2020c01a80a58a060942027c00107ea192c40c857d0bb20adc18e80df009e020c35487fb12c62c9428181590d16023c3078b07101e0dec16f83c71c3a03ac0fc408f8c9617642be86050c0e2d8c338861e809f00042ec864b0afa1a841888225057a30ac1f38d1b0c7a107c04783c508d604ac02783c7014a156c0a140df8002192c18580df160e189c03983af08a6308457d832f0266187a06fc00101b2192c2be86050c0e127c5b1863d0336187c139819d13e204ca048c6ab01221fea06ec57d093e275a03cc24300f1036600083110d42192c2be854104560b2c15e83350bb2087c58c40b3849602ca068c14f0d79033e00085751ce502f608286a90ffa25b405e40cb818e08b205ec439110902e61b6838b037d02b635480ab9326004a054c7e901330444224408383a2225435487fb12c61372040cd41000101fe00c888480ef04446f5807580d22a02037c02505dd016e37488ee80b303b41e34055802a05d40d4403580020c2c1b38035066a0cc41878c1f0c4e19b452d827280770c3412189630eda00ec49740398072006201dcaf9134e00ea022c01517da06945f5403b8226146a01cc40b097e2fac4c5805500b1006e30781991bd5005612c800080272b7c35e84bf113500460e7836c801b077c245802e80030884000400385d21314360400180d6000c0008653001a15d42e880058d3a097403f86de8007000442e800d0ca61a7410c8b7503260d9400181110d521fec4e7876d103208ec14283070dce140c57788868007044435487fd031e264400685d10002194c15e85750ec61a745ba8111103202ac224874f197a183c0178c9b03de01d2000c89500d6041400282b300220114009818f0002025c0564001800203f408d810b02460c0c0974001800602e437486d101ea038c07380f10102016c5f787390f521eb44b68805023a0de40004003808e00e435485110ffa1fec3d88963139e268401586b517f21f5c5fd8af10006020c4754005802201140098005012e04146ba889500d600ec00d4005813200544a4804700de1aa401c87fd0ff614440158991000a1db423d8c4b019501be37480ce80771ba409480a910bd00e6023812f01c621844198897097e37fa00dccd701c50016002885e802b0394037886e8023011400685d10aea004c0088b87007601dc0a08015017a035c4e18939004204c400d843f03e200a465e8906803719545c385d10aea270c49c8021087e20740fb801b197a2b2420087330799005600a803880ef00345c380450ba215d40098011035e0b3c06b84ef00ee02f644a806b020a06243fe87fb132221740c7808b15b2022608a805f110d00ee0068045002600440448015028200ec01cc0bd027200e205ecb870ba215d432a80bc807735d401d40bd88fe310c09d89c3127200840fb8676811335d40068b87008a17442ba8013002206bc16784ef00ee00ee05e80d10a2204bc071887500762182024cc1d11de21d201cc47f0052174400a804902a2060415a803902b610fc40e8088809311fc2e885751272012409382c681a3034406e80b90236042c06c812e81bb21bc459884101b3104411d8a6c817302e4374823b01e9034606887fb0d5222540858877025d03464b1876d04e1033e07281210171032e0728121027d02f6072886f06b603dc44140b98dd2038c45380f0808b01ac006801100260114082885d0d521ff408280b9031d026608d809910e101d62e882ad0cf101162e886a10aea106c2388421008a14a42358119011e246c024c5d10aea01d42b040458ba21234350845b15d21744350848d08b619542388421083615d4022804905ca08142358555003502a6374803b0d5221cc05487fc817302a444240ad82522212054c96d088a2faa04cc12308e603f203ac4ef127101be441884117aa229201dc6e902e500b62e8803b09f9004e035800d0ba215d400880750132004c1c580cf015a077c13683670205004e03780990ba21954056801306ce0dec1b680a9138600b406f802e815b1744345831f061627fc06540138026195404c85d10aea02b401780d90296037405c80d10192121c07780bd0d1a383206ec19d1d1102b62e8857508020e2405683c7170e032400d802080df02642e8857500de0374014838b019e032c0ef826d02070dec1aa40cb82f2032a06ec06f0ba21954054802d005e037406c837b06da))) (q (q (ReplayFast.packedGroup 6 0xc026824d063e006c56e8e0d14b20c1c4d48321125209b40928643005d00d600082a30006093408f8bb905be30ec0138deb0063336c533402f8c060cd42ff8031093900ae0eb86610b0a30ec31284a28037000435287fd1322000c16f8c3b0dfe0b8c31284b3022d003e4b689910089001600a81d113460b8c6b080e9162615a40128a2305dd000e00280030175002e088800a800700142d18001001e01ec002828d030a029c00188190bbe27340c7893911c2183c5b0834105be221425f86c31966204a007c0050b46336c0c78003103202844478deb001e0184438400f8002063c6f5800f111e336c038811f08fe3454227845103ea12cc1a082df0d86204c3ea89f91119003e0c780031032044404c82331025002e05586a480070004002828d0b4602ec6ba8895031e176400d8003019e27141588a71030a1a3431e860f13860cbc0868281027602bc16f81370016140c6014003800200140828d75112a006c00785a30176063c2ec802b05320a3466d80030d4a27a43fe8503132200d4047857d0c1e2c1c35f806d05be192c70f815880570004066847f00e2047c6ea868d0c7a345422884b303ea0cbc16f8b911011003e00080050b4602ec2ec818f051a1a8423c848900ba003c31e89c5006a207c5928df30a06190c24a83e7084d006e0008005031e22546ba85a3020a00ac1d5801b095e2c94158881f0c1e26440e1402b800200142d185d9031e02ec14686a1005e00e44e282b114e2061461c86930c7a183c197810d050200ac23782df0a06002a01cc03d0c86192c6f58038807b000435085d9057a0f9c31e8063007a043c6cf403d8bb200f433e8675046a013c04e403d86e2101201cc6d713aa208401c89e68063244c000402b8d4202341918e190caa2022001c6e9007a1a943fe87fb1322000c00c8897113a00ac02f8aeb0229006e00080050176168c03d84ae801f000423c80cd023e01ec0388d351a5e1a3431e82e5065e11a411a81f50a0614a42aa801b001d00be00080050176168c03d802f08ea34bc346863d065e29cc2818249164900be0188000801f0b7c005c6e91d2d00160c7800b0aea003c08281110ba2194c002400f8016003c01686530ba215d4002800f01522062016c0010c1e0ac41a3400f8092003c35487fd13220344000800b00921744017800f0d5226ac30782b10c7e0d0402080bd080e011c12a8106801f000400580490ba229940678575063e016c032836d0d52203c3fd89630eda019c0078095112a37cc59286430a0600b40c9844c801f203c35487fd13221af4074880313ca266c005802f111e1fec03285470b0e21c418b8847105e22142e7800f09a21bdc389875d0f321d2c1ff8055086215c40f9406780020b7c2e880cf0aea0ac453881851aea270c6d18937044e02e432a81b3057a064c5b0828a80cb1fa40e1405b8002002c02485d114ca033c2ba860f056218fc6d1805906da1aa43fd8963112a0c7c0704059967e06da024c00100b6002c2e880cf170e008403980490fd2000404c86bf19960b7c12780c508a6238c00340498002002c5c385d1019e008403980d700b6183c15886a3087e05fc31e80c515d235d435487fd0ff61de44b189cf036e3454003889500b2053416f80490c3203ec4c8811480b70004185800b0ba2033c0178b87004201cc1d7845306ae1aa43fe8991019605fc1278ad70d45014e2e788488097173c42c4041876612fc35d889f114a21cc1058619048602da017c5d1019e192c05f85f10f9a04cc60a8041126613f2005c02f0016206402983871bd6223c438888d108e15a435580370ffa05ac0b287d3132227e4511834500961c4c60484170165014e66d805b005e20640058deb00a6223c030c88d0f7e221202dccdb005e2064005806500ed014e0178819001637ac439887b0d5612fc29a404b898a350a017c00b020a00bc4bf80359bd61f4c447888d110a15a4506402f99b600d40178105001637ac3538a810ffa1fec26289910d7e223c43882e70112225201ac02f020a336c000841b09b6002c6f58077150211c4259844f188200d2017c105001637ac01786a9101e1ff444787d31322268c66d888d00770004259830b085e15a44fc80330682151c0f0402f99b6115c2178871020a002c6f586a70ffa264435f8a81005e225201cc5c91ac100d606a808701b500be173800b1bd61a9c3fd876d12c603a403c802f1b6e00ec57b86450c8e133447d402f85ce1a9c3fd89630ffa1f4c074856900661ca457a870f17c6016a005c00b005e028408285e5056e35d44ab89630eda2fe403c8874805f002c0508105005e0e1c35387fd132200d401e87fb12da22345758039110900f6439874910f500be01a86a101420414005857d0bca176415b8c2b1aea1d8c01781010d521ff43fd899112c61db401e89a7081612fc62580bd111a163402540358002192c005841b00a60e1c030847113de2c1c01a40618142041435387fd1322014c32580990c1e00d2029c00108361a84325857d0bb2014c3b1891507ce0af46c3863d04e606c40d6827c80572294015889680b3273c3b6896300f20512027c001160e1a84325857d0bb230ac3b183e7057a2c9c017842700ce030201ec8a500f221ca01ac00108361a842be84db0c0e08ac10f82ca8017000440c83f5009e0e1c35387fd1322) (ReplayFast.packedGroup 6 0xc036863500c2005c00280ed006e02040678d3700c5002e66d800080130014082818900560552003c6a90ffa26444b680010006179400784bf0032290c5f68c4b00220ec42c981eb184900060c78003002a000440c8007005a065c0054001803a000c00a8007002e000402d8635001213ac0bb868900f1002600280bb0222008c01340018006001c00a800502a6006c40c8045010e017c02a80310012000418c80428013206402282d505ae076c02180290011009e003800305be016c35683590c6a12cc04680648047001405d8003002a001c0228c9b083601ec03a84530046021a00ac18f020a005400280ba802b00540108006802b000c0228007005e1a9c3fd89cf0ba20054452802700e22ba2017c895000e00740108007000601141de86a7100a1cdc3fd87fd132225b40178547004b00144b18003008a2214447882f110e06e46fe808502ae0f7c3a186bf02120b7c012809a805f00ac3534021800a000c02285d1002e2e1c067815300b6008402a8046803b0074003402b8072221200ec5750ba20204310801c804f001444b813d106100960288086803f2fb416f8325010d006e00f803300ad005e00685df011e028c4e1805500c1005635387fd132225b400182b3097e102c5f680171502290c2fa83b100b9004620580f8800f001c0c7400f802200f4022804d007e0042003c00f000e206400180a1032e37ac005400f800e20640028003008a028432981971bd604446c480bb0ffa1fec54087d313221c7425c86bf00fa230c16f80690ad2313c0a9816103460f642ec8049002a0af40394007820a001c6f58a67000a36243fe89910fa6001c6f5803b1119001e0038027001e001c35287fd1322000c2be864b071a00ac00880b10d7a006c0aa400f800e003c15b8003006a0102003c0070006011401785e5000a0adc6c4808b0ff5001e0018007004900be2be86a1083601dc0414027820a003a012c0450616009c026805b00de31fc02f400f910a1a943fe8991097e1af420584bf00060acc35286dd14f21ff40f583b1001d005626284c30b36009400a8149028e1c8c20884930bf622b2003c30b00060014022803500ce009c026805b00420b5c02a83af1c9900160c78003000a065c0018005008a001c01785a31032025c08886a90ffa01fc0448003008a001c0178005009e08643c18b8702a20182044c111000600140228007005e168c40c8089005a02b2000c0f30001023e2198000811b034c0004089885a0002043c46d0001020e153800081030f4c000407b8806000203cc277000101de10e800080eb1924000407384e60002038ca65000101be56e800080db0ac40004015802a371a034cc6b0001019e101800080cb0784000406393820002030ca0b0001017e0e3800080bb0054674405b9876000202bcc3d000101560398000809f01c4000404984fe0002023c27b000101161268000807b0bcc000403785ea0002019c187000100c60bf8000801b06140004007800a000c0cb818f000a028440c8deb000e000400280a11bd604440018819049a00342d1880f0d520b7c3fe8c791322058456f807d109e00dc461400d80020444001824d07ba0b7c018400799b6002a002c18f0002000c1268005005e041404b80330b8e033c02280070b46299435487fd00fe00f41b6831f0c7e003419b822c808b00040028003049a00bc01985750b8e033c08280590c1e18d401e8e6f051a02a2019c003000a041404b8045008e00cc003c0010aea1744739824d00e22e1c61d8006808f000400285750ba239cc0228003049a00bc08280590c1e18d4737828d00e901160008003049a001401785750ba239cc01e86a30c7e01640bf804506da0c7c6d1800d045a121c15d403d800218844e182f5019201b41278b02805f00041518185014e0202008c36d001900160c78047020a00141c3802f007a00041c385a30d4e1ff44c88003009200443564049911a0e1c2d186a70ffa1f4c00184b3001a37ac4c8803b0d7d011e0008105000a0e1c2d186a70ffa26443e9802f000601c423f80470002041412684b31996268c17987df1c8a073c0bd89070856035419e870c808f000423f80710006375422a80c506822b341998c21187e3182022c00106ce0c2c6ea403b808a223a008c9a305be0134008800d80020934026802b001900460088adc805f00bc0028387020a000c35287fd132201a435e89a30c1e027a017c005070e041401d86a50ffa1f4c4c888950b4600bc058832905c62c4c0228d60807700040018005070e0414038830b0d4a1ff43e989910b46011c69a81e1159a02c41e486bf15020134446803b111d011e00084b3075e0ed44d18021009a0b32022c0150ad21af4074800305661ca40374041800600ac00d403980ae222a002c18f000a041401c8cdb012e005c0008003049a0334442403999b6001401c8105007b025c019403980020a8c001824d17720b7c66d80690dfd00ce00b8884800b063c082800519b6000400180351bd6093406685470346299c35287fd0fa626444d18033111a00542688a6701d20d3c24b4033913a078c019403580020934101804d00560db4006c31f079200341988092800b041401a8895020a00bc66d800305661a943fe87d313220012017c0030056336c00d402b80020134015401b8002041435287fb12c6)) (q (ReplayFast.packedGroup 2 0x1ff44b68991003e0004006804b000a2cdc008800b020a002400385470d52201439b87fb0ffa26444b6800f000601141de8024801300140068b370016041435487fd132200042e380cf001e15d4001804500b2183c00986bd077a0022008c00f001a014c000400f8042002a006c00b0aea00042e3800d1272) (ReplayFast.packedGroup 1 0x1ac0c7800f001600340028003166e000440c8197005a04440564001802200140068b370016000c02281050d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h58 h59 h61 h91 h96 h100 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u115 := (R (R (R Z4096 u32 32) u51 51) u96 96)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),(R u120 Z2045 120),Z2739⟩,⟨⟨(R u27 Z484 27),Z4088,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1321 u122 122),Z2265,(R u57 Z2926 57)⟩,⟨Z686,(R Z1528 u96 96),Z2381,Z3333⟩,⟨Z882,Z1852,(R u121 (R u115 Z2529 115) 121),Z3603⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3883,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R u121 Z2100 121),(R u120 Z2780 120)⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,Z1395,Z2304,(R u121 (R u115 Z3039 115) 121)⟩,⟨(R u71 Z726 71),(R (R Z1585 u91 91) u96 96),Z2411,Z3386⟩,⟨(R (R Z945 u67 67) u91 91),(R u6 Z1909 6),(R Z2567 u58 58),Z3712⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4031,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),(R (R Z2143 u44 44) u58 58),Z2804⟩,⟨⟨Z607,Z4140,Z607,Z607⟩,(R Z1454 u61 61),Z2336,(R (R Z3181 u58 58) u61 61)⟩,⟨(R (R Z790 u72 72) u96 96),Z1693,Z2431,Z3446⟩,⟨Z1022,(R u70 Z1947 70),(R u115 Z2644 115),Z3757⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4053,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1291 u58 58),(R (R Z2195 u44 44) u59 59),(R u115 Z2845 115)⟩,⟨(R u6 Z644 6),Z1486,Z2360,(R (R Z3259 u125 125) u128 128)⟩,⟨Z845,(R Z1744 u66 66),(R Z2484 u128 128),Z3563⟩,⟨(R u6 Z1065 6),Z1979,Z2688,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u57 Z2067 57),(R Z2750 u125 125)⟩,⟨⟨Z501,(R (R Z4093 u32 32) u96 96),Z501,Z501⟩,(R (R u27 Z1346 27) u59 59),(R Z2273 u100 100),(R u121 Z2936 121)⟩,⟨(R u7 Z695 7),(R u27 Z1545 27),Z2388,Z3341⟩,⟨(R Z892 u66 66),(R Z1874 u5 5),Z2544,Z3652⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u121 Z2107 121),Z2784⟩,⟨⟨Z569,Z4124,Z569,Z569⟩,Z1421,(R Z2323 u125 125),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z732 71),(R u1 Z1650 1),Z2415,Z3413⟩,⟨Z975,(R u6 Z1918 6),Z2579,Z3718⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4037,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1234 57),Z2161,(R (R Z2829 u51 51) u56 56)⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,Z1460,Z2341,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z800 1),Z1701,Z2437,Z3489⟩,⟨Z1034,Z1952,(R u36 Z2661 36),Z3762⟩⟩,⟨⟨⟨Z454,Z4058,Z454,Z454⟩,(R Z1295 u58 58),Z2217,(R u115 Z2850 115)⟩,⟨(R u6 Z653 6),Z1491,Z2365,Z3265⟩,⟨Z856,(R u36 Z1751 36),(R u57 Z2493 57),Z3569⟩,⟨(R u6 Z1076 6),(R u71 Z1994 71),Z2703,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3875,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1127 7),(R u57 Z2076 57),Z2758⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4099 u32 32) u96 96),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u27 Z1378 27),Z2280,(R u121 Z2943 121)⟩,⟨(R u7 Z703 7),Z1550,Z2394,Z3373⟩,⟨(R Z897 u66 66),Z1884,Z2551,Z3665⟩⟩,⟨⟨⟨Z368,Z4021,Z368,Z368⟩,(R u120 Z1193 120),Z2122,Z2788⟩,⟨⟨Z578,Z4130,Z578,Z578⟩,(R (R Z1426 u91 91) u96 96),(R Z2328 u125 125),(R (R Z3100 u122 122) u128 128)⟩,⟨Z752,(R u65 Z1673 65),Z2420,Z3427⟩,⟨Z982,(R u6 Z1924 6),(R Z2591 u122 122),Z3733⟩⟩,⟨⟨⟨Z421,Z4041,Z421,Z421⟩,(R u121 Z1252 121),(R Z2167 u122 122),(R u120 Z2836 120)⟩,⟨⟨Z625,Z4152,Z625,Z625⟩,Z1468,Z2346,Z3221⟩,⟨(R u65 Z821 65),Z1710,(R Z2460 u44 44),Z3505⟩,⟨Z1041,(R u7 Z1967 7),(R u120 (R u115 Z2674 115) 120),Z3775⟩⟩,⟨⟨⟨Z463,(R (R Z4077 u32 32) u96 96),Z463,Z463⟩,Z1306,Z2250,(R u120 Z2895 120)⟩,⟨(R u70 Z668 70),(R Z1505 u32 32),Z2369,Z3317⟩,⟨(R Z866 u2 2),(R u115 Z1789 115),(R u57 Z2506 57),Z3575⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),Z2712,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3879,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),(R u57 Z2083 57),Z2762⟩,⟨⟨Z528,Z4114,Z528,Z528⟩,(R u27 Z1385 27),(R Z2299 u61 61),(R u121 (R u115 Z3027 115) 121)⟩,⟨(R u71 Z717 71),Z1576,Z2401,Z3380⟩,⟨(R (R Z921 u3 3) u51 51),Z1895,(R Z2562 u58 58),Z3690⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4025,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1216,(R (R Z2138 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,(R Z1450 u61 61),Z2332,Z3158⟩,⟨Z772,(R u65 Z1681 65),Z2425,Z3439⟩,⟨Z1002,(R u70 Z1940 70),(R u115 Z2629 115),Z3742⟩⟩,⟨⟨⟨Z434,Z4047,Z434,Z434⟩,Z1269,Z2185,(R u120 Z2840 120)⟩,⟨⟨(R u6 Z635 6),Z4165,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),Z2356,(R (R Z3234 u59 59) u61 61)⟩,⟨(R u65 Z830 65),Z1736,Z2472,Z3524⟩,⟨(R Z1051 u69 69),(R u7 Z1974 7),(R u120 (R u115 Z2680 115) 120),Z3782⟩⟩,⟨⟨⟨Z474,Z4082,Z474,Z474⟩,(R Z1317 u122 122),Z2256,(R u120 Z2908 120)⟩,⟨(R u70 Z676 70),Z1516,Z2376,Z3321⟩,⟨Z875,(R u36 Z1815 36),(R u121 Z2522 121),Z3591⟩,⟨(R u70 Z1097 70),Z2011,(R Z2724 u61 61),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u120 Z2051 120),Z2745⟩,⟨⟨(R u27 Z490 27),Z4089,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1334 27),Z2268,(R u57 Z2927 57)⟩,⟨(R u7 Z688 7),(R Z1531 u96 96),Z2382,Z3335⟩,⟨Z884,Z1860,(R u121 Z2531 121),Z3613⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3884,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u121 Z2102 121),(R u120 Z2781 120)⟩,⟨⟨Z563,Z4121,Z563,Z563⟩,Z1415,Z2306,Z3052⟩,⟨(R u71 Z727 71),(R Z1586 u91 91),Z2412,Z3388⟩,⟨Z951,(R u6 Z1912 6),Z2570,Z3713⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4032,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1229 27) 57),Z2154,Z2806⟩,⟨⟨Z610,Z4142,Z610,Z610⟩,Z1456,Z2337,(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z791 u72 72) u96 96),(R u36 Z1695 36),Z2433,Z3469⟩,⟨(R Z1025 u5 5),(R u70 Z1949 70),(R u115 Z2645 115),Z3758⟩⟩,⟨⟨⟨Z450,Z4054,Z450,Z450⟩,(R Z1292 u58 58),Z2201,Z2846⟩,⟨(R u6 Z647 6),Z1487,Z2361,(R (R Z3260 u125 125) u128 128)⟩,⟨Z847,(R (R Z1745 u66 66) u100 100),(R Z2485 u128 128),Z3564⟩,⟨(R u6 Z1067 6),(R u71 Z1988 71),(R u120 Z2691 120),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨Z504,(R (R Z4094 u32 32) u96 96),Z504,Z504⟩,(R (R u27 Z1347 27) u59 59),(R Z2274 u100 100),(R u121 Z2937 121)⟩,⟨(R u7 Z697 7),(R u27 Z1546 27),Z2389,Z3351⟩,⟨(R Z894 u66 66),(R Z1875 u5 5),Z2545,Z3653⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4016,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u121 Z2109 121),Z2785⟩,⟨⟨Z574,Z4125,Z574,Z574⟩,(R (R Z1422 u91 91) u96 96),(R Z2325 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z735,(R u1 Z1653 1),Z2416,Z3415⟩,⟨Z977,(R u6 Z1920 6),Z2583,Z3719⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4038,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1235 57),(R Z2164 u122 122),(R u120 (R u115 Z2833 115) 120)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1462,Z2342,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z802 1),(R u36 Z1704 36),(R Z2456 u44 44),Z3491⟩,⟨Z1035,Z1958,Z2662,Z3763⟩⟩,⟨⟨⟨Z457,Z4060,Z457,Z457⟩,Z1296,Z2219,(R u120 Z2888 120)⟩,⟨(R u70 Z661 70),Z1499,Z2366,Z3267⟩,⟨Z858,(R (R Z1772 u3 3) u51 51),(R u57 Z2496 57),Z3570⟩,⟨(R u6 Z1077 6),(R u71 Z1997 71),Z2704,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3876,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1129 7),(R u57 Z2078 57),Z2759⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z4100 u32 32) u96 96),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u27 Z1379 27),Z2281,(R u121 Z2944 121)⟩,⟨(R u7 Z704 7),(R u27 Z1552 27),Z2395,Z3375⟩,⟨Z898,Z1886,Z2553,Z3670⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1196 120),Z2124,(R u120 Z2790 120)⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,Z1428,Z2329,(R (R Z3101 u122 122) u128 128)⟩,⟨(R (R Z760 u8 8) u32 32),(R u65 Z1675 65),Z2421,Z3428⟩,⟨Z988,(R u6 Z1925 6),(R Z2592 u122 122),Z3735⟩⟩,⟨⟨⟨Z424,Z4043,Z424,Z424⟩,(R u121 Z1260 121),(R Z2168 u122 122),(R u120 (R u115 Z2837 115) 120)⟩,⟨⟨(R Z627 u69 69),Z4159,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,Z2348,Z3231⟩,⟨(R u65 Z824 65),Z1724,(R Z2461 u44 44),Z3512⟩,⟨Z1043,(R u7 Z1968 7),(R u115 Z2675 115),Z3776⟩⟩,⟨⟨⟨Z466,Z4079,Z466,Z466⟩,Z1307,Z2252,(R u120 Z2898 120)⟩,⟨(R u70 Z670 70),Z1512,Z2371,Z3318⟩,⟨(R Z868 u2 2),(R (R Z1794 u67 67) u100 100),(R Z2511 u51 51),Z3578⟩,⟨(R u70 Z1091 70),(R u71 Z2003 71),Z2713,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u121 Z2093 121),Z2770⟩,⟨⟨(R Z550 u44 44),Z4115,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1389,(R Z2300 u61 61),(R u121 Z3028 121)⟩,⟨(R u71 Z720 71),(R (R Z1581 u91 91) u96 96),Z2404,Z3382⟩,⟨(R u115 Z928 115),(R Z1900 u69 69),(R Z2563 u58 58),Z3707⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4027,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2140 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,(R Z1451 u61 61),Z2333,Z3178⟩,⟨Z778,(R u65 Z1684 65),Z2427,Z3441⟩,⟨Z1004,(R u70 Z1941 70),(R u115 Z2641 115),Z3746⟩⟩,⟨⟨⟨Z437,Z4049,Z437,Z437⟩,Z1274,(R (R Z2191 u44 44) u59 59),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z638 6),Z4166,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1479 u125 125),Z2357,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z832 65),(R (R Z1741 u66 66) u100 100),Z2474,Z3534⟩,⟨(R Z1053 u69 69),(R u7 Z1976 7),(R u115 Z2682 115),Z3783⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4083,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1318 u122 122),Z2259,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u70 Z677 70),Z1517,Z2377,Z3327⟩,⟨Z876,(R (R u36 Z1820 36) u44 44),(R u121 Z2523 121),Z3593⟩,⟨(R u70 Z1099 70),(R u36 Z2016 36),(R Z2725 u61 61),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3863,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),(R (R Z2059 u72 72) u100 100),(R Z2747 u125 125)⟩,⟨⟨(R u27 Z493 27),(R (R Z4091 u32 32) u96 96),(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R u27 Z1344 27) u59 59),(R Z2270 u100 100),(R u57 Z2928 57)⟩,⟨(R u7 Z691 7),(R Z1533 u96 96),Z2383,Z3337⟩,⟨Z886,Z1866,(R u121 Z2532 121),Z3620⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3885,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),(R u121 Z2104 121),(R u120 Z2782 120)⟩,⟨⟨Z566,Z4122,Z566,Z566⟩,Z1416,Z2311,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z729 71),Z1640,Z2413,Z3390⟩,⟨Z954,(R u6 Z1914 6),Z2573,Z3715⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4034,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u27 Z1231 27) 57),Z2156,Z2820⟩,⟨⟨Z612,Z4144,Z612,Z612⟩,Z1457,Z2339,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z792,(R u36 Z1696 36),Z2434,Z3470⟩,⟨(R Z1027 u5 5),(R u70 Z1950 70),(R u115 Z2646 115),Z3759⟩⟩,⟨⟨⟨Z451,Z4055,Z451,Z451⟩,(R Z1293 u58 58),Z2202,Z2847⟩,⟨(R u6 Z650 6),Z1488,Z2362,(R (R Z3261 u125 125) u128 128)⟩,⟨Z849,Z1746,(R Z2487 u128 128),Z3566⟩,⟨(R u6 Z1071 6),(R u71 Z1991 71),Z2700,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3873,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨Z507,(R (R Z4095 u32 32) u96 96),Z507,Z507⟩,Z1375,(R Z2275 u100 100),(R u121 Z2938 121)⟩,⟨(R u7 Z700 7),(R u27 Z1547 27),Z2390,Z3352⟩,⟨(R Z895 u66 66),Z1880,Z2547,Z3656⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1164,Z2112,Z2786⟩,⟨⟨Z575,Z4127,Z575,Z575⟩,(R (R Z1423 u91 91) u96 96),(R Z2326 u125 125),(R (R Z3078 u44 44) u58 58)⟩,⟨Z739,(R u1 Z1659 1),Z2418,Z3417⟩,⟨Z978,(R u6 Z1921 6),(R Z2588 u122 122),Z3722⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4039,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),Z2165,(R u120 Z2834 120)⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,Z1465,Z2343,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u1 Z804 1),(R u36 Z1705 36),(R Z2458 u44 44),Z3495⟩,⟨Z1037,(R u7 Z1962 7),(R u36 Z2663 36),Z3771⟩⟩,⟨⟨⟨Z459,Z4061,Z459,Z459⟩,Z1297,Z2220,(R u120 Z2889 120)⟩,⟨(R u70 Z664 70),Z1500,Z2367,Z3270⟩,⟨Z860,(R u115 Z1784 115),(R u57 Z2497 57),Z3572⟩,⟨Z1079,(R u71 Z1999 71),Z2706,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3877,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1130 7),(R u57 Z2080 57),Z2760⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z4101 u32 32) u96 96),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u27 Z1383 27),Z2283,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u7 Z706 7),(R u27 Z1553 27),Z2396,Z3376⟩,⟨(R u27 Z900 27),Z1890,Z2554,Z3684⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 Z1202 120),Z2126,(R u120 Z2791 120)⟩,⟨⟨Z580,Z4132,Z580,Z580⟩,Z1434,Z2330,(R Z3102 u122 122)⟩,⟨(R (R Z763 u8 8) u32 32),(R u65 Z1676 65),Z2422,Z3434⟩,⟨Z1000,(R u70 Z1935 70),(R Z2593 u122 122),Z3737⟩⟩,⟨⟨⟨Z425,Z4045,Z425,Z425⟩,(R u121 Z1261 121),(R Z2169 u122 122),(R u120 (R u115 Z2838 115) 120)⟩,⟨⟨(R Z628 u69 69),Z4160,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),Z2351,(R (R Z3232 u59 59) u61 61)⟩,⟨(R u65 Z826 65),Z1725,Z2463,Z3517⟩,⟨Z1045,(R u7 Z1971 7),(R u115 Z2677 115),Z3778⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4080,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1309,Z2253,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u70 Z673 70),Z1513,Z2372,Z3319⟩,⟨(R Z870 u2 2),(R u36 Z1800 36),(R u121 (R u115 Z2516 115) 121),Z3579⟩,⟨(R u70 Z1093 70),(R u71 Z2004 71),(R Z2721 u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u121 Z2096 121),Z2771⟩,⟨⟨(R Z551 u44 44),Z4116,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1390,(R Z2301 u61 61),(R u121 (R u115 Z3036 115) 121)⟩,⟨(R u71 Z721 71),(R (R Z1582 u91 91) u96 96),Z2409,Z3384⟩,⟨(R u115 Z931 115),(R Z1901 u69 69),(R Z2565 u58 58),Z3708⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4029,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1223 57),(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨(R Z601 u5 5),Z4138,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1452 u61 61),Z2334,(R (R Z3179 u58 58) u61 61)⟩,⟨(R (R Z786 u72 72) u96 96),(R u65 Z1685 65),Z2429,Z3443⟩,⟨Z1013,(R u70 Z1944 70),(R u115 Z2642 115),Z3749⟩⟩,⟨⟨⟨Z440,(R (R Z4050 u32 32) u96 96),Z440,Z440⟩,Z1275,(R (R Z2193 u44 44) u59 59),(R u115 Z2843 115)⟩,⟨⟨(R u6 Z641 6),Z4167,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1480 u125 125),Z2358,Z3257⟩,⟨(R u65 Z837 65),(R (R Z1742 u66 66) u100 100),(R Z2482 u128 128),Z3546⟩,⟨Z1057,(R u7 Z1977 7),(R u120 Z2684 120),Z3803⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4085,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1319 u122 122),Z2261,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u70 Z679 70),Z1525,Z2378,Z3328⟩,⟨Z878,(R (R u36 Z1823 36) u44 44),(R u121 (R u115 Z2525 115) 121),Z3596⟩,⟨(R u70 Z1100 70),(R u36 Z2022 36),(R Z2726 u61 61),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z2064,(R Z2748 u125 125)⟩,⟨⟨(R Z496 u3 3),(R (R Z4092 u32 32) u96 96),(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R u27 Z1345 27) u59 59),(R Z2271 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z694 7),Z1534,Z2385,Z3339⟩,⟨Z889,Z1869,Z2541,Z3642⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3886,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u121 Z2106 121),(R u120 Z2783 120)⟩,⟨⟨Z568,Z4123,Z568,Z568⟩,Z1417,Z2320,(R (R Z3074 u58 58) u59 59)⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),Z2414,Z3412⟩,⟨Z973,(R u6 Z1915 6),Z2577,Z3716⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4035 u32 32) u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 (R u27 Z1232 27) 57),Z2158,Z2821⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1459,Z2340,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z798 1),Z1699,Z2435,Z3472⟩,⟨Z1032,(R u70 Z1951 70),Z2647,Z3760⟩⟩,⟨⟨⟨Z453,Z4056,Z453,Z453⟩,(R Z1294 u58 58),Z2214,(R u115 Z2849 115)⟩,⟨(R u6 Z651 6),Z1490,Z2363,(R Z3263 u125 125)⟩,⟨Z854,(R u36 Z1748 36),Z2488,Z3568⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),Z2701,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3874,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1126 7),(R u57 Z2074 57),Z2753⟩,⟨⟨Z513,(R (R Z4097 u32 32) u96 96),Z513,Z513⟩,(R u27 Z1377 27),Z2276,(R u121 Z2942 121)⟩,⟨(R u7 Z701 7),Z1549,Z2392,Z3372⟩,⟨(R Z896 u66 66),Z1883,Z2548,Z3661⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4019 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2117,Z2787⟩,⟨⟨Z577,Z4129,Z577,Z577⟩,(R (R Z1424 u91 91) u96 96),(R Z2327 u125 125),(R (R Z3099 u122 122) u128 128)⟩,⟨Z746,(R u65 Z1670 65),Z2419,Z3425⟩,⟨Z979,(R u6 Z1923 6),(R Z2589 u122 122),Z3724⟩⟩,⟨⟨⟨Z417,Z4040,Z417,Z417⟩,(R u121 Z1251 121),(R Z2166 u122 122),(R u120 Z2835 120)⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,Z1466,Z2345,Z3211⟩,⟨(R u1 Z811 1),(R u36 Z1707 36),Z2459,Z3500⟩,⟨Z1039,(R u7 Z1965 7),(R u36 Z2667 36),Z3774⟩⟩,⟨⟨⟨Z460,Z4062,Z460,Z460⟩,Z1303,Z2222,(R u120 Z2892 120)⟩,⟨(R u70 Z667 70),(R Z1502 u32 32),Z2368,Z3276⟩,⟨Z863,(R u115 Z1786 115),(R u57 Z2505 57),Z3574⟩,⟨(R u70 Z1086 70),(R u71 Z2000 71),Z2707,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3878,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),(R u57 Z2081 57),Z2761⟩,⟨⟨Z527,Z4113,Z527,Z527⟩,(R u27 Z1384 27),(R Z2297 u61 61),(R u121 Z3026 121)⟩,⟨(R u71 Z714 71),Z1575,Z2399,Z3378⟩,⟨(R u27 Z903 27),Z1892,Z2557,Z3689⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4024,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1210 u72 72) u96 96),Z2135,(R u120 Z2792 120)⟩,⟨⟨Z590,Z4133,Z590,Z590⟩,Z1440,Z2331,(R (R Z3104 u122 122) u128 128)⟩,⟨Z766,(R u65 Z1679 65),Z2424,Z3437⟩,⟨Z1001,(R u70 Z1938 70),(R u115 Z2625 115),Z3739⟩⟩,⟨⟨⟨Z431,Z4046,Z431,Z431⟩,(R Z1263 u91 91),Z2170,(R u120 (R u115 Z2839 115) 120)⟩,⟨⟨Z633,Z4161,Z633,Z633⟩,(R Z1477 u125 125),Z2353,(R (R Z3233 u59 59) u61 61)⟩,⟨(R u65 Z828 65),Z1727,Z2466,Z3519⟩,⟨Z1048,(R u7 Z1973 7),(R u120 (R u115 Z2678 115) 120),Z3780⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4081,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1312,Z2255,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u70 Z674 70),Z1514,Z2374,Z3320⟩,⟨Z873,(R u36 Z1803 36),(R u121 Z2519 121),Z3589⟩,⟨(R u70 Z1095 70),Z2005,(R Z2722 u61 61),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3882,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u121 Z2098 121),(R Z2776 u56 56)⟩,⟨⟨(R Z552 u44 44),Z4118,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1391,(R Z2302 u61 61),(R u121 Z3037 121)⟩,⟨(R u71 Z723 71),(R (R Z1583 u91 91) u96 96),Z2410,Z3385⟩,⟨(R u115 Z937 115),Z1905,(R Z2566 u58 58),Z3710⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4030,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1225 57),(R Z2142 u58 58),Z2797⟩,⟨⟨(R Z602 u5 5),Z4139,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1453 u61 61),Z2335,(R (R Z3180 u58 58) u61 61)⟩,⟨(R (R Z789 u72 72) u96 96),Z1687,Z2430,Z3445⟩,⟨Z1019,(R u70 Z1946 70),(R u115 Z2643 115),Z3756⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4052,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1277,(R (R Z2194 u44 44) u59 59),(R u115 Z2844 115)⟩,⟨(R u6 Z642 6),Z1481,Z2359,(R (R Z3258 u125 125) u128 128)⟩,⟨Z840,(R (R Z1743 u66 66) u100 100),Z2483,Z3550⟩,⟨(R u6 Z1063 6),(R u7 Z1978 7),(R u120 Z2686 120),Z3806⟩⟩,⟨⟨⟨Z481,Z4087,Z481,Z481⟩,(R Z1320 u122 122),Z2262,(R (R u120 Z2911 120) u128 128)⟩,⟨Z682,Z1526,Z2379,Z3331⟩,⟨Z880,(R (R u36 Z1825 36) u44 44),(R u121 (R u115 Z2528 115) 121),Z3602⟩,⟨(R u70 Z1102 70),(R (R Z2035 u8 8) u56 56),Z2736,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
